#!/bin/env python3

import itertools
import threading
import traceback
import sys
import time

# useful for debug
#old_print = print
#def print(s, *args, **kwargs):
#    old_print(f"{threading.current_thread().name}: {s}", *args, **kwargs)

"""Threaded learner: a learner that can be interupted"""

class Query(threading.Event):
    """A query to the learner.
    data, and answer of the query could be anything, but typically:
    Membership query: data is of type str (a word) and answer_value of type
                bool
    Equivalence query: data is of type Automaton and answer_value of type
                str (a counterexample word). In case equivalence is actually
                satisfied, no need to answer anything
    """

    def __init__(self, learner, data, learner_runtime=0):
        super().__init__()
        self.learner = learner
        self.data = data
        self.answered = False
        self.answer_value = None
        #: When was the query issued?
        self._query_time = time.time()
        #: Duration between the teacher answered
        self._teacher_runtime = None
        #: How much time it took the learner to produce this query
        self._learner_runtime = learner_runtime

    def answer(self, value):
        """Answer the query"""
        if self.answered:
            raise Exception(f"This query {repr(self.data)} was " + \
              "already answered" + \
              f" with {repr(self.answer_value)}")
        #print(f"Got {repr(value)} for {repr(self.data)}")
        self._teacher_runtime = time.time() - self._query_time
        self.answer_value = value
        self.answered = True
        self.learner._query = None
        # This should wake up the learner
        self.set()
    
    def __str__(self):
        return f"(Query: {repr(self.data)})"

class ThreadedLearner(threading.Thread):
    """Abstract class: a learner running in another thread."""

    def __init__(self):
        super().__init__()
        # current query to be answered
        self._query = None

        # already answered
        self._answered = []

        # teacher (main thread) waits on this (when learner is working)
        self._teacher_c = threading.Condition()

        ## Thread information
        # TODO: find a way to set this to false, but wake up one last time
        # when main thread dies to stop ourselves
        self.daemon = True
        # but do not start thread now, wait for first query

        # Time from last unpause of the thread
        self._start_time = None

        self._crashed = None

    def run(self):
        self._start_time = time.time()
        try:
            self.learning_loop()
            raise RuntimeError("A learner should never terminate")
        except Exception as e:
            traceback.print_exc()
            self._crashed = e
            with self._teacher_c:
                self._teacher_c.notify_all()

    ## Interface for the user/teacher (main thread)
    def get_query(self):
        """Get the current query object"""
        if not self.is_alive():
            self.start()
        assert(threading.current_thread() != self)
        assert(self.is_alive())
        with self._teacher_c:
            while self._query is None:
                # Reproduce the exception from main thread
                # TODO: fiddle with traceback?
                if self._crashed:
                    raise self._crashed
                self._teacher_c.wait()
            return self._query

    def get_runtimes(self):
        """Get time elapsed by the teacher and learner.
        NB: if the teacher didn't poll for a query, the computation is not taken
        into account.
        """
        teacher_r = sum(q._teacher_runtime for q in self._answered)
        learner_r = sum(q._learner_runtime for q in self._answered)
        # Last query?
        if self._query is not None:
            teacher_r += time.time() - self._query._query_time
            learner_r += self._query._learner_runtime
        return (teacher_r, learner_r)
    
    ## Learning algorithm (daemon thread)
    def learning_loop(self):
        """Loop to override. This function should never terminate."""
        raise NotImplementedError("learning_loop should be overridden")

    ## Interface for the learner (daemon thread)
    def query(self, data):
        """Makes a query, and waits for the answer"""
        assert(threading.current_thread() == self)
        with self._teacher_c:
            q = Query(self, data, learner_runtime=time.time() - self._start_time)
            #print("set a new query")
            self._query = q

            # wake up teacher, and wait for answer
            self._teacher_c.notify_all()
        q.wait()

        self._answered.append(q)
        self._start_time = time.time()
        return q.answer_value

