#!/usr/bin/python3

from threadedlearner import ThreadedLearner
import automata
import time
import sys

class LStar(ThreadedLearner):
    def __init__(self, alphabet):
        self.alphabet = alphabet
        if type(next(iter(alphabet))) == tuple:
            self._eps = ()
        else:
            self._eps = ''

        super().__init__()
    
    # Interface
    def get_membership_query(self):
        q = self.get_query()
        if isinstance(q.data, automata.NFA):
            return None
        return q.data

    def get_hypothesis(self):
        q = self.get_query()
        if not isinstance(q.data, automata.NFA):
            return None
        return q.data
    
    def feed_cex(self, cex):
        q = self.get_query()
        assert(isinstance(q.data, automata.NFA))
        q.answer(cex)

    def answer_membership_query(self, answer):
        q = self.get_query()
        assert(not isinstance(q.data, automata.NFA))
        q.answer(answer)

    def query(self, data):
        return super().query(data)
    
    # The actual algo
    def learning_loop(self):
        self._prefixes = [self._eps]
        self._suffixes = [self._eps]
        while True:
            tab = self._build_tab()

            # accepting state = any prefix accepted as a word
            # initial = the ε prefix
            acc = {p for p in self._prefixes if self.query(p)}
            hyp = DFAFromTab(self.alphabet, tab, self._eps, acc)

            cex = self.query(hyp)
            self._suffixes.append(self._find_dist(tab, cex))
    
    def _build_row(self, word):
        return tuple(self.query(word + s) for s in self._suffixes)

    def _build_tab(self):
        """Builds a tab function, that is to say,
        for every prefix p, and letter a, what other prefix p' is p·a == p'

        This may add new prefixes along the way
        """
        # from a row to a representive (= a prefix)
        row2p = {self._build_row(p): p for p in self._prefixes}

        tab = {}
        # NB: self._prefixes might grow during the loop
        for p in self._prefixes:
            tab[p] = {}
            for a in self.alphabet:
                word = p+a
                row = self._build_row(word)
                if row not in row2p:
                    # promote new prefix
                    self._prefixes.append(word)
                    row2p[row] = word
                # NB: never crash since vect[v] now exists
                tab[p][a] = row2p[row]
                
        return tab

    def _find_dist(self, tab, cex):
        """Finds a distinguishing word from a counterexample,
        by binary search"""
        # first rebuild the run
        run = [self._eps] # initial state = ε
        # NB: run[-1] is always the final state
        for a in cex:
            run.append(tab[run[-1]][a])

        # Value of cex in the hypothesis, which is wrong, so is the value
        value = self.query(run[-1])
        
        # Actual value on word cex
        real = self.query(cex)

        # So this should be an actual counterexample
        assert(real != value)

        # Binary search to find when the mismatch happens
        i = 0; j = len(cex)-1
        while j>i:
            # Inv:      query(run[i]  ·cex[i:])   = real
            # But       query(run[j+1]·cex[j+1:]) ≠ real
            m = (i+j)//2 +1
            # before the transition
            before = run[m] + cex[m:]
            if self.query(before) == real:
                i = m
            else: # self.query(before) != real
                j = m-1
        
        # at the end i=j: cex[j+1:] is distinguishing run[j]
        return cex[j+1:]

class DFAFromTab(automata.NFA):
    def __init__(self, alphabet, tab, init, acc):
        super().__init__(alphabet)
        self.tab = tab
        self.init = init
        self.acc = acc

    def get_initial(self):
        yield self.init

    def get_succ(self, src, letter):
        yield self.tab[src][letter]

    def is_accepting(self, s):
        return s in self.acc

if __name__ == '__main__':
    target = automata.Kleene(automata.Disjunction(
        automata.SingleWordAcceptor("ab"),
        automata.SingleWordAcceptor("aab"),
    ))
    target = automata.Determinization(target)
    
    alpha = target.alphabet
    l = LStar(alpha)
    while True:
        while l.get_membership_query() is not None:
            w = l.get_membership_query()
            print("Query %r" % w)
            auto = automata.Intersection(target, automata.SingleWordAcceptor(w, alpha))
            answer = automata.find_word(auto) is not None
            print(" --> answer: %r" % (answer, ))
            l.answer_membership_query(answer)
        cex = automata.find_word(automata.Difference(target, l.get_hypothesis()))
        if cex is not None:
            cex = "".join(cex)
            print(" --> positive cex %r" % cex)
            l.feed_cex(cex)
            continue
        cex = automata.find_word(automata.Difference(l.get_hypothesis(), target))
        if cex is not None:
            cex = "".join(cex)
            print(" --> neg cex %r" % cex)
            l.feed_cex(cex)
            continue
        print("No cex found, terminating")
        break
