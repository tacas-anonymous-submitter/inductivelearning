#!/bin/env python3
"""Run benchmarks for RMC"""

import time
import numpy as np
import os
import enum

import automata
import lice_sat
from lice_sat import QueryType
import lstarthreaded

import models
import rmcutils


import logging
logging.basicConfig(level=logging.DEBUG, format='%(asctime)s - %(levelname)s - %(message)s')
logger = logging.getLogger('benchmarks')

# 3 min
TIMEOUT=180


# Sanity check
SANITY=True

class BenchmarkType(enum.Enum):
    # : LICE learning
    ICE = 0
    # : Don't know answers but no inductive CEX
    UNSURE_STRICT = 1
    # : same but non strict
    UNSURE = 2
    # : Standard L* with STRICT mode on
    INIT = 3
    # : Standard L* with STRICT mode off
    BAD = 4

def one_exec_classic(system, benchmark_type=BenchmarkType.INIT):
    """Run one RMC benchmark.
    System is a tuple (init, bad, trans)
    Returns a tuple (time, outcome, auto, nb_membership_queries, 
                     nb_equivalence_queries)
    """
    nb_memberships = 0
    nb_equivalences = 0
    start_time = time.time()
    alphabet = system[0].alphabet

    # Classic L* teacher for the two last types
    assert(benchmark_type in [BenchmarkType.INIT, BenchmarkType.BAD])
    learner = lstarthreaded.LStar(alphabet)
    strict = benchmark_type == BenchmarkType.INIT
    mem_o = rmcutils.SureSafetyMemOracle(*system, strict)
    equiv_o = rmcutils.EquivalenceOracle(mem_o)
    
    hypothesis = None
    while True:
        query = learner.get_query()

        if type(query.data) == str:
            nb_memberships += 1
            word = query.data
            print(f"Query {word} ...", end="")
            answer = mem_o.query(word)
            print(f"--> {answer}")
            query.answer(answer)

        # Equivalence queries
        elif isinstance(query.data, automata.NFA):
            nb_equivalences += 1
            hypothesis = query.data
            answer = equiv_o.query(hypothesis)
            if answer is None:
                outcome = "ok"
                break
            if SANITY:
                if hypothesis.membership(answer) == mem_o.query(answer):
                    raise Exception("Inconsistent")
            query.answer(answer)
        else:
            logger.warning(f"Error in learning loop:\n{query}")
            outcome = "error"
            break

    return (
        (time.time() - start_time),
        outcome,
        hypothesis,
        nb_memberships,
        nb_equivalences,
        )
            

def one_exec_lice(system):
    """Run one RMC benchmark with LICE learner
    System is a tuple (init, bad, trans)
    Returns a tuple (time, outcome, auto, nb_membership_queries, 
                     nb_equivalence_queries)
    """
    nb_memberships = 0
    nb_equivalences = 0
    start_time = time.time()
    alphabet = system[0].alphabet

    learner = lice_sat.L_ICE(alphabet, rs=False)
    mem_o = rmcutils.SafetyMemOracle(*system)
    equiv_o = rmcutils.EquivalenceOracle(mem_o)
    
    hypothesis = None
    while True:
        if (time.time() - start_time) > TIMEOUT:
            outcome = "TO"
            break
        query = learner.get_query()

        if query.data[0] == QueryType.MEMBERSHIP:
            # Inductive membership queries
            nb_memberships += 1
            w = query.data[1]
            print(f"Query {w} ...", end="")
            ans = mem_o.query(query.data[1], query.data[2])
            if type(ans) == bool:
                res = (ans,None,None)
            elif ans == w:
                res = (None,None,None)
            elif ans[0] == w:
                res = (None, ans[1], True)
            elif ans[1] == w:
                res = (None, ans[0], False)
            else:
                raise NotImplementedError(f"Weird output from oracle: {ans}")
            print(f"--> {res}")
            query.answer(res)

        # Equivalence queries
        elif query.data[0] == QueryType.EQUIVALENCE:
            nb_equivalences += 1
            hypothesis = query.data[1]
            print(f"Query hyp size {hypothesis.get_nb_states()}...",end="")
            answer = equiv_o.query(hypothesis)
            if answer is None:
                outcome = "ok"
                break
            if type(answer) != tuple:
                print(f"simple cex: {answer}")
                res = (answer, None)
            else:
                print(f"inductive cex: {answer}")
                res = answer
            query.answer(res)
        else:
            logger.warning(f"Error in learning loop:\n{query}")
            outcome = "error"
            break


    return (
        (time.time() - start_time),
        outcome,
        hypothesis,
        nb_memberships,
        nb_equivalences,
        ) + learner.get_runtimes()
            

def run_one(filepath, nb_repeats=1, benchmark_type=BenchmarkType.ICE):
    system = models.parse_file(filepath)
    nb_states = []
    times = []
    nb_memberships = []
    nb_equivalence = []

    for i in range(nb_repeats):
        logger.info(f"Run n°{i + 1} of file {filepath}: {benchmark_type}")

        res = one_exec(system, benchmark_type=BenchmarkType.ICE)
        total, outcome, hypothesis, nb_membership_run, nb_equivalence_run = res

        nb_states.append(hypothesis.get_nb_states())
        times.append(total)
        nb_memberships.append(nb_membership_run)
        nb_equivalence.append(nb_equivalence_run)

    return {
        'nb_states': np.mean(nb_states),
        'time': np.mean(times),
        'nb_membership': np.mean(nb_memberships),
        'nb_equivalence': np.mean(nb_equivalence),
    }


def save_benchmarks(filepath, results):
    with open(filepath, 'w') as f:
        f.write("RMC problem,DFA Size,Mean learning time,Membership queries,Equivalence queries")
        for rmc in results.keys():
            f.write(f'\n{rmc},{results[rmc]["nb_states"]},{results[rmc]["time"]:.3f},{results[rmc]["nb_membership"]:.3f},{results[rmc]["nb_equivalence"]:.3f}')


def run_benchmarks(dir_path, nb_repeats=10, save="tests/l_ice_benchmark.csv", benchmark_type=BenchmarkType.ICE, blacklist=None):
    l = os.listdir(dir_path)
    res = dict()
    for file in l:
        if file in blacklist:
            continue
        run_res = run_one(os.path.join(dir_path, file), nb_repeats=nb_repeats, benchmark_type=benchmark_type)
        if run_res is not None:
            res[file[:-4]] = run_res
    save_benchmarks(save, res)


if __name__ == '__main__':
    f = lambda x:models.parse_file(f'../models/transducers/{x}.txt')
    #print(one_exec_lice(f("bakery")))
    #print(one_exec_lice(f("coffee-can")))
    #print(one_exec_lice(f("coffee-can-v2")))
    #print(one_exec_lice(f("Dijkstra"))) # TO ??!!
    #print(one_exec_lice(f("Dijkstra-ring"))) # TO ??!!
    #print(one_exec_lice(f('Burns')))  # buggy sometimes
    #print(one_exec_lice(f("dining-cryptographers")))
    #print(one_exec_lice(f("equi-dist")))
    #print(one_exec_lice(f("german-protocol")))  # too many letters
    #print(one_exec_lice(f("herman-linear")))
    #print(one_exec_lice(f("herman-ring")))
    #print(one_exec_lice(f("Israeli-Jalfon")))
    #print(one_exec_lice(f("kanban-binary-encoding"))) # TO?
    #print(one_exec_lice(f("kanban-unary-encoding")))  # TO?
    #print(one_exec_lice(f("Lehmann-Rabin")))
    #print(one_exec_lice(f("LR-philo")))
    print(one_exec_lice(f("mux-array")))
    #print(one_exec_lice(f("resource-allocator")))
    #print(one_exec_lice(f("Szymanski-buggy")))
    #print(one_exec_lice(f("Szymanski"))) # TO?
    #print(one_exec_lice(f("water-jug"))) #buggy ?






    base_blacklist =[
         "Dijkstra.txt",
         "Dijkstra-ring.txt",
         "german-protocol.txt",
         "Szymanski.txt",
         "Szymanski-buggy.txt",
         "water-jug.txt",
         "dining-cryptographers.txt",
         "kanban-binary-encoding.txt",
         "kanban-unary-encoding.txt",
        ]
#    post_init_blacklist = ["german-protocol.txt", "Szymanski.txt", "Szymanski-buggy.txt", "water-jug.txt", "dining-cryptographers.txt", "kanban-unary-encoding.txt"]
#    pre_bad_blacklist = ["Dijkstra.txt", "german-protocol.txt", "Szymanski-buggy.txt", "dining-cryptographers.txt", "kanban-binary-encoding.txt", "kanban-unary-encoding.txt"]
    #run_benchmarks("../models/transducers",
    #    blacklist=base_blacklist, benchmark_type=BenchmarkType.INIT)
#    run_benchmarks("../models/transducers", blacklist=post_init_blacklist, save="tests/post_init_benchmark.csv", benchmark_type=BenchmarkType.INIT)
#    run_benchmarks("../models/transducers", blacklist=pre_bad_blacklist, save="tests/pre_bad_benchmark.csv", benchmark_type=BenchmarkType.BAD)
