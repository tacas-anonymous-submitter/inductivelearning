import time
import numpy as np
import os
import enum

from src.lice import L_ICE, QueryType
from src.transducer_to_lice_teacher import convert_transducer_to_lice_teacher
from src.lice_teacher import UnknownInductiveTeacher


import logging

logging.basicConfig(level=logging.DEBUG, format='%(asctime)s - %(levelname)s - %(message)s')

logger = logging.getLogger('benchmarks')


class BenchmarkType(enum.Enum):
    ICE = 0
    INIT = 1
    BAD = 2


def one_exec(teacher, benchmark_type=BenchmarkType.ICE):
    nb_membership_run = 0
    nb_equivalence_run = 0
    learner = L_ICE(teacher.alphabet, update_solver=benchmark_type != BenchmarkType.ICE)

    while True:
        query = learner.get_query()
        if query.data[0] == QueryType.MEMBERSHIP:
            nb_membership_run += 1
            word, unknowns = query.data[1]
            answer = teacher.answer_membership_query(word, unknowns)
            query.answer(answer)
        elif query.data[0] == QueryType.EQUIVALENCE:
            nb_equivalence_run += 1
            hypothesis = query.data[1]
            answer = teacher.answer_equivalence_query(hypothesis)
            if answer[0] is None:
                break
            query.answer(answer)
        elif query.data[0] == QueryType.ERROR:
            logger.warning(f"Error in learning loop:\n{query.data[1]}")
            return

    return hypothesis, nb_membership_run, nb_equivalence_run


def run_one(filepath, nb_repeats=10, benchmark_type=BenchmarkType.ICE):
    teacher = convert_transducer_to_lice_teacher(filepath)
    if benchmark_type != BenchmarkType.ICE:
        teacher = UnknownInductiveTeacher(teacher, benchmark_type == BenchmarkType.BAD)
    nb_states = []
    times = []
    nb_memberships = []
    nb_equivalence = []

    for i in range(nb_repeats):
        logger.info(f"Run n°{i + 1} of file {filepath}: {benchmark_type}")
        start_time = time.time()

        res = one_exec(teacher, benchmark_type=BenchmarkType.ICE)
        if res is None:
            return
        hypothesis, nb_membership_run, nb_equivalence_run = res

        end_time = time.time()
        nb_states.append(hypothesis.get_nb_states())
        times.append(end_time - start_time)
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
    base_blacklist = ["Dijkstra.txt", "Dijkstra-ring.txt", "german-protocol.txt", "Szymanski.txt", "Szymanski-buggy.txt", "water-jug.txt", "dining-cryptographers.txt", "kanban-binary-encoding.txt", "kanban-unary-encoding.txt"]
    post_init_blacklist = ["german-protocol.txt", "Szymanski.txt", "Szymanski-buggy.txt", "water-jug.txt", "dining-cryptographers.txt", "kanban-unary-encoding.txt"]
    pre_bad_blacklist = ["Dijkstra.txt", "german-protocol.txt", "Szymanski-buggy.txt", "dining-cryptographers.txt", "kanban-binary-encoding.txt", "kanban-unary-encoding.txt"]
    run_benchmarks("../models/transducers", blacklist=base_blacklist)
    #run_benchmarks("../models/transducers", blacklist=post_init_blacklist, save="tests/post_init_benchmark.csv", benchmark_type=BenchmarkType.INIT)
    #run_benchmarks("../models/transducers", blacklist=pre_bad_blacklist, save="tests/pre_bad_benchmark.csv", benchmark_type=BenchmarkType.BAD)
