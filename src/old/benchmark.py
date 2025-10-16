from lice_sat import CachedUnsureLStar
from oracle import Oracle
import time
import os
import numpy as np

def run_one(filepath):
    print(f"Learning {filepath}")
    oracle = Oracle(filepath)
    nb_memberships = 0
    nb_equivalence = 0

    start_time = time.time()
    l = CachedUnsureLStar(['0', '1'])
    while True:
        q = l.get_query()
        if q.data is None:
            print(f"Could not finish {filepath}")
            return 0, None, None, None
        if isinstance(q.data, str):
            nb_memberships += 1
            w = q.data
            q.answer(oracle.answer_membership_query(w))
        else:
            nb_equivalence += 1
            cex = oracle.answer_equivalence_query(q.data)
            if cex is None:
                break
            cex = ''.join(cex)
            q.answer(cex)
    end_time = time.time()
    print(f"{filepath} done in {end_time - start_time} seconds")
    return l.get_hypothesis().get_nb_states(), end_time - start_time, nb_memberships, nb_equivalence

def save_benchmark(filepath, sizes, times, nb_memberships, nb_equivalence):
    sizes.sort()
    f = open(filepath, 'w')
    f.write("DFA Size,Number of Benchmarks,Mean learning time,Membership queries,Equivalence queries")

    for size in sizes:
        arr = np.array(times[size])
        memberships = np.array(nb_memberships[size])
        equivalence = np.array(nb_equivalence[size])
        f.write(f"\n{size},{arr.size},{arr.mean():.5f},{memberships.mean():.5f},{equivalence.mean():.5f}")

    f.close()

def benchmark_alpharegex():
    times = {}
    memberships = {}
    equivalences = {}

    main_path = "../../inductiveteacher/ecoop23-artifact/benchmarks/lee_alpharegex"
    l = os.listdir(main_path)
    l.remove('LICENSE')
    files_with_errors = []

    for file in l:
        size, length, nb_memberships, nb_equivalence = run_one(os.path.join(main_path, file))
        if size == 0:
            files_with_errors.append(os.path.join(main_path, file))
            continue
        if size not in times.keys():
            times[size] = []
            memberships[size] = []
            equivalences[size] = []
        times[size].append(length)
        memberships[size].append(nb_memberships)
        equivalences[size].append(nb_equivalence)

    save_benchmark("tests/benchmark_alpharegex_results.csv", list(times.keys()), times, memberships, equivalences)


def benchmark_oliveira():
    times = {}
    memberships = {}
    equivalences = {}

    avoid = ["../../inductiveteacher/ecoop23-artifact/benchmarks/oliveira/04_07/randm07.02.02.18.020_0030.01.aba.beta", "../../inductiveteacher/ecoop23-artifact/benchmarks/oliveira/04_09/randm08.02.02.11.020_0030.05.aba.beta"]
    main_path = "../../inductiveteacher/ecoop23-artifact/benchmarks/oliveira"
    walk = os.walk(main_path)
    files_with_errors = []
    for curr_dir in walk:
        print(curr_dir)
        if curr_dir[0] == main_path:
            continue
        for file in curr_dir[2]:
            if os.path.join(curr_dir[0], file) in avoid:
                continue
            size, length, nb_memberships, nb_equivalence = run_one(os.path.join(curr_dir[0], file))
            if size == 0:
                files_with_errors.append(os.path.join(main_path, file))
                continue
            if size not in times.keys():
                times[size] = []
                memberships[size] = []
                equivalences[size] = []
            times[size].append(length)
            memberships[size].append(nb_memberships)
            equivalences[size].append(nb_equivalence)

    save_benchmark("tests/benchmark_oliveira_results.csv", list(times.keys()), times, memberships, equivalences)


if __name__ == "__main__":
    benchmark_alpharegex()
