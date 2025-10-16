#!/bin/env python3

"""Separating language experiments"""

import functools
from time import time

from lice_sat import CachedLICE, QueryType as QT

# TODO: this is bugged
def get_all_replacements(word, acc=None):
    if 'X' in word:
        raise NotImplementedError("Wildcard not supported")
    if acc is None:
        acc = []
    if not 'X' in word:
        acc.append(word)
        return acc

    acc = get_all_replacements(word.replace('X', '0'), acc)
    return get_all_replacements(word.replace('X', '1'), acc)

#def _acceptance(auto, word, wildcard='X'):
#    """Check if the word (list of letters) is accepted.
#    """
#    cur = set(auto.get_initial())
#    for x in word:
#        letters = (x,) if x != 'X' else auto.alphabet
#        for st1 in cur:
#            tmp = {dst for dst in auto.get_succ(st1, l) for l in letters}
#            cur = tmp
#    return {self.is_accepting(st) for st in cur}

@functools.cmp_to_key
def _compare_keys(item1, item2):
    """Compare function for target language dict.
    shorter words first.
    """
    word1_l = len(item1[0])
    word2_l = len(item2[0])
    if word1_l == word2_l:
        if item1[0] < item2[0]:
            return -1
        elif item1[0] > item2[0]:
            return 1
        return 0
    return word1_l - word2_l


class Oracle:
    def __init__(self, filepath):
        self.language = dict()
        self.alphabet = ['0', '1']

        file = open(filepath, "r")
        lines = file.readlines()
        file.close()

        self.use_default = ';' not in lines[0]

        if self.use_default:
            for line in lines:
                line_content = line.strip('\n').split(',')
                words = get_all_replacements(line_content[0], [])
                for word in words:
                    self.language[word] = line_content[1] == '+'
        else:
            for line in lines:
                line_content = line.strip('\n').split(';')
                self.language[line_content[0]] = line_content[1] == '+'
        old_dict = self.language
        self.language = dict(sorted(self.language.items(), key=_compare_keys))
        for k in old_dict:
            assert(old_dict[k] == self.language[k])
        assert(self.language.keys() == old_dict.keys())

    def membership_query(self, word, assumptions=[]):
        if word not in self.language.keys():
            yield from ()
        else:
            yield self.language[word]

    def equivalence_query(self, hyp):
        for word in self.language:
            if hyp.membership(word) is not self.language[word]:
                return word
        return None


if __name__ == "__main__":
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/04_07/randm07.02.02.18.020_0030.01.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s04/randm04.02.02.01.020_0030.01.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s05/randm05.02.02.04.020_0030.05.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s06/randm06.02.02.04.020_0030.05.aba.beta")
    oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s07/randm07.02.02.19.020_0030.05.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s08/randm08.02.02.02.020_0030.01.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s08/randm08.02.02.19.020_0030.05.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s09/randm09.02.02.19.020_0030.05.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s10/randm10.02.02.19.020_0030.03.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s11/randm11.02.02.18.020_0030.04.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s12/randm12.02.02.14.020_0030.01.aba.beta")
    #oracle = Oracle("../../ecoop23-artifact/benchmarks/oliveira/s12/randm12.02.02.17.020_0030.03.aba.beta")

    #oracle = Oracle("../../ecoop23-artifact/benchmarks/example.txt")
    alpha = ['0', '1']
    l = CachedLICE(alpha)

    nb_memberships = 0
    nb_equivalence = 0

    start_time = time()
    while True:
        q = l.get_query()
        if q.data[0] == QT.MEMBERSHIP:
            nb_memberships += 1
            print(f"Query {q.data[1]}")
            ans = list(oracle.membership_query(q.data[1]))
            print(f"Got: {ans}")
            if not ans:
                ans = None
            else:
                ans = ans[0]
            q.answer((ans, None, None))
        elif q.data[0] == QT.EQUIVALENCE:
            nb_equivalence += 1
            hyp = q.data[1]
            print(hyp.tab)
            print(hyp.acc)
            print(hyp.init)
            cex = oracle.equivalence_query(hyp)
            print(f"Cex = {cex}")
            if cex is None:
                print(f"Automaton found with {hyp.get_nb_states()} states !")
                break
            cex = ''.join(cex)
            q.answer((cex,None))
    end_time = time()
    print(f"Elapsed time: {end_time - start_time}, {nb_memberships} membership queries, {nb_equivalence} equivalence queries")
