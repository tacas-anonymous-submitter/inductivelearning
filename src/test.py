#!/bin/env python3

import subprocess
import time
import z3
from z3 import Int, Bool
import automata

class Z3Learner(object):
    def __init__(self, alphabet):
        """An equivalence oracle is allowed to return None (if model
        learned), a counterexample, or a pair (u,v) such that if u is in L,
        then v should be too"""
        self.alphabet = alphabet

        # Current size of guessed auto
        self._n = 1
        
        # Current z3 solver (for auto of size n)
        self._solver = None
    
        # List of known counterexamples
        self._cex = []  # list of pairs (either (True, w), (False, w) or (u,v)

        # index of last cex variable
        self._cur = 0

        # build first hypo sat
        self._build_sat()

    def delta(self, i,l):
        return Int("delta_%d_%s" % (i,l))

    def _build_sat(self):
        self._solver = z3.Solver()
        self._cur = 0

        # Completeness
        self._solver.add(z3.And(
            list(   z3.And(0<= self.delta(i,l), self.delta(i,l) < self._n)
                    for i in range(self._n) for l in self.alphabet)
            ))

        for cex in self._cex:
            self._process_cex(cex)

    def add_cex(self, cex):
        self._cex.append(cex)
        self._process_cex(cex)

    def _process_cex(self, cex):
        (a,b) = cex

        fb = self.specify_word(b)
        if a == True:
            self._solver.add(fb)
        elif a == False:
            self._solver.add(z3.Not(fb))
        else:
            fa = self.specify_word(a)
            self._solver.add(z3.Implies(fa,fb))

    def specify_word(self, word):
        """Update the solver and return an expression satisfied iff given word is
        recognized by the automaton"""
        if len(word) == 0:
            return z3.Bool("f_0") # is 0 accepting
        
        pref = "q%d_" % self._cur
        self._cur += 1
        def tr(i, l):
            if i == 0:
                return self.delta(0, l) == Int(pref + "1")
            return z3.Or(list(
                      z3.And(Int(pref + str(i)) == k,
                             Int(pref + str(i+1)) == self.delta(k, l))
                      for k in range(self._n)))

        self._solver.add(z3.And(list(
                tr(i, l) for (i,l) in enumerate(word)
            )))
        last = Int(pref + str(len(word))) # variable for final state
        return z3.Or(list(
                z3.And(last == k, Bool('f_%d' % k)) for k in range(self._n)
              ))
    
    def get_hyp(self):
        while self._solver.check() == z3.unsat:
            print("Increment n")
            self._n += 1
            self._build_sat()
        
        return DFAModel(self.alphabet, self._solver.model(), self._n)

class Lstar(object):
    pass
    # TODO

class DFAModel(automata.NFA):
    def __init__(self, alphabet, model, n):
        super().__init__(alphabet)
        self.model = model
        
        l = alphabet[0]
        self.size = n
    
    def getNbStates(self):
        return self.size

    def get_succ(self, src, letter):
        yield self.model[Int('delta_%d_%s' % (src, letter))].as_long()

    def get_initial(self):
        yield 0

    def is_accepting(self, st):
        return bool(self.model[Bool('f_%d' % st)])

def test_show():
    auto = automata.ModulusBinary(2,4)
    auto.show()

def test_runeven():
    l = Z3Learner(['a'])
    a = l.get_hyp()
    a.show()
    l.add_cex((True, "aa"))
    a = l.get_hyp()
    a.show()
    l.add_cex((False, "a"))
    l.get_hyp().show()

def test_show():
    automata.NFA.trivial.show()

def test_show_mona():
    import mona
    a = mona.MonaDFA(open('tests/test.dfa', 'r'))
    a.show()
    f = open('tests/dump.dfa', 'w')
    a.monaDFA(f, a.variables, a.varorders)
    f.close()

def test_it():
    def nat():
        """Generator of natural (non-negative) integers"""
        n = 0
        while True:
            yield n
            n+=1
    
    # N² check
    seen = []
    for (i,x) in enumerate(automata.product_generator(nat(),nat())):
        if i > 20000:
            break
        seen.append(x)
    sseen = set(seen)
    assert (len(seen) == len(sseen)),"Collision for N²"
    assert ({(i,j) for i in range(100) for j in range(100)}.issubset(sseen)),\
        "Missing pairs"

    # Nx[a,b]
    seen = []
    for (i,x) in enumerate(automata.product_generator(nat(), iter(['a','b']))):
        if i > 10000:
            break
        seen.append(x)
    sseen = set(seen)
    assert (len(seen) == len(sseen)),"Collision for Nx[a,b]"
    assert ({(i,j) for i in range(100) for j in ['a','b']}.issubset(sseen)),\
        "Missing pairs"

    #[a,b]xN
    seen = []
    for (i,x) in enumerate(automata.product_generator(iter(['a','b']), nat())):
        if i > 10000:
            break
        seen.append(x)
    sseen = set(seen)
    assert (len(seen) == len(sseen)),"Collision for [a,b]xN"
    assert ({(i,j) for j in range(100) for i in ['a','b']}.issubset(sseen)),\
        "Missing pairs"

    #[a,b]x[0,5]
    seen = []
    for (i,x) in enumerate(automata.product_generator(iter(['a','b']), iter(range(6)))):
        seen.append(x)
    sseen = set(seen)
    assert (len(seen) == len(sseen)),"Collision for [a,b]x[0,5]"
    assert ({(i,j) for j in range(6) for i in ['a', 'b']}.issubset(sseen)),\
        "Missing pairs"

def test_enum():
    auto = automata.ModulusBinary(2,5)
    auto.show()
    for w in automata.enumerate_words(auto, 4):
        print(int("".join(str(c) for c in w), base=2))



def find_path(graph, start, end, path=[], weight=0):
    path = path + [(start, weight)]
    if start == end:
        return path
    if start not in graph:
        return None
    for node, edge_weight in graph[start]:
        if node not in [p[0] for p in path]:
            new_path = find_path(graph, node, end, path, edge_weight)
            if new_path:
                return new_path
    return None



if __name__ == '__main__':
    # test_runeven()

    # Example graph represented as an adjacency list with weights
    graph = {
        'A': [('B', 2), ('C', 1)],
        'B': [('A', 2), ('D', 3), ('E', 4), ('C',10)],
        'C': [('A', 1), ('F', 5)],
        'D': [('B', 3)],
        'E': [('B', 4), ('F', 1)],
        'F': [('C', 5), ('E', 1)]
    }

    # Find a path from node 'A' to node 'F'
    start_node = 'A'
    end_node = 'C'
    path = find_path(graph, start_node, end_node)

    if path:
        total_weight = sum([p[1] for p in path])
        print(f"Path from {start_node} to {end_node}: {' -> '.join([p[0] for p in path])} (Total Weight: {total_weight})")
    else:
        print(f"No path found from {start_node} to {end_node}")
