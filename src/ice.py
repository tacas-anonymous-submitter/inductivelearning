#!/bin/env python3

"""SAT-based learning"""
import z3
from z3 import Int, Bool, Or, And, Not, Implies
import automata
from ismt import Ostrich, Z3
import utils

class ICELearner(object):
    def __init__(self, alphabet, n = 1):
        """An equivalence oracle is allowed to return None (if model
        learned), a counterexample, or a pair (u,v) such that if u is in L,
        then v should be too"""
        self.alphabet = alphabet

        # Current size of hypothesis auto
        self._n = n
        
        # Current z3 solver (for auto of size n)
        self._solver = None

        self._pos = set()
        self._neg = set()
        self._pair = set()
        self._w = self._pos.union(self._neg)

        self._build_form()

    def _build_form(self):
        self._solver = Z3(debug=False)        

        states = range(self._n) # size of automaton 
        self._w = self._pos.union(self._neg)
        for i in self._pair:
            self._w.add(i[0])
            self._w.add(i[1])

        d = {} # delta: transition

        for p in states:
            for a in self.alphabet:
                for q in states:
                    d[(p, a, q)] = Bool(f"d_{p}_{a}_{q}")  # Transition function
        
        # Add constraints to ensure that the transition function is deterministic
        for p in states:
            for a in self.alphabet:
                self._solver.add(Or([d[(p, a, q)] for q in states]))  # At least one transition for each (p, a) pair
                for q in states:
                    for q_ in states:
                        if q != q_:
                            self._solver.add(Or(Not(d[(p, a, q)]), Not(d[(p, a, q_)])))  # Only one transition for each (p, a) pair

        # auxiliary formula w
        prefix = utils.prefix_set(self._w)

        for u in prefix:
            self._solver.add(Bool(f"acc_{u}") == Or([And(Bool(f"f_{q}"), Bool(f"x_{u}_{q}")) for q in states]))
            for q in states:
                for q_ in states:
                    if len(u)>0:
                        self._solver.add(Implies(And(Bool(f"x_{u[:-1]}_{q}"), d[(q, u[-1], q_)]), Bool(f"x_{u}_{q_}")))
                    if q != q_:
                        self._solver.add(Or(Not(Bool(f"x_{u}_{q}")), Not(Bool(f"x_{u}_{q_}")))) 

        #initial q0   
        self._solver.add(Bool(f"x__0"))

        # positive cex constraint
        for u in self._pos:
            for q in states:
                self._solver.add(Implies(Bool(f"x_{u}_{q}"),(Bool(f"f_{q}"))))

        # negative cex constraint
        for u in self._neg:
            for q in states:
                self._solver.add(Implies(Bool(f"x_{u}_{q}"), Not(Bool(f"f_{q}"))))

        # inductive cex constraint
        for (u,v) in self._pair:
            self._solver.add(Implies(Bool(f"acc_{u}"), Bool(f"acc_{v}")))
        
        
    def solve_pos_ex(self, cex):
        self._pos.add(cex) # insert the positive cex into pos set

        prefix = utils.prefix_set({cex})
        
        states = range(self._n)

        for u in prefix:
            self._solver.add(Bool(f"acc_{u}") == Or([And(Bool(f"f_{q}"), Bool(f"x_{u}_{q}")) for q in states]))
            for q in states:
                for q_ in states:
                    if len(u)>0:
                        self._solver.add(Implies(And(Bool(f"x_{u[:-1]}_{q}"), Bool(f"d_{q}_{u[-1]}_{q_}")), Bool(f"x_{u}_{q_}")))
                    if q != q_:
                        self._solver.add(Or(Not(Bool(f"x_{u}_{q}")), Not(Bool(f"x_{u}_{q_}")))) 

        for q in states:
            self._solver.add(Implies(Bool(f"x_{cex}_{q}"),(Bool(f"f_{q}"))))


    def solve_neg_ex(self, cex):
        self._neg.add(cex) # insert the negative cex into neg set

        prefix = utils.prefix_set({cex})
        states = range(self._n)
        for u in prefix:
            self._solver.add(Bool(f"acc_{u}") == Or([And(Bool(f"f_{q}"), Bool(f"x_{u}_{q}")) for q in states]))
            for q in states:
                for q_ in states:
                    if len(u)>0:
                        self._solver.add(Implies(And(Bool(f"x_{u[:-1]}_{q}"), Bool(f"d_{q}_{u[-1]}_{q_}")), Bool(f"x_{u}_{q_}")))
                    if q != q_:
                        self._solver.add(Or(Not(Bool(f"x_{u}_{q}")), Not(Bool(f"x_{u}_{q_}")))) 

        for q in states:
            self._solver.add(Implies(Bool(f"x_{cex}_{q}"), Not(Bool(f"f_{q}"))))

    def solve_inductive_pair(self, cex):
        self._pair.add(cex) # insert inductive cex into pair set 

        prefix = utils.prefix_set({cex[0], cex[1]}) 
        states = range(self._n)
        for u in prefix:
            self._solver.add(Bool(f"acc_{u}") == Or([And(Bool(f"f_{q}"), Bool(f"x_{u}_{q}")) for q in states]))
            for q in states:
                for q_ in states:
                    if len(u)>0:
                        self._solver.add(Implies(And(Bool(f"x_{u[:-1]}_{q}"), Bool(f"d_{q}_{u[-1]}_{q_}")), Bool(f"x_{u}_{q_}")))
                    if q != q_:
                        self._solver.add(Or(Not(Bool(f"x_{u}_{q}")), Not(Bool(f"x_{u}_{q_}")))) 

        self._solver.add(Implies(Bool(f"acc_{cex[0]}"), Bool(f"acc_{cex[1]}")))


    def get_hyp(self):
        while self._solver.check() == z3.unsat:
            self._n += 1
            print("-----------------------Automaton Size of N: {0}-----------------------".format(self._n))
            self._build_form()
        return DFAModel(self.alphabet, self._solver.model(), self._n)
    

class DFAModel(automata.NFA):
    def __init__(self, alphabet, model, n):
        super().__init__(alphabet)
        self.model = model
        self.size = n
    
    def getNbStates(self):
        return self.size

    def get_succ(self, src, letter):
        for i in range(self.size):
            assert(Bool('d_{0}_{1}_{2}'.format(src, letter,i)) in self.model.keys())
            if self.model[Bool('d_{0}_{1}_{2}'.format(src, letter, i))]:
                yield i    
            
    def get_initial(self):
        yield 0

    def is_accepting(self, st):
        if Bool('f_%d' % st) not in self.model:
            return True
        return bool(self.model[Bool('f_%d' % st)])

def test_runeven():
    l = ICELearner(['a','b', 'c'])
    l.solve_pos_ex(("abc"))
    a = l.get_hyp()
    a.show()


if __name__ == '__main__':
    test_runeven()
    
