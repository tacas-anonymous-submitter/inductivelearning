#!/bin/env python3

import lstarthreaded
import automata
import z3
import enum
import itertools
import time
import automata
from graph import Graph


class UnsureAnswer(enum.Enum):
    TRUE = True
    FALSE = False
    UNKNOWN = '?'

class QueryType(enum.Enum):
    MEMBERSHIP = 1
    EQUIVALENCE = 2
    ERROR = 0


class UnsureLStar(lstarthreaded.LStar):
    
    def __init__(self, alphabet):
        super().__init__(alphabet)
        # TODO: common list of clauses to always add (for example for
        # individual membership words)
        #self._common = []

    def membership_query(self, word):
        return self.query(word)

    def equivalence_query(self, hypothesis):
        return self.query(hypothesis)

    def error_query(self, message):
        return self.query(message)
    
    ## Variables of interest
    def var_word(self, word):
        """Return a variable for word membership. Strictly speaking, it can
        be any Z3 expression"""
        status = self.membership_query(word)
        if status in [True, False]:
            return z3.BoolVal(status)
        elif self._eps == ():
            return z3.Bool("x_" + '-'.join(word))
        else:
            return z3.Bool("x_" + str(word))
    
    def var_base(self, word):
        """Return the variable for a word to be in the base"""
        if self._eps == ():
            return z3.Bool("b_" + '-'.join(word))
        return z3.Bool("b_" + str(word))


    _needed_vars = {}
    def var_needed(self, word, letter):
        """Return the variable for a word+letter to be required as prefix (for
        UNSAT core)"""
        v = z3.Bool(f"n_{str(word)},{str(letter)}")
        return v
    
    def var_eq(self, p1, a, p2):
        """Return the variable for a word p1·a to be congruent
        to p2"""
        return z3.Bool(f"e_{str(p1)},{str(a)},{str(p2)}")
    
    ## Actual algorithm
    def learning_loop(self):
        self._prefixes = [self._eps]
        self._suffixes = [self._eps]
        while True:
            self._build_solver()
            while self._solver.check() == z3.sat:
                m = self._solver.model()
                hyp = self._build_hyp(m)
                cex = self.equivalence_query(hyp)
                self._add_cex_suffixes(cex, m, hyp)
                self._add_cex_solver(cex, m, hyp)
            # Not sat anymore, check for the core
            self._add_pref(self._solver.unsat_core())

    def _print_current(self):
        """Print the current observation table"""
        plen = max(len(p + a) for p in self._prefixes for a in self.alphabet)
        print(f" {' '*plen} ", end ='')
        sep = '-'*(plen+3)
        for s in self._suffixes:
            if s == self._eps:
                s = 'ε'
            print(f'| {s} ',end='')
            sep += '-'*len(f'| {s} ')
        print('\n'+sep)
        def line(entry):
            print(f" {entry.ljust(plen)} |", end='')
            for s in self._suffixes:
                if s == self._eps:
                    s = 'ε'
                print(f" {int(self.membership_query(entry + s))}{' '*(len(s))}|", end='')
            print("")
        for p in self._prefixes:
            line(p)
        print(sep)
        for p in self._prefixes:
            for a in self.alphabet:
                if p +a not in self._prefixes:
                    line(p + a)

    def _build_hyp(self, model):
        """Build an hypothesis from a SAT model"""
        tab = {}
        acc = []
        for src in self._prefixes:
            if not model[self.var_base(src)]:
                continue
            tab[src] = {}
            if model[self.var_word(src)] or (self.membership_query(src) == True):
                acc.append(src)
            for (a,dst) in itertools.product(self.alphabet, self._prefixes):
                if model[self.var_eq(src, a, dst)]:
                    tab[src][a] = dst
        return lstarthreaded.DFAFromTab(self.alphabet, tab, self._eps, acc)

    def _add_cex_suffixes(self, word, model, hyp):
        """Add a counterexample to the set of suffixes for next iteration
        """
        # TODO : peut-on trouver le bon suffixe séparant, tout de suite,
        # ou est-ce que l'oracle répond toujours "don't know" ?
        # --> benchmarks ?
        for i in range(len(word)):
            s = word[i:]
            if s not in self._suffixes:
                self._suffixes.append(s)

    def _add_cex_solver(self, word, model, hyp):
        """Add a counterexample
        to the current solver without recomputing the whole solver
        """
        # We build a formula about the current run
        run = []
        state = self._eps
        for a in word:
            nstate = hyp.tab[state][a]
            run.append(self.var_eq(state, a, nstate))
            state = nstate
        # Final acceptance ?
        if state in hyp.acc:
            run.append(self.var_word(state))
        else:
            run.append(z3.Not(self.var_word(state)))
        # TODO: run should currently be satisfied
        form = z3.Not(z3.And(run))
        #print(form)
        self._solver.add(form)

    def get_concatenate(self, p, a):
        if self._eps == ():
            pa = p + (a,)
        else:
            pa = p + a
        return pa
        
    def _add_pref(self, core):
        #print(core)
        added = False
        for (p,a) in itertools.product(self._prefixes, self.alphabet):
            if self.var_needed(p, a) in core:
                pa = self.get_concatenate(p, a)
                if pa in self._prefixes:
                    continue
                added = True
                self._prefixes.append(pa)
        if not added:
            print("Warning: unsat core doesn't contain anything useful!")
            print(core)
            # Send an error query to warn teacher thread
            self.error_query(None)

    def _build_solver(self):
        """Build a new solver with the current set of pre/suf-fixes"""
        self._solver = z3.Solver()
        s = self._solver
        # base: is non-empty prefix-closed
        s.add(self.var_base(self._eps))
        for (p,a) in itertools.product(self._prefixes, self.alphabet):
            # no need for xxx -> b_ε since b_ε is enforced
            if p != self._eps:
                s.add(z3.Implies(self.var_base(self.get_concatenate(p, a)), self.var_base(p)))
            # If base, it should have an equivalent successor
            #print(f"track ({p},{a}) with {self.var_needed(p,a)}")
            s.assert_and_track(
                z3.Implies(self.var_base(p),
                    z3.Or([self.var_eq(p, a, q) for q in self._prefixes])),
                self.var_needed(p, a)
            )
            self._build_eq_unique(p, a)
            for q in self._prefixes:
                # If q is used for an equivalence, it should be in base
                s.add(z3.Implies(self.var_eq(p, a, q), self.var_base(q)))
                self._build_diff(p, a, q)

    def _build_eq_unique(self, p, a):
        """Equations stating that there should be an only equivalent state"""
        eqs = [self.var_eq(p, a, q) for q in self._prefixes]
        for i in range(len(eqs)):
            for j in range(i+1, len(eqs)):
                self._solver.add(z3.Not(z3.And(eqs[i], eqs[j])))

    def _build_diff(self, p, a, q):
        """Build all conditions necessary for p+a and q to be equivalent"""
        pa = self.get_concatenate(p, a)
        if pa == q:
            return # by definition, these are equivalent
        cond = []
        for s in self._suffixes:
            v1, v2 = self.var_word(pa + s), self.var_word(q + s)
            # quit it if v1 != v2 and are not variables
            cond.append(v1 == v2)
        self._solver.add(z3.Implies(self.var_eq(p, a, q), z3.And(cond)))


class CachedUnsureLStar(UnsureLStar):
    def __init__(self, alphabet):
        super().__init__(alphabet)

    def query(self, data):
        if data not in self._obs:
            self._obs[data] = super().query(data)
        return self._obs[data]




class L_ICE(UnsureLStar):
    def __init__(self, alphabet, update_solver=False):
        super().__init__(alphabet)
        self.unknown_graph = Graph()
        self.update_solver = update_solver

    def membership_query(self, word):
        if word in self._obs:
            return self._obs[word]

        data = (QueryType.MEMBERSHIP, (word, self.unknown_graph.get_nodes()))
        membership, link, link_is_post = self.query(data)
        self._obs[word] = membership
        if membership is None:
            self.unknown_graph.add_node(word)
            if link is not None:
                if link_is_post:
                    self.unknown_graph.add_edge(word, link)
                else:
                    self.unknown_graph.add_edge(link, word)
        else:
            self.unknown_graph.remove_node(word)
        return membership

    def equivalence_query(self, hypothesis):
        data = (QueryType.EQUIVALENCE, hypothesis)
        return self.query(data)

    def error_query(self, message):
        data = (QueryType.ERROR, message)
        return self.query(data)

    def _build_solver(self):
        super()._build_solver()
        for unknown in self.unknown_graph.get_nodes():
            for follow in self.unknown_graph.get_neighbors(unknown):
                self._solver.add(z3.Implies(self.var_word(unknown), self.var_word(follow)))

    def _add_double_cex_solver(self, cex1, cex2, m, hyp):
        run = []
        state = self._eps
        for letter in cex1:
            nstate = hyp.tab[state][letter]
            run.append(self.var_eq(state, letter, nstate))
            state = nstate
        end_state1 = state
        state = self._eps
        for letter in cex2:
            nstate = hyp.tab[state][letter]
            run.append(self.var_eq(state, letter, nstate))
            state = nstate
        end_state2 = state
        missing_link = z3.Not(z3.Implies(self.var_word(end_state1), self.var_word(end_state2)))
        run.append(missing_link)
        form = z3.Not(z3.And(run))
        self._solver.add(form)

    def learning_loop(self):
        self._eps = ()
        self._prefixes = [self._eps]
        self._suffixes = [self._eps]
        while True:
            self._build_solver()
            while self._solver.check() == z3.sat:
                m = self._solver.model()
                hyp = self._build_hyp(m)
                cex1, cex2 = self.equivalence_query(hyp)
                if cex2 is None:
                    self._add_cex_suffixes(cex1, m, hyp)
                    self._add_cex_solver(cex1, m, hyp)
                else:
                    self._add_cex_suffixes(cex1, m, hyp)
                    self._add_cex_suffixes(cex2, m, hyp)
                    self._add_double_cex_solver(cex1, cex2, m, hyp)
                if self.update_solver:
                    self._build_solver()
            # Not sat anymore, check for the core
            self._add_pref(self._solver.unsat_core())


def test_aevenbodd():
    auto = lstarthreaded.DFAFromTab(['a', 'b'],
        {'00': {'a': '10', 'b': '01'},
         '01': {'a': '11', 'b': '00'},
         '10': {'a': '00', 'b': '11'},
         '11': {'a': '01', 'b': '10'}}, '00', ['01'])
    l = UnsureLStar(auto.alphabet)
    while True:
        q = l.get_query()
        if isinstance(q.data, str):
            w = q.data
            q.answer(w.count('a') % 2 == 0 and w.count('b') % 2 == 1)
        else:
            print(q.data.tab)
            print(q.data.acc)
            print(q.data.init)
            #q.data.show()
            cex = automata.find_word(automata.Difference(auto, q.data))
            print(f"Cex = {cex}")
            if cex is None:
                print("Automaton found !")
                break
            cex = ''.join(cex)
            q.answer(cex)
            #print("Don't know how to answer")
            #break


if __name__ == '__main__':
    test_aevenbodd()
    time.sleep(2)
