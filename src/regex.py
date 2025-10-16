#!/bin/env python3

"""from automata back to regex"""
import automata
import z3

class ReBuilder(object):
    """Abstract class representing how to build a regular language.
    To be inherited/implemented for a given output type"""

    def get_empty(self):
        """Return empty lang"""
        raise NotImplementedError
    
    def get_epsilon(self):
        """Return empty word"""
        raise NotImplementedError

    def concat(self, a, b):
        """Return the concatenation of a and b"""
        raise NotImplementedError

    def plus(self, a, b):
        """Return the disjunction of a and b"""
        raise NotImplementedError

    def star(self, a):
        """Return the kleene star of a"""
        raise NotImplementedError

    def from_letter(self, a):
        """Return the single letter language"""
        raise NotImplementedError

class StrBuilder(ReBuilder):

    def get_empty(self):
        return "{}"
    def get_epsilon(self):
        return "ε"
    def concat(self, a, b):
        return a + b
    def plus(self, a, b):
        return f"({a}+{b})"
    def star(self, a):
        return f"({a})*"
    def from_letter(self, a):
        return a


class Z3Builder(ReBuilder):
    def get_empty(self):
        return z3.Empty(z3.ReSort(z3.StringSort()))
    def get_epsilon(self):
        return z3.Re("")
    def concat(self, a, b):
        return z3.Concat(a, b)
    def plus(self, a, b):
        return z3.Union(a, b)
    def star(self, a):
        return z3.Star(a)
    def from_letter(self, a):
        return z3.Re(a)

def test_simple_auto():
    target = automata.MatrixNFA(
        [0], [0],
        {0: {'a': [1]},
         1: {'a': [2], 'b': [0]},
         2: {'b': [0]},
        }
    )
    #target.show()

    print(target.to_regex(StrBuilder()))
    

def test_aboraab_star():
    target = automata.Kleene(automata.Disjunction(
         automata.SingleWordAcceptor("ab"),
         automata.SingleWordAcceptor("aab"),
    ))
    target = automata.Determinization(target)
    target.show()
    print(target.to_regex(StrBuilder()))

def test_empty():
    target = automata.MatrixNFA(
        [0], [1],
        {0: {'a': [0], 'b': [0]},
        }
    )
    target.show()
    print(target.to_regex(Z3Builder()))
    

if __name__ == "__main__":
    test_empty()


