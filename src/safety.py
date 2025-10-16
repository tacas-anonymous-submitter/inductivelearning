#!/bin/env python3

"""
Learning a regular invariant for safety checking
"""

import automata
from lice_sat import L_ICE, QueryType
import rmcutils


# IdMAT: the equivalence can return an inductive pair
INDUCTIVE = True

# If UNSURE and INDUCTIVE = False, what is the default answer
STRICT = False

# Sanity checks
SANITY = True


def analysis(trans, reg_input, reg_bad):
    assert set(reg_input.alphabet) == set(reg_bad.alphabet)
    print(reg_input.alphabet)
    l = L_ICE(reg_input.alphabet, rs=True, verbose=1)
    membership = rmcutils.SafetyMemOracle(reg_input, reg_bad, trans)
    equivalence = rmcutils.EquivalenceOracle(membership)
    oldh = None
    while True:
        q = l.get_query()
        if q.data[0] == QueryType.MEMBERSHIP:
            w = q.data[1]
            print(f"* Query {w}...", end="")
            a = membership.query(q.data[1], q.data[2])
            if type(a) == bool:
                res = (a, None, None)
            elif a == w:
                res = (None, None, None)
            elif a[0] == w:  # a = (w,w_other)
                res = (None, a[1], True)
            elif a[1] == w:  # a = (w_other, w)
                res = (None, a[0], False)
            else:
                raise NotImplementedError(f"* Weird answer from mem_o: {a}")
            # If MAT, replace with default answer
            if not INDUCTIVE and type(res[0]) != bool:
                res = (not STRICT, None, None)
            print(f" --> {res}")
            q.answer(res)
        elif q.data[0] == QueryType.EQUIVALENCE:
            h = q.data[1]
            if SANITY:
                # has the hypothesis changed ?
                if oldh is not None:
                    diff = automata.SymmetricDifference(h, oldh)
                    # assert(automata.find_word(diff) is not None)
                oldh = h
            cex = equivalence.query(h)
            print(f"* Got counterexample for hypothesis: {repr(cex)}")
            if cex is None:
                h.show("* Inductive invariant found !")
                return True
            if type(cex) == tuple:
                if not INDUCTIVE:
                    if STRICT:
                        res = (cex[0], None)
                    else:
                        res = (cex[1], None)
                else:
                    res = cex
                if SANITY:
                    assert type(membership.query(cex[0]) != bool)
                    assert type(membership.query(cex[1]) != bool)
                    assert h.membership(cex[0]) and not h.membership(cex[1])
            else:
                # Simple CEX
                if SANITY:
                    assert membership.query(cex) != h.membership(cex)
                res = (cex, None)

            print(f"* Returning CEX: {res}")
            q.answer(res)
        else:
            raise NotImplemented(f"* Unknown query type of {q}")


if __name__ == "__main__":
    import evenprot
    # this works (restricted to two tokens)
    # analysis(evenprot.trans, evenprot.init_even, evenprot.bad_simple)
    # analysis(evenprot.trans, evenprot.init_even_all, evenprot.bad_simple)

    # These are harder …
    # analysis(evenprot.trans, evenprot.init_even, evenprot.bad_mild)
    analysis(evenprot.trans, evenprot.init_odd, evenprot.bad_end)
    # analysis(evenprot.trans, evenprot.init_odd, evenprot.bad)
