#!/bin/env python3

"""
Learning a regular invariant for safety checking.
"""

import argparse
import time

import automata
from lice_sat import CachedLICE, QueryType
import rmcutils
import separability
import models


def load_sep(args, out):
    oracle = separability.Oracle(args.fname)
    out("** Model size", len(oracle.language))
    return (oracle.alphabet, oracle.membership_query, oracle.equivalence_query)


def load_rts(args, out):
    """Returns alphabet, membership and equivalence oracles"""
    init, bad, trans = models.parse_file(args.fname)
    assert set(init.alphabet) == set(bad.alphabet)
    if args.strict is None:
        membership = rmcutils.SafetyMemOracle(init, bad, trans)
    else:
        membership = rmcutils.SureSafetyMemOracle(
            init, bad, trans, strict=args.strict
        )
    equivalence = rmcutils.EquivalenceOracle(membership)
    out(
        "** Model size (init/bad/trans/alphabet)",
        f"{init.get_nb_states()}-{bad.get_nb_states()}-{trans.get_nb_states()}-{len(init.alphabet)}",
    )
    return (init.alphabet, membership.query, equivalence.query)


def load_python_rts(args, out):
    """Returns alphabet, membership and equivalence oracles."""
    init, bad, trans = models.PYTHON_RTS[args.fname]
    assert set(init.alphabet) == set(bad.alphabet)
    if args.strict is None:
        membership = rmcutils.SafetyMemOracle(init, bad, trans)
    else:
        membership = rmcutils.SureSafetyMemOracle(
            init, bad, trans, strict=args.strict
        )
    equivalence = rmcutils.EquivalenceOracle(membership)
    out(
        "** Model size (init/bad/trans/alphabet)",
        f"{init.get_nb_states()}-{bad.get_nb_states()}-{trans.get_nb_states()}-{len(init.alphabet)}",
    )
    return (init.alphabet, membership.query, equivalence.query)


def analysis(args, out, alphabet, mem, equiv):
    l = CachedLICE(
        alphabet,
        use_min=args.min,
        use_rs=args.rs,
        shorter_suffixes=args.shorten,
        verbose=args.verbosity,
    )
    start_time = time.time()
    mem_c = 0
    eq_c = 0
    oldh = None
    while True:
        q = l.get_query()
        if q.data[0] == QueryType.MEMBERSHIP:
            mem_c += 1
            w = q.data[1]
            # if args.verbosity > 1:
            #     print(f"* Query {w}...", end="")
            # if args.verbosity > 1:
            #     print(f"--> {a}")
            try:
                g = mem(q.data[1], q.data[2])
                # Pick first answer returned by generator g
                a = next(g)
                # Sure answer
                if type(a) == bool: 
                    res = (a, None)
                # Unsure answer with inductive pairs
                elif type(a) == tuple:
                    res = (None, [a] + list(g))
                else:
                    raise NotImplementedError(f"Weird answer from MEM: {a}")
            except StopIteration:
                # Unsure answer, empty list of inductive pairs
                res = (None, [])

            # If MAT, replace with default answer
            if args.strict is not None and type(res[0]) != bool:
                res = (not args.strict, None, None)
            # if args.verbosity > 2:
            #     print(f"Effective answer: {res}")
            q.answer(res)
        elif q.data[0] == QueryType.EQUIVALENCE:
            eq_c += 1
            h = q.data[1]
            if args.sanity:
                # has the hypothesis changed ?
                if oldh is not None:
                    diff = automata.SymmetricDifference(h, oldh)
                    # assert(automata.find_word(diff) is not None)
                oldh = h
            cex = equiv(h)
            # if args.verbosity > 1:
            #     print(f"--> Got CEX: {repr(cex)}")
            if cex is None:
                break
            # Inductive CEX
            if type(cex) == tuple:
                if args.strict is None:
                    res = cex
                elif args.strict:
                    res = (cex[0], None)
                else:
                    res = (cex[1], None)

                if args.sanity:
                    assert type(next(mem(cex[0]), None) is None), (
                        "cex[0] mem status should be 'don't-know'"
                    )
                    assert type(next(mem(cex[1]), None) is None), (
                        "cex[1] mem status should be 'don't-know'"
                    )
                    assert h.membership(cex[0]) and not h.membership(cex[1]), (
                        "cex[0] should be accepted by h, but not cex[1]"
                    )
                    # assert list(mem(cex[0], [cex[1]])) == [cex]
                    a = list(mem(cex[0], (cex[1],)))
                    if a != [cex]:
                        raise Exception(f"{a} but expected {[cex]}")

            else:
                # Simple CEX
                if args.sanity:
                    assert next(mem(cex), None) != h.membership(cex)
                res = (cex, None)

            # if args.verbosity > 2:
            #     print(f"Effective CEX: {res}")
            q.answer(res)
        else:
            raise NotImplemented(f"! Unknown query type: {q}")
    out("Elapsed time", time.time() - start_time)
    t_t, l_t = l.get_runtimes()
    out("Teacher time", t_t)
    out("Learner time", l_t)
    out("Membership queries", mem_c)
    out("Equivalence queries", eq_c)
    out("Automaton size", h.get_nb_states())
    if args.auto:
        h.show(f"Final invariant")


parser = argparse.ArgumentParser()
parser.add_argument(
    "fname",
    help="model file name to load",
)
parser.add_argument(
    "-t",
    "--type",
    help="model file type: tr=transducer for RMC, python=native python code, sep=separability",
    choices=["tr", "sep", "python"],
    default="tr",
)
# parser.add_argument("-l", "--learner",
#    choices=['lice', 'lstar'],
#    default='lice',
#    help="Learner type: L^{ice} or classical L*")
parser.add_argument(
    "-v",
    "--verbosity",
    action="count",
    default=0,
    help="increase output verbosity (-v, -vv, -vvv)",
)
parser.add_argument(
    "-a",
    "--auto",
    action="store_true",
    help="show the final automaton",
)
parser.add_argument(
    "-m",
    "--min",
    default=True,
    action=argparse.BooleanOptionalAction,
    help="the solver will generate a minimal DFA",
)
parser.add_argument(
    "-r",
    "--rs",
    default=True,
    action=argparse.BooleanOptionalAction,
    help="Rivest-Schapire (R-S) counterexample analysis",
)
parser.add_argument(
    "--shorten",
    default=True,
    action=argparse.BooleanOptionalAction,
    help="R-S will look for the shortest distinguishing suffixes",
)
parser.add_argument(
    "--strict",
    default=None,
    action=argparse.BooleanOptionalAction,
    help="strict/non-strict MAT (returns False/True when unknown)",
)
parser.add_argument(
    "--sanity", default=False, action="store_true", help="Sanity checks"
)

if __name__ == "__main__":
    args = parser.parse_args()
    if args.verbosity > 2:
        print(args)

    if args.verbosity > 0:

        def out(label, s):
            print(f"{label}: {s}")
    else:

        def out(label, s):
            print(f"{s},", end="")

    if args.type == "tr":
        alpha, mem, equiv = load_rts(args, out)
    elif args.type == "python":
        alpha, mem, equiv = load_python_rts(args, out)
    elif args.type == "sep":
        alpha, mem, equiv = load_sep(args, out)
    else:
        raise NotImplementedError(f"Input type {args.type} not supported (yet)")

    analysis(args, out, alpha, mem, equiv)
