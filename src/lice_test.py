#!/bin/env python3
"""Quick test of Unsure L* and L^ICE."""

import automata
import lstarthreaded
from lice_sat import QueryType, UnsureLStar, CachedUnsureLStar, CachedLICE


def test_a_even_b_odd(verbose):
    """Learning the set of words with an even number of 'a's and an odd number
    of 'b's."""
    print("*** Learning test #1.")
    automaton = lstarthreaded.DFAFromTab(
        ["a", "b"],
        {
            "00": {"a": "10", "b": "01"},
            "01": {"a": "11", "b": "00"},
            "10": {"a": "00", "b": "11"},
            "11": {"a": "01", "b": "10"},
        },
        "00",
        ["01"],
    )
    learner = UnsureLStar(automaton.alphabet, True, True, verbose)
    while True:
        query = learner.get_query()
        query_type = query.data[0]
        if query_type == QueryType.MEMBERSHIP:
            word = query.data[1]
            query.answer(
                (word.count("a") % 2 == 0) and (word.count("b") % 2 == 1)
            )
        elif query_type == QueryType.EQUIVALENCE:
            hypothesis = query.data[1]
            print(hypothesis.tab)
            print(hypothesis.acc)
            counter_exple = automata.find_word(
                automata.Difference(automaton, hypothesis)
            )
            if counter_exple is None:
                print("*** Automaton found!")
                break
            counter_exple = "".join(counter_exple)
            query.answer(counter_exple)


def test_mod_3(verbose):
    """Learning a DFA in the class of languages such that:
    |w|a mod 3 = 0 -> ?
                 1    True
                 2    False
    """
    print("*** Learning test #2.")
    auto_pos = lstarthreaded.DFAFromTab(
        ["a", "b"],
        {
            "zero": {"a": "one", "b": "zero"},
            "one": {"a": "two", "b": "one"},
            "two": {"a": "zero", "b": "two"},
        },
        "zero",
        ["one"],
    )
    auto_neg = lstarthreaded.DFAFromTab(
        ["a", "b"],
        {
            "zero": {"a": "one", "b": "zero"},
            "one": {"a": "two", "b": "one"},
            "two": {"a": "zero", "b": "two"},
        },
        "zero",
        ["two"],
    )
    learner = CachedUnsureLStar(auto_pos.alphabet, True, True, verbose)
    while True:
        query = learner.get_query()
        query_type = query.data[0]
        if query_type == QueryType.MEMBERSHIP:
            word = query.data[1]
            if word.count("a") % 3 == 1:
                query.answer(True)
            elif word.count("a") % 3 == 2:
                query.answer(False)
            else:
                query.answer(None)
        elif query_type == QueryType.EQUIVALENCE:
            hypothesis = query.data[1]
            print(hypothesis.tab)
            print(hypothesis.acc)
            counter_exple = automata.find_word(
                automata.Difference(auto_neg, automata.Negation(hypothesis))
            )
            if counter_exple is None:
                counter_exple = automata.find_word(
                    automata.Difference(auto_pos, hypothesis)
                )
            if counter_exple is None:
                print("*** Automaton found!")
                break
            counter_exple = "".join(counter_exple)
            query.answer(counter_exple)


def test_mod_5_inductive(verbose):
    """Learning a DFA in the class of languages such that:
    |w|a mod 5 = 1 -> False
                 2    True
                 X    ?
    """
    print("*** Learning test #3.")
    auto_pos = lstarthreaded.DFAFromTab(
        ["a", "b"],
        {
            "zero": {"a": "one", "b": "zero"},
            "one": {"a": "two", "b": "one"},
            "two": {"a": "three", "b": "two"},
            "three": {"a": "four", "b": "three"},
            "four": {"a": "zero", "b": "four"},
        },
        "zero",
        ["two"],
    )
    auto_neg = lstarthreaded.DFAFromTab(
        ["a", "b"],
        {
            "zero": {"a": "one", "b": "zero"},
            "one": {"a": "two", "b": "one"},
            "two": {"a": "three", "b": "two"},
            "three": {"a": "four", "b": "three"},
            "four": {"a": "zero", "b": "four"},
        },
        "zero",
        ["one"],
    )
    learner = CachedLICE(auto_pos.alphabet, True, True, verbose)
    while True:
        query = learner.get_query()
        query_type = query.data[0]
        if query_type == QueryType.MEMBERSHIP:
            word = query.data[1]
            inductive_tuple = query.data[2]
            if word.count("a") % 5 == 1:
                query.answer((False, None, None))
            elif word.count("a") % 5 == 2:
                query.answer((True, None, None))
            else:
                induction_found = False
                for other_word in inductive_tuple:
                    if word.count("a") % 5 == other_word.count("a") % 5:
                        induction_found = True
                        query.answer((None, other_word, True))
                        break
                if not induction_found:
                    query.answer((None, None, None))
        elif query_type == QueryType.EQUIVALENCE:
            hypothesis = query.data[1]
            print(hypothesis.tab)
            print(hypothesis.acc)
            counter_exple = automata.find_word(
                automata.Difference(auto_neg, automata.Negation(hypothesis))
            )
            # Is rejected but not be.
            if counter_exple is not None:
                # Should be False -> False, instead is True -> False.
                counter_exple = "".join(counter_exple)
                # 'bbab' is a random word that should be refused.
                query.answer((counter_exple, "bbab"))
            else:
                counter_exple = automata.find_word(
                    automata.Difference(auto_pos, hypothesis)
                )
                # Is accepted but should not be.
                if counter_exple is not None:
                    counter_exple = "".join(counter_exple)
                    query.answer((counter_exple, None))
                else:
                    print("*** Automaton found!")
                    break


if __name__ == "__main__":
    test_a_even_b_odd(3)
    test_mod_3(3)
    test_mod_5_inductive(3)
