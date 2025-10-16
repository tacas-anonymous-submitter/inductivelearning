#!/bin/env python3
"""Implementation of the L^ICE algorithm with a PySAT backend."""

import lstarthreaded
import automata
import enum
import itertools
from pysat.solvers import Cadical195
from lice_encoding import UnsureEncoding


Word = str | tuple


class QueryType(enum.Enum):
    MEMBERSHIP = 1
    EQUIVALENCE = 2
    ERROR = 0


class UnsureLStar(lstarthreaded.LStar):
    """This adaptation of Angluin's L* algorithm does not feature inductive
    queries but still relies on the same SAT encoding as L^ICE."""

    def __init__(
        self,
        alphabet: set[str],
        use_min: bool = False,
        use_rs: bool = True,
        shorter_suffixes: bool = True,
        verbose: int = 0,
    ):
        super().__init__(alphabet)
        # Flag for minimizing the hypothesis.
        self._use_min = use_min
        # Flag for the optimized counterexample handling.
        self._use_rs = use_rs
        # Should RS favour less suffixes or shorter suffixes?
        self._shorter_suffixes = shorter_suffixes
        # Verbosity level (0 being minimal, 3 being maximal).
        self._verbose = verbose
        # The SAT encoding of the problem.
        self._encoding = UnsureEncoding(self._eps, self.alphabet, verbose)

        if self._verbose > 1:
            print(f"* Minimizing the hypothesis: {self._use_min}")
            print(f"* Using unsure Rivest-Schapire: {self._use_rs}")
            print(f"* Looking for shorter suffixes: {self._shorter_suffixes}")

    def membership_query(self, word: Word) -> bool | None:
        """Returns True, False or None."""
        return self.query((QueryType.MEMBERSHIP, word, tuple()))

    def equivalence_query(self, hypothesis: automata.NFA) -> Word:
        """Returns a counterexample to NFA 'hypothesis'. If no such
        counterexample exists, the algorithm should be stopped by the teacher
        thread."""
        return self.query((QueryType.EQUIVALENCE, hypothesis))

    def error_query(self, message: str) -> None:
        """Passes an error message to the teacher thread."""
        return self.query((QueryType.ERROR, message))

    def _fill_cell(self, word: Word) -> None:
        """Constrains variable x_word based on membership query MEM('word')."""
        answer = self.membership_query(word)
        if self._verbose > 2:
            print(f"* Querying {word} : {answer}")
        if answer in {True, False}:
            self._encoding.enforce_membership(word, answer)

    def _update_suffixes(self, possible_suffixes: list[Word]) -> None:
        """Adds new suffixes and columns to the observation table, updating
        clauses accordingly."""
        if self._verbose > 1:
            print(f"* Prospective new suffixes: {possible_suffixes}")
        new_suffixes = [s for s in possible_suffixes if s not in self._suffixes]
        if self._verbose > 0:
            print(f"* Actually adding suffixes: {new_suffixes}")
        self._suffixes += new_suffixes
        self._encoding.update_suffixes(new_suffixes)
        # Updates the table by filling the new columns accordingly.
        for p, s in itertools.product(self._prefixes, new_suffixes):
            self._fill_cell(p + s)
            for a in self.alphabet:
                pa = self._encoding.concatenate_letter(p, a)
                # A successor of a prefix might be a prefix too, and we want to
                # avoid redundant queries.
                if pa not in self._prefixes:
                    self._fill_cell(pa + s)

    def _update_prefixes(self, possible_prefixes: list[Word]) -> list[Word]:
        """Adds new prefixes to the observation table, updating clauses
        accordingly.

        Returns the list of prefixes actually added to the table.
        """
        if self._verbose > 1:
            print(f"* Prospective new prefixes: {possible_prefixes}")
        new_prefixes = [p for p in possible_prefixes if p not in self._prefixes]
        if self._verbose > 0:
            print(f"* Actually adding prefixes: {new_prefixes}")
        # Should not be called with a redundant list.
        assert "Failed to add new prefixes." and new_prefixes
        self._prefixes += new_prefixes
        self._encoding.update_prefixes(new_prefixes)
        # Updates the table by filling the new lines accordingly.
        for p, s in itertools.product(new_prefixes, self._suffixes):
            # The lines of the new prefixes have already been filled, being
            # part of the frontier by design.
            # Their successors may have not been, though.
            for a in self.alphabet:
                self._fill_cell(self._encoding.concatenate_letter(p, a) + s)
        return new_prefixes

    def _update_prefixes_from_core(self) -> list[Word]:
        """Adds new prefixes to the observation table based on the UNSAT core.

        Returns the list of prefixes actually added to the table.
        """
        new_prefixes = self._encoding.core_analysis()
        if not new_prefixes:
            print("! Warning: can't infer new prefixes from the UNSAT core.")
            # Sends an error query to warn the teacher thread.
            self.error_query("Useless UNSAT core.")
            return []
        else:
            return self._update_prefixes(new_prefixes)

    def _find_cex_suffixes(self, counter_expl: Word) -> list[Word]:
        """Returns all the suffixes of a counterexample. The original raw L*
        refinement."""
        return [counter_expl[i:] for i in range(len(counter_expl))]

    def get_partial_comps(
        self, word: Word, hypothesis: automata.NFA
    ) -> list[Word]:
        """Returns all the partial computations of a word w.r.t. the current
        hypothesis."""
        repr = self._eps
        partial_comps = [word]
        for i in range(0, len(word)):
            # Computes a representative of word[O:i] by iterating upon the
            # previous representative.
            repr = hypothesis.tab[repr][word[i]]
            # Concatenates the representative with the remaining suffix.
            partial_comps.append(repr + word[i + 1:])
        return partial_comps

    def _agreement(
        self, partial_comp: Word, model: list[bool], hyp_answer: bool
    ) -> bool | None:
        """Computes the agreement predicate for a partial computation."""
        model_query = self._encoding.query_model(model, partial_comp)
        if model_query is not None:
            return model_query == hyp_answer
        return self.membership_query(partial_comp) == hyp_answer

    def _find_cex_suffixes_rs(
        self, counter_expl: Word, model: list[bool], hypothesis: automata.NFA
    ) -> list[Word]:
        """Returns a refining list of suffixes inferred from a minimal breaking
        interval computed by the Rivest-Schapire algorithm."""
        # Is the input actually a counterexample?
        assert "False counterexample." and (
            hypothesis.membership(counter_expl)
            != self.membership_query(counter_expl)
        )

        # First, lists all the partial computations of the counterexample.
        partial_comps = self.get_partial_comps(counter_expl, hypothesis)
        # Regardless of the partial computation used, the hypothesis acceptance
        # of said computation should not change.
        # Thus, we only need to compute it once.
        hyp_answer = hypothesis.membership(counter_expl)
        n = len(counter_expl)
        assert partial_comps[n] in self._prefixes
        assert not self._agreement(partial_comps[0], model, hyp_answer)
        assert self._agreement(partial_comps[n], model, hyp_answer)

        best_start = 0
        best_end = n
        # Seeks a breaking interval that minimizes:
        # 1) the length of the greatest suffix in the interval;
        # 2) the number of suffixes in the interval.
        if self._shorter_suffixes:
            # This is done by parsing the partial computations from right to left.
            for i, partial_comp in reversed(list(enumerate(partial_comps))):
                agree = self._agreement(partial_comp, model, hyp_answer)
                if agree is True:
                    best_end = i
                elif agree is False:
                    best_start = i
                    break
        # Or merely seeks to minimize 2).
        else:
            start = 0
            # Determines whether the current interval is of the form 0-1 or 1-0.
            # Initially, the leftmost cell being 0, we're looking for a 1.
            look_for_0_or_1 = True
            # Explores the whole table left to right.

            for i in range(1, n + 1):
                agree = self._agreement(partial_comps[i], model, hyp_answer)
                if agree is not None:
                    # If a change in the agreement has been spotted...
                    if agree == look_for_0_or_1:
                        # Checks if the current 0-1 or 1-0 interval is shorter
                        # than the best one found so far.
                        if (i - start) < (best_end - best_start):
                            # Updates the best interval known.
                            best_start, best_end, start = start, i, i
                            # An interval of length 1 is minimal, we stop right
                            # here.
                            if best_end - best_start == 1:
                                break
                        # Then switches the type of interval we're looking for:
                        # 0-1 becomes 1-0, and the other way round.
                        look_for_0_or_1 = not look_for_0_or_1
                    else:
                        # Tightens the left bound of the current interval.
                        start = i

        assert self._agreement(
            partial_comps[best_start], model, hyp_answer
        ) != self._agreement(partial_comps[best_end], model, hyp_answer)
        if self._verbose > 0:
            print(f"* Breaking interval found: {best_start} - {best_end}")
        # Returns the list of suffixes belonging to the interval.
        return [counter_expl[j:] for j in range(best_start + 1, best_end + 1)]

    def learning_loop(self):
        """Main loop of the learning algorithm."""
        # Don't forget to reset the encoding.
        self._encoding = UnsureEncoding(
            self._eps, self.alphabet, self._use_min, self._verbose)
        self._prefixes = []
        self._suffixes = []
        self._update_prefixes([self._eps])
        self._update_suffixes([self._eps])
        while True:
            model = self._encoding.solve()
            while model is not None:
                hypothesis = self._encoding.build_hyp(model)
                if self._verbose > 2:
                    self._encoding.display_model(model)
                if self._verbose > 0:
                    self._print_current()
                counter_expl = self.equivalence_query(hypothesis)
                if self._verbose > 0:
                    print(f"* Counterexample found: {counter_expl}")
                new_suffixes = []
                if self._use_rs:
                    new_suffixes = self._find_cex_suffixes_rs(
                        counter_expl, model, hypothesis
                    )
                else:
                    new_suffixes = self._find_cex_suffixes(counter_expl)
                self._update_suffixes(new_suffixes)
                model = self._encoding.solve()
            self._update_prefixes_from_core()

    def _print_current(self) -> None:
        """Prints the current observation table."""
        pref_len = max(
            len(p + a) for p in self._prefixes for a in self.alphabet
        )
        print(f" {' ' * pref_len} ", end="")
        separator = "-" * (pref_len + 3)
        for s in self._suffixes:
            if s == self._eps:
                s = "ε"
            print(f"| {s} ", end="")
            separator += "-" * len(f"| {s} ")
        print("\n" + separator)

        def line(entry):
            print(f" {entry.ljust(pref_len)} |", end="")
            for s in self._suffixes:
                if s == self._eps:
                    s = "ε"
                query = self.membership_query(entry + s)
                if query in [True, False]:
                    cell_disp = int(query)
                else:
                    cell_disp = "□"
                print(f" {cell_disp}{' ' * (len(s))}|", end="")
            print("")

        for p in self._prefixes:
            line(p)
        print(separator)
        for p in self._prefixes:
            for a in self.alphabet:
                if p + a not in self._prefixes:
                    line(p + a)


class CachedUnsureLStar(UnsureLStar):
    """Adds a cache for membership queries and counterexamples to L*."""

    def __init__(
        self,
        alphabet: set[str],
        use_min: bool = False,
        use_rs: bool = True,
        shorter_suffixes: bool = True,
        verbose: int = 0,
    ):
        super().__init__(alphabet, use_min, use_rs, shorter_suffixes, verbose)
        # Stores previous membership queries.
        self._membership_cache = {}
        # Stores previous counterexamples and their correct acceptance.
        self._cex_cache: set[tuple[Word, bool]] = set()

    def query(
        self, data: tuple[QueryType, Word | automata.NFA]
    ) -> bool | None | Word:
        if data[0] == QueryType.MEMBERSHIP:
            word: Word = data[1]
            # Checks the cache for membership queries.
            if word in self._membership_cache:
                return self._membership_cache[word]
            # Otherwise, updates the cache.
            else:
                answer = super().query(data)
                self._membership_cache[word] = answer
                return answer
        elif data[0] == QueryType.EQUIVALENCE:
            hypothesis: automata.NFA = data[1]
            # Checks if previous counterexamples can be reused.
            for counter_expl, expectation in self._cex_cache:
                if hypothesis.membership(counter_expl) != expectation:
                    if self._verbose > 1:
                        print(f"* Reusing a previous counterexample.")
                    return counter_expl
            # Otherwise, updates the cache.
            answer = super().query(data)
            self._cex_cache.add((answer, not hypothesis.membership(answer)))
            return answer
        else:
            return super().query(data)


class LICE(UnsureLStar):
    def __init__(
        self,
        alphabet: set[str],
        use_min: bool = False,
        use_rs: bool = True,
        shorter_suffixes: bool = True,
        verbose: int = 0,
    ):
        super().__init__(alphabet, use_min, use_rs, shorter_suffixes, verbose)
        # Maintains a set of inductive candidates submitted to the teacher.
        self._inductive_set: set[Word] = set()

    def membership_query(self, word: Word) -> bool | None:
        """Performs a raw membership query.

        Answer is True, False, or None."""
        query = (QueryType.MEMBERSHIP, word, tuple())
        return self.query(query)[0]

    def inductive_membership_query(
        self, word: Word, inductive_tuple: tuple[Word, ...]
    ) -> tuple[bool | None, list[tuple[Word, Word]] | None]:
        """Performs an inductive membership query.

        Answer is (True, None)              if word in Target;
                  (False, None)             if word is not in Target;
                  (None, <inductive_pairs>) otherwise.
        """
        query = (QueryType.MEMBERSHIP, word, inductive_tuple)
        return self.query(query)

    def equivalence_query(
        self, hypothesis: automata.NFA
    ) -> tuple[Word, Word | None]:
        """Performs an equivalence query that can return an inductive
        counterexample.

        Answer is of the form (w_1, None) for simple counterexamples
                           or (w_1, w_2) for inductive pairs.
        """
        query = (QueryType.EQUIVALENCE, hypothesis)
        return self.query(query)

    def _fill_cell(self, word: Word) -> None:
        """Constrains variable x_word based on inductive membership query
        MEMX('word' , '_inductive_set')."""
        membership, inductive_pairs = self.inductive_membership_query(
            word, tuple(self._inductive_set)
        )
        if self._verbose > 2:
            print(
                f"* Querying {word}, {self._inductive_set} : {(membership, inductive_pairs)}"
            )
        # A direct answer results in a simple constraint.
        if membership is not None:
            self._encoding.enforce_membership(word, membership)
        else:
            # Adds "Don't know" words to the inductive set.
            self._inductive_set.add(word)
            # An inductive answer has been returned.
            for inductive_pair in inductive_pairs:
                self._encoding.enforce_inductive(
                    inductive_pair[0], inductive_pair[1]
                )

    def _agreement_2d(
        self, partial_comp_1: Word, partial_comp_2: Word, model: list[bool]
    ) -> bool | None:
        """Determines whether constraint 'partial_comp_1' -> 'partial_comp_2'
        is verified by both the hypothesis and the teacher under model 'model'.

        In the context of inductive counterexample analysis, the behaviour of
        the hypothesis needs not being an input, as it is known not to verify
        the inductive clause.
        We therefore merely computes the clause under the teacher enriched with
        the model, then return its negation.
        We could avoid negating said clause, but we favour consistency with the
        1D case: (0, 0) should return False, and (n_1, n_2), True.
        """
        # First queries the teacher.
        membership_1, inductive_pairs = self.inductive_membership_query(
            partial_comp_1, (partial_comp_2,)
        )
        if self._verbose > 2:
            print(
                f"* Querying {partial_comp_1}, {(partial_comp_2,)} : {(membership_1, inductive_pairs)}"
            )
        # 'partial_comp_1' -> 'partial_comp_2' immediately holds.
        if (
            inductive_pairs is not None
            and ((partial_comp_1, partial_comp_2)) in inductive_pairs
        ):
            # not True
            return False
        membership_2 = self.membership_query(partial_comp_2)
        # Checks if the model can answer some queries.
        if membership_1 is None:
            membership_1 = self._encoding.query_model(model, partial_comp_1)
        if membership_2 is None:
            membership_2 = self._encoding.query_model(model, partial_comp_2)
        # Computes 'partial_comp_1' -> 'partial_comp_2' directly.
        if membership_1 is False:
            # not True
            return False
        if (membership_1 is not None) and (membership_2 is not None):
            # not (membership_1 -> membership_2)
            return membership_1 and (not membership_2)
        return None

    def _find_inductive_cex_suffixes_bp(
        self,
        counter_expl_1: Word,
        counter_expl_2: Word,
        model: list[bool],
        hypothesis: automata.NFA,
    ) -> list[Word]:
        """Returns a refining list of suffixes inferred from a minimal breaking
        rectangle computed by the 2D Rivest-Schapire algorithm."""
        # Is 'counter_expl_1' -> 'counter_expl_2' actually a counterexample?
        assert hypothesis.membership(counter_expl_1) and (
            not hypothesis.membership(counter_expl_2)
        )

        n_1, n_2 = len(counter_expl_1), len(counter_expl_2)
        # Computes all the partial computations.
        partial_comps_1 = self.get_partial_comps(counter_expl_1, hypothesis)
        partial_comps_2 = self.get_partial_comps(counter_expl_2, hypothesis)
        # Are the partial computations at the bounds correct w.r.t. the
        # hypothesis?
        assert partial_comps_1[n_1] in self._prefixes
        assert partial_comps_2[n_2] in self._prefixes
        # The lower left corner is 0.
        assert (
            self._agreement_2d(partial_comps_1[0], partial_comps_2[0], model)
            is False
        )
        # The upper right corner is 1.
        assert (
            self._agreement_2d(
                partial_comps_1[n_1], partial_comps_2[n_2], model
            )
            is True
        )

        # Records the bounds of the breaking rectangle.
        bottom_left = None
        top_right = None
        # Determines whether the breaking rectangle is of the form 0-1 or 1-0.
        is_bottom_0 = True
        # We want to find a breaking rectangle minimizing:
        # 1) the length of the greatest suffix in the rectangle;
        # 2) the number of suffixes in the rectangle.
        # By design, it will be a 0-1 rectangle.
        if self._shorter_suffixes:
            # We first sort the various cells of the matrix in a table based on
            # their distance to the top right corner.
            agreement_cells = [list() for _ in range(0, max(n_1 + 1, n_2 + 1))]
            for i, j in itertools.product(range(0, n_1 + 1), range(0, n_2 + 1)):
                agreement_cells[max(n_1 - i, n_2 - j)].append((i, j))
            # We then explore the agreement matrix, starting from the top right
            # corner, as it features the shortest suffixes.
            # We look for a 0 and record the 1s encountered.
            one_pairs = []
            for dist_to_corner in range(0, len(agreement_cells)):
                for pair in agreement_cells[dist_to_corner]:
                    i, j = pair[0], pair[1]
                    local_agree = self._agreement_2d(
                        partial_comps_1[i], partial_comps_2[j], model
                    )
                    if self._verbose > 2:
                        print(
                            f"* A({i},{j}): {partial_comps_1[i]} -> {partial_comps_2[j]} = {local_agree}"
                        )
                    if local_agree is False:
                        # Note that the bottom left corner is always a 0.
                        bottom_left = (i, j)
                        break
                    elif local_agree is True:
                        one_pairs.append((i, j))
                # We exit both for loops once a 0 has been found.
                if bottom_left is not None:
                    break
            # A 0 has been found.
            assert bottom_left is not None
            # The top right corner is a 1.
            assert (n_1, n_2) in one_pairs
            # We search among all the 1s we explored for the closest 1 to the 0.
            top_right = sorted(
                one_pairs,
                key=lambda x: abs(x[0] - bottom_left[0])
                + abs(x[1] - bottom_left[1]),
            )[0]
        # Or we merely seek to minimize 2).
        else:
            # First, we must compute the full agreement matrix.
            # We sort the 0 cells and the 1 cells.
            zero_pairs = set()
            one_pairs = set()
            for i, j in itertools.product(range(0, n_1 + 1), range(0, n_2 + 1)):
                local_agree = self._agreement_2d(
                    partial_comps_1[i], partial_comps_2[j], model
                )
                if local_agree is True:
                    one_pairs.add((i, j))
                elif local_agree is False:
                    zero_pairs.add((i, j))
            # Are the agreement bounds correct?
            assert (n_1, n_2) in one_pairs
            assert (0, 0) in zero_pairs

            # Once the 0 and 1 cells have been computed, we must find the
            # minimal distance between two such cells.
            # The Manhattan distance between two corners is necessarily
            # bounded.
            best_dist = n_1 + n_2
            for (x_0, y_0), (x_1, y_1) in itertools.product(
                zero_pairs, one_pairs
            ):
                dist = abs(x_1 - x_0) + abs(y_1 - y_0)
                # If it is indeed a legal path, of the 0-1 or 1-0 variety.
                if (x_0 <= x_1) and (y_0 <= y_1) and dist < best_dist:
                    bottom_left, top_right, best_dist, is_bottom_0 = (
                        (x_0, y_0),
                        (x_1, y_1),
                        dist,
                        True,
                    )
                elif (x_1 <= x_0) and (y_1 <= y_0) and dist < best_dist:
                    bottom_left, top_right, best_dist, is_bottom_0 = (
                        (x_1, y_1),
                        (x_0, y_0),
                        dist,
                        False,
                    )
                # The minimal distance can't be smaller than 1.
                if best_dist == 1:
                    break

        if self._verbose > 0:
            print(f"* Breaking rectangle found: {bottom_left} - {top_right}.")
        # We add a clause that constrains the 0 corner, so that the
        # current model will fail once the table is enriched with the new
        # suffixes.
        # The bottom left corner is 0.
        if is_bottom_0:
            self._encoding.enforce_inductive(
                partial_comps_1[bottom_left[0]], partial_comps_2[bottom_left[1]]
            )
        # The top right corner is 0.
        else:
            self._encoding.enforce_inductive(
                partial_comps_1[top_right[0]], partial_comps_2[top_right[1]]
            )
        # The set of new suffixes is then returned.
        suffixes_1 = [
            counter_expl_1[i:] for i in range(bottom_left[0], top_right[0] + 1)
        ]
        suffixes_2 = [
            counter_expl_2[j:] for j in range(bottom_left[1], top_right[1] + 1)
        ]
        return list(set(suffixes_1 + suffixes_2))

    def learning_loop(self):
        """The actual learning algorithm."""
        # Don't forget to reset the encoding.
        self._encoding = UnsureEncoding(
            self._eps, self.alphabet, self._use_min, self._verbose)
        self._prefixes = []
        self._suffixes = []
        self._update_prefixes([self._eps])
        self._update_suffixes([self._eps])
        while True:
            model = self._encoding.solve()
            while model is not None:
                hypothesis = self._encoding.build_hyp(model)
                if self._verbose > 2:
                    self._encoding.display_model(model)
                if self._verbose > 0:
                    self._print_current()
                counter_expl_1, counter_expl_2 = self.equivalence_query(
                    hypothesis
                )
                # Simple counterexample.
                if counter_expl_2 is None:
                    if self._verbose > 0:
                        print(f"* Counterexample: {counter_expl_1}")
                    if self._verbose > 2:
                        print(
                            f"* Expected result {self.membership_query(counter_expl_1)}, got {hypothesis.membership(counter_expl_1)}.")
                    if self._use_rs:
                        new_suffixes = self._find_cex_suffixes_rs(
                            counter_expl_1, model, hypothesis
                        )
                    else:
                        new_suffixes = self._find_cex_suffixes(counter_expl_1)
                # Inductive counterexample.
                else:
                    if self._verbose > 0:
                        print(
                            f"* Inductive counterexample: {counter_expl_1} -> {counter_expl_2}"
                        )
                    if self._use_rs:
                        new_suffixes = self._find_inductive_cex_suffixes_bp(
                            counter_expl_1, counter_expl_2, model, hypothesis
                        )
                    else:
                        new_suffixes = self._find_cex_suffixes(
                            counter_expl_1
                        ) + self._find_cex_suffixes(counter_expl_2)
                        self._encoding.enforce_inductive(
                            counter_expl_1, counter_expl_2
                        )
                self._update_suffixes(new_suffixes)
                model = self._encoding.solve()
            self._update_prefixes_from_core()


class CachedLICE(LICE):
    """Adds a cache for membership queries, counterexamples, and inductive
    counterexamples to L^ICE."""

    def __init__(
        self,
        alphabet: set[str],
        use_min: bool = False,
        use_rs: bool = True,
        shorter_suffixes: bool = True,
        verbose: int = 0,
    ):
        super().__init__(alphabet, use_min, use_rs, shorter_suffixes, verbose)
        # Stores previous membership queries.
        # Note that both a query and its answer are inductive.
        self._membership_cache: dict[
            tuple[Word, tuple[Word, ...]], tuple[Word, Word | None]
        ] = {}
        # Stores previous counterexamples and their correct acceptance.
        self._cex_cache: set[tuple[Word, bool]] = set()
        # Stores previous inductive counterexamples.
        self._inductive_cex_cache: set[tuple[Word, Word]] = set()

    def query(self, data: tuple) -> tuple:
        if data[0] == QueryType.MEMBERSHIP:
            pair: tuple[Word, tuple[Word, ...]] = (data[1], data[2])
            # Checks the cache for membership queries.
            if pair in self._membership_cache:
                return self._membership_cache[pair]
            # Otherwise, updates the cache.
            else:
                answer = super().query(data)
                self._membership_cache[pair] = answer
                return answer
        elif data[0] == QueryType.EQUIVALENCE:
            hypothesis: automata.NFA = data[1]
            # Checks if previous counterexamples can be reused.
            for counter_expl, expectation in self._cex_cache:
                if hypothesis.membership(counter_expl) != expectation:
                    if self._verbose > 1:
                        print(f"* Reusing a previous counterexample.")
                    return (counter_expl, None)
            # Checks if inductive counterexamples can be reused.
            for counter_expl_1, counter_expl_2 in self._inductive_cex_cache:
                if hypothesis.membership(
                    counter_expl_1
                ) and not hypothesis.membership(counter_expl_2):
                    if self._verbose > 1:
                        print(f"* Reusing a previous inductive counterexample.")
                    return (counter_expl_1, counter_expl_2)
            # Otherwise, updates the cache.
            answer_1, answer_2 = super().query(data)
            # The counterexample is simple.
            if answer_2 is None:
                self._cex_cache.add(
                    (answer_1, not hypothesis.membership(answer_1))
                )
            # The counterexample is inductive.
            else:
                self._inductive_cex_cache.add((answer_1, answer_2))
            return (answer_1, answer_2)
        else:
            return super().query(data)
