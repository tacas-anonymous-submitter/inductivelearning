#!/bin/env python3
"""Class dedicated to the SAT encoding of the learning algorithm, using a
PySAT backend."""

import automata
import enum
import itertools
import lstarthreaded
from pysat.solvers import Cadical195
import typing


Word = str | tuple


class UnsureEncoding:
    def __init__(
        self,
        eps: Word,
        alphabet: set[str],
        use_min: bool = False,
        verbose: int = 0,
    ):
        self._eps = eps
        self._alphabet: set[str] = alphabet
        # Flag for minimizing the hypothesis.
        self._use_min = use_min
        # Verbosity level (0 being minimal, 3 being maximal).
        self._verbose: int = verbose
        # Prefixes.
        self._prefixes: list[Word] = []
        # Suffixes.
        self._suffixes: list[Word] = [eps]
        # Word variables.
        self._x: dict[str, int] = {}
        # Base variables.
        self._b: dict[str, int] = {}
        # Equivalence (between rows) variables.
        self._e: dict[tuple[str, str, str], int] = {}
        # Assumption variables (to find compl clauses in the UNSAT core).
        self._n: dict[tuple[str, str], int] = {}
        # Variable counter.
        self._var_counter: int = 0
        # A cache of membership constraints already enforced.
        self._membership_cache: set[Word] = set()
        # A cache of inductive membership constraints already enforced.
        self._inductive_cache: set[tuple[Word, Word]] = set()
        # Stores clauses that are kept whenever the solver is rebooted.
        self._stable_clauses: list[list[int]] = []
        self._stable_display: list[str] = []
        # Stores clauses that are dropped whenever the solver is UNSAT.
        self._volatile_clauses: list[list[int]] = []
        self._volatile_display: list[str] = []
        # The SAT solver we use.
        self._solver: Cadical195 = Cadical195()
        # Stores the basis cells of the model, that is, the words whose
        # membership is effectively constrained by the hypothesis inferred from
        # the current model.
        self.basis_cells: set[Word] = set()

    def concatenate_letter(self, p: Word, a: str) -> Word:
        """Concatenates letter 'a' to word 'p'."""
        if self._eps == ():
            pa = p + (a,)
        else:
            pa = p + a
        return pa

    def format_var_name(self, word: Word) -> str:
        """Formats the input depending on whether it is a tuple or a string."""
        if self._eps == ():
            return "-".join(word)
        else:
            return str(word)

    def var_word(self, w: Word) -> int:
        """Returns the index of a variable representing membership of word
        'w'."""
        key = self.format_var_name(w)
        var_index = self._x.get(key, 0)
        if var_index > 0:
            return var_index
        # The variable doesn't exist yet, return a fresh one.
        else:
            self._var_counter += 1
            self._x[key] = self._var_counter
            return self._var_counter

    def var_base(self, p: Word) -> int:
        """Returns the index of a variable determining whether word 'p' is in
        the base."""
        key = self.format_var_name(p)
        var_index = self._b.get(key, 0)
        if var_index > 0:
            return var_index
        # The variable doesn't exist yet, return a fresh one.
        else:
            self._var_counter += 1
            self._b[key] = self._var_counter
            return self._var_counter

    def var_eq(self, p: Word, a: str, q: Word) -> int:
        """Returns the index of a variable determining whether word 'q' is the
        successor of word 'p' by letter 'a' based on row equivalence."""
        key = (self.format_var_name(p), a, self.format_var_name(q))
        var_index = self._e.get(key, 0)
        if var_index > 0:
            return var_index
        # The variable doesn't exist yet, return a fresh one.
        else:
            self._var_counter += 1
            self._e[key] = self._var_counter
            return self._var_counter

    def var_needed(self, p: Word, a: str) -> int:
        """Returns the index of an assumption variable tracking a compl clause
        in the UNSAT core."""
        key = (self.format_var_name(p), a)
        var_index = self._n.get(key, 0)
        if var_index > 0:
            return var_index
        # The variable doesn't exist yet, return a fresh one.
        else:
            self._var_counter += 1
            self._n[key] = self._var_counter
            return self._var_counter

    def _clause_basis_eps(self) -> None:
        """Builds clause (basis_epsilon): b_epsilon.

        It means word epsilon belongs to the base.
        """
        clause = [self.var_base(self._eps)]
        self._stable_clauses.append(clause)
        if self._verbose > 2:
            self._stable_display.append(f"(basis_epsilon) {clause}")

    def _clause_basis(self, p: Word, a: str) -> None:
        """Builds clause (basis_p.a): b_pa -> b_p.

        It means that the base is prefix-closed.
        """
        b_pa = self.var_base(self.concatenate_letter(p, a))
        b_p = self.var_base(p)
        clause = [-b_pa, b_p]
        # The clause is preserved when the solver is reset.
        self._stable_clauses.append([-self.var_base(b_pa), b_p])
        if self._verbose > 2:
            self._stable_display.append(
                f"(basis_{self.format_var_name(p)}.{a}) {clause}"
            )

    def _clause_reach(self, p: Word, a: str) -> None:
        """Builds clause (reach_p.a): b_pa -> e_p,a,pa.

        It means that the base is reachable.
        """
        pa = self.concatenate_letter(p, a)
        b_pa = self.var_base(pa)
        e_p_a_pa = self.var_eq(p, a, pa)
        clause = [-b_pa, e_p_a_pa]
        # The clause is preserved when the solver is reset.
        self._stable_clauses.append(clause)
        if self._verbose > 2:
            self._stable_display.append(
                f"(reach_{self.format_var_name(p)}.{a}) {clause}"
            )

    def _clause_congr(
        self, p: Word, a: str, q: Word, s: Word
    ) -> tuple[list[int], list[int]] | None:
        """Builds clause (congr_p,a,q,s): e_p,a,q -> (x_pas <-> xqs).

        It means that p.a.s and q.s must be equivalent if q is p's successor by
        letter a.
        Creates and returns two clauses in order to update the solver
        immediately, being triggered by suffixes updates.
        """
        pa = self.concatenate_letter(p, a)
        if pa == q:
            return None
        e_p_a_q = self.var_eq(p, a, q)
        x_pas, x_qs = self.var_word(pa + s), self.var_word(q + s)
        clause_1 = [-e_p_a_q, -x_pas, x_qs]
        clause_2 = [-e_p_a_q, x_pas, -x_qs]
        # The clauses do not depend on the set of prefixes.
        self._stable_clauses.append(clause_1)
        self._stable_clauses.append(clause_2)
        if self._verbose > 2:
            self._stable_display.append(
                f"(congr_{self.format_var_name(p)},{a},{self.format_var_name(q)},{self.format_var_name(s)}) {clause_1} {clause_2}"
            )
        return (clause_1, clause_2)

    def _clause_det(self, p: Word, a: str, q1: Word, q2: Word) -> None:
        """Builds clause (det_p,a,q1,q2): e_p,a,q1 -> !e_p,a,q2.

        It means a base state can't have two successors.
        """
        q1_name = self.format_var_name(q1)
        q2_name = self.format_var_name(q2)
        if q1_name >= q2_name:
            return None
        e_p_a_q1 = self.var_eq(p, a, q1)
        e_p_a_q2 = self.var_eq(p, a, q2)
        clause = [-e_p_a_q1, -e_p_a_q2]
        # The clause is preserved when the solver is reset.
        self._stable_clauses.append(clause)
        if self._verbose > 2:
            self._stable_display.append(
                f"(det_{self.format_var_name(p)},{a},{q1_name},{q2_name}) {clause}"
            )

    def _clause_compl(self, p: Word, a: str) -> None:
        """Builds clause (compl_p,a): n_p,a -> b_p -> (OR_q e_p,a,q).

        It means that the base is closed: any successor of a base word should be
        base too.
        This clause is tracked by assumption variable n_p,a.
        """
        n_p_a = self.var_needed(p, a)
        b_p = self.var_base(p)
        clause = [-n_p_a, -b_p] + [self.var_eq(p, a, q) for q in self._prefixes]
        # The clause does depend on the set of prefixes, and must therefore be
        # updated whenever a new prefix is added to the table.
        self._volatile_clauses.append(clause)
        if self._verbose > 2:
            self._volatile_display.append(
                f"(compl_{self.format_var_name(p)},{a}) {clause}"
            )

    def _clause_clos(self, p: Word, a: str, q: Word) -> None:
        """Builds clause (clos_p,a,q): e_p,a,q -> b_q.

        It means any state pointed by an edge should be in the base.
        """
        e_p_a_q = self.var_eq(p, a, q)
        b_q = self.var_base(q)
        clause = [-e_p_a_q, b_q]
        # The clause is preserved when the solver is reset.
        self._stable_clauses.append(clause)
        if self._verbose > 2:
            self._stable_display.append(
                f"(clos_{self.format_var_name(p)},{a},{self.format_var_name(q)}) {clause}"
            )

    def _clause_min(self, p1: Word, p2: Word) -> None:
        """Builds clause (min_p1,p2): b_p1h.p1t && b_p2 -> !e_p1h,p1t,p2.

        It means that states in the basis should be separated by the suffixes.
        """
        p1_name = self.format_var_name(p1)
        p2_name = self.format_var_name(p2)
        if (len(p1) == 0) or (p2_name >= p1_name):
            return None
        e_p1h_p1t_p2 = self.var_eq(p1[:-1], p1[-1], p2)
        b_p1 = self.var_base(p1)
        b_p2 = self.var_base(p2)
        clause = [-b_p1, -b_p2, -e_p1h_p1t_p2]
        # The clause is preserved when the solver is reset.
        self._stable_clauses.append(clause)
        if self._verbose > 2:
            self._stable_display.append(f"(min_{p1_name},{p2_name}) {clause}")

    def enforce_membership(self, w: Word, is_member: bool) -> None:
        """Enforces membership or non-membership of word 'w' in the target
        language.

        A cache is used to avoid redundant clauses.
        """
        if w in self._membership_cache:
            return
        self._membership_cache.add(w)
        x_w = self.var_word(w)
        clause = [x_w] if is_member else [-x_w]
        self._stable_clauses.append(clause)
        # The solver has to be updated immediately too!
        self._solver.add_clause(clause)
        if self._verbose > 2:
            self._stable_display.append(
                f"(MEM_{self.format_var_name(w)}) {clause}"
            )

    def enforce_inductive(self, implies: Word, implied: Word) -> None:
        """Enforces inductive membership relation 'implies' -> 'implied' in the
        target language.

        A cache is used to avoid redundant clauses.
        """
        if (implies == implied) or (
            (implies, implied) in self._inductive_cache
        ):
            return
        self._inductive_cache.add((implies, implied))
        x_implies = self.var_word(implies)
        x_implied = self.var_word(implied)
        clause = [-x_implies, x_implied]
        self._stable_clauses.append(clause)
        # The solver has to be updated immediately too!
        self._solver.add_clause(clause)
        if self._verbose > 2:
            self._stable_display.append(
                f"(MEMX_{self.format_var_name(implies)}_{self.format_var_name(implied)}) {clause}"
            )

    def update_suffixes(self, possible_suffixes: list[Word]) -> None:
        """Adds new suffixes to the discriminating set, updating the clauses and
        the solver accordingly."""
        # Prevents duplicates from being added to the suffixes.
        new_suffixes = [s for s in possible_suffixes if s not in self._suffixes]
        # New clauses congr are needed.
        for p, a, q, s in itertools.product(
            self._prefixes, self._alphabet, self._prefixes, new_suffixes
        ):
            clauses = self._clause_congr(p, a, q, s)
            # The solver has to be updated too!
            if clauses is not None:
                self._solver.add_clause(clauses[0])
                self._solver.add_clause(clauses[1])
        self._suffixes += new_suffixes

    def update_prefixes(self, possible_prefixes: list[Word]) -> None:
        """Adds new prefixes to the discriminating set, updating the clauses
        accordingly and resetting the solver."""
        self._volatile_clauses.clear()
        self._volatile_display.clear()
        # Prevents duplicates from being added to the prefixes.
        new_prefixes = [p for p in possible_prefixes if p not in self._prefixes]

        # We list and build all clauses involving the new prefixes, starting
        # with the stable clauses.
        for new_prefix in new_prefixes:
            if new_prefix == self._eps:
                self._clause_basis_eps()
            else:
                # Decomposing new_prefix = head_word.tail_letter.
                head_word = new_prefix[:-1]
                tail_letter = new_prefix[-1][0]
                self._clause_basis(head_word, tail_letter)
                self._clause_reach(head_word, tail_letter)
                # Updating clause min, knowing than new_prefix is not epsilon.
                for prefix in self._prefixes:
                    if self.format_var_name(prefix) < self.format_var_name(
                        new_prefix
                    ):
                        self._clause_min(new_prefix, prefix)
                    else:
                        self._clause_min(prefix, new_prefix)

            # We need to consider all possible combinations of congr's input.
            for letter, suffix in itertools.product(
                self._alphabet, self._suffixes
            ):
                self._clause_congr(new_prefix, letter, new_prefix, suffix)
                for prefix in self._prefixes:
                    self._clause_congr(new_prefix, letter, prefix, suffix)
                    self._clause_congr(prefix, letter, new_prefix, suffix)
            # We list all tuples that satisfy clause det's definition to avoid
            # duplicating clauses.
            det_tuples = [
                (p, a, q1, q2)
                for p, a, q1, q2 in itertools.product(
                    self._prefixes + [new_prefix],
                    self._alphabet,
                    self._prefixes + [new_prefix],
                    self._prefixes + [new_prefix],
                )
                if (self.format_var_name(q1) < self.format_var_name(q2))
                and (
                    (p == new_prefix)
                    or (q1 == new_prefix)
                    or (q2 == new_prefix)
                )
            ]
            for p, a, q1, q2 in det_tuples:
                self._clause_det(p, a, q1, q2)
            # We also need to consider all possible combinations of clos's
            # input.
            for letter in self._alphabet:
                self._clause_clos(new_prefix, letter, new_prefix)
                for prefix in self._prefixes:
                    self._clause_clos(new_prefix, letter, prefix)
                    self._clause_clos(prefix, letter, new_prefix)
            # We update the set of prefixes at last.
            self._prefixes.append(new_prefix)

        # Finally, we can build the volatile clauses compl with the updated set
        # of prefixes.
        for p, a in itertools.product(self._prefixes, self._alphabet):
            self._clause_compl(p, a)
        # The solver has to be reset and reloaded with all clauses!
        self._solver.delete()
        self._solver = Cadical195()
        for clause in self._stable_clauses + self._volatile_clauses:
            self._solver.add_clause(clause)
        if self._verbose > 1:
            print(
                f"* Solver reset with {len(self._stable_clauses)} stable and "
                f"{len(self._volatile_clauses)} volatile clauses."
            )

    def core_analysis(self) -> list[Word]:
        """Infers from the UNSAT core a list of new prefixes to be added the
        table."""
        core = self._solver.get_core()
        new_prefixes = []
        if self._verbose > 2:
            print(f"* Handling core: {core}")
        for p, a in itertools.product(self._prefixes, self._alphabet):
            # Frontier elements in the UNSAT core are added to the set of
            # prefixes.
            if self.var_needed(p, a) in core:
                pa = self.concatenate_letter(p, a)
                if pa in self._prefixes:
                    continue
                new_prefixes.append(pa)
        return new_prefixes

    def update_basis(self, model: list[bool]) -> None:
        """Computes the table's basis (that is, the part of the observation table
        that is relevant to the learning process)."""
        self.basis_cells.clear()
        for p in self._prefixes:
            if model[self.var_base(p)]:
                for s in self._suffixes:
                    self.basis_cells.add(p + s)
                    for a in self._alphabet:
                        self.basis_cells.add(self.concatenate_letter(p, a) + s)

    def solve(self) -> list[bool] | None:
        """Attempts to solve the current SAT problem.

        Returns a model if satisfiable, None otherwise."""
        if self._verbose > 2:
            self.display_clauses()
        is_sat = self._solver.solve(list(self._n.values()))
        if is_sat:
            raw_model = self._solver.get_model()
            # Translates the model to a vector that can be queried.
            # Remember that variable 0 does not exist!
            model = [False] + [(val > 0) for val in raw_model]
            self.update_basis(model)
            return model
        else:
            if self._verbose > 2:
                print("* UNSAT instance reached.")
            return None

    def query_model(self, model: list[bool], w: Word) -> bool | None:
        """Checks if a model can provide an answer to a membership query, and
        returns said answer if it does."""
        # The word is not covered by the model in a relevant fashion (i.e. in
        # the subtable induced by the basis).
        if w not in self.basis_cells:
            return None
        # Answers the query based on the model.
        # Membership constraints guarantee compatibility with the teacher.
        return model[self.var_word(w)]

    def build_hyp(self, model: list[bool]) -> automata.NFA:
        """Builds a hypothesis from a SAT model."""
        table = {}
        accepting_states = []
        for source in self._prefixes:
            # Filters out the prefixes that have not been chosen.
            if not model[self.var_base(source)]:
                continue
            table[source] = {}
            # Handling accepting states.
            if (self.var_word(source) > 0) and model[self.var_word(source)]:
                accepting_states.append(source)
            # Building transitions.
            for a, dest in itertools.product(self._alphabet, self._prefixes):
                if model[self.var_eq(source, a, dest)]:
                    table[source][a] = dest
        return lstarthreaded.DFAFromTab(
            self._alphabet, table, self._eps, accepting_states
        )

    def display_clauses(self) -> None:
        """Displays all clauses currently in the solver."""
        self._stable_display.sort()
        self._volatile_display.sort()
        for clause in self._stable_display + self._volatile_display:
            print(clause)

    def display_model(self, model: list[bool]) -> None:
        """Displays the valuation of all variables in the model."""
        for key_b in list(sorted(self._b.keys())):
            print(f"b_{key_b} ({self._b[key_b]}) = {model[self._b[key_b]]}")
        for key_x in list(sorted(self._x.keys())):
            print(f"x_{key_x} ({self._x[key_x]}) = {model[self._x[key_x]]}")
        for key_e in list(sorted(self._e.keys())):
            print(f"e_{key_e} ({self._e[key_e]}) = {model[self._e[key_e]]}")
        for key_n in list(sorted(self._n.keys())):
            print(f"n_{key_n} ({self._n[key_n]}) = {model[self._n[key_n]]}")
