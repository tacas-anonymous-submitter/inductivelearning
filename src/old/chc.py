#!/bin/env python3

import sys
import argparse
import z3
import ismt
import regex
from enum import Enum
import lstar
import learner
import automata
from ice import ICELearner
from datetime import datetime


class HornClauseType(Enum):
    """
    Assuming φ is the uninterpreted predicate, we distinguish the following
    kind of horn clauses (all vars are universaly quantified):
    INIT if of the form P(x) => φ(x)
    INDUCTIVE if of the form φ(x) /\ P(x,x') => φ(x')
    BLOCK if of the form P(x)/\φ(x) => false
    """
    INIT = 1
    INDUCTIVE = 2
    BLOCK = 3

class CHCStrSolver(object):
    def __init__(self, fname=None,
            clauses=[],
            solver='ostrich',
            solver_mem='ostrich',
            group_oracles='no',
            debug=False):
        clauses = list(clauses)
        self.clauses = []
        self.solver = solver
        self.solver_mem = solver_mem
        self.debug = debug
        self.group_oracles = group_oracles
        alpha = set()
        if fname:
            clauses += z3.parse_smt2_file(fname)
        for c in clauses:
            hc = HornClause(c, self)
            alpha.update(hc.alpha)
            self.clauses.append(hc)
        

        self.alpha = list(alpha)
        self.universe = z3.Star(z3.Union(*list(z3.Re(c) for c in self.alpha)))
        self.uninterpreted = set()
        for c in self.clauses:
            for p in c.uninterpreted:
                self.uninterpreted.add(p)
        if len(self.uninterpreted) != 1:
            raise NotImplementedError(f"Unterpreted predicates: {self.uninterpreted}")

    def build_solver(self, mem=False):
        """Build a new SMT solver.
        If this will be used for membership queries (mem=True), another
        brand of solvers may be used.
        For example, z3 turns out to be faster at solving simple equations, but
        fails for larger one (appearing in an equivalence check).
        """
        s_name = self.solver_mem if mem else self.solver
        if s_name == 'z3':
            s = ismt.Z3(debug=self.debug)
        elif s_name == 'ostrich':
            s = ismt.Ostrich(debug=self.debug, native_auto=True)
        elif s_name == 'ostrich-regex':
            s = ismt.Ostrich(debug=self.debug, native_auto=False)
        else:
            raise NotImplementedError(f"Unknown solver {self.solver}")
        return s

    def build_equiv_oracle_list(self):
        if self.group_oracles == 'no':
            return [(f"clause n°{i}", self.build_equiv_check([c]))\
                     for (i,c) in enumerate(self.clauses)]
        elif self.group_oracles == 'by-type':
            r = []
            for t in HornClauseType:
                label = f"{t.name} clauses"
                l = [c for c in self.clauses if c.hc_type == t]
                r.append((label, self.build_equiv_check(l)))
            return r
        elif self.group_oracles == 'all':
            return [('all', self.build_equiv_check(self.clauses))]
        else:
            raise NotImplementedError(f"Unsupported oracle grouping {self.group_oracles}")



    def build_equiv_check(self, clauses=None):
        """Build an equivalence check for all clauses simultaneously"""
        if clauses is None:
            clauses = self.clauses
        solver = self.build_solver()
        varin, varout = z3.Strings("varin varout")
        isin, isout = z3.Bools("isin isout")
        solver.add(z3.InRe(varout, self.universe))
        solver.add(z3.InRe(varin, self.universe))
        dij = [] # list of alternatives
        for (i,c) in enumerate(clauses):
            form = [c.condition]
            if c.varin is not None:
                form.append(c.varin == varin)
                form.append(isin)
            else:
                form.append(z3.Not(isin))
            if c.varout is not None:
                form.append(c.varout == varout)
                form.append(isout)
            else:
                form.append(z3.Not(isout))
            dij.append(z3.And(form))
        solver.add(z3.Or(dij))
        def equivalence(auto):
            nonlocal solver
            with solver.context():
                solver.add_word_membership(varin, auto, flag=isin)
                solver.add_word_membership(varout, auto, negate=True, flag=isout)
 
                res = solver.check()
                if res == z3.unknown:
                    raise NotImplementedError("Cannot check equivalence")
                if res == z3.unsat:
                    return None

                # Build a counterexample
                m = solver.model()
                cex1 = cex2 = None
                if bool(m[isin]):
                    cex1 = m[varin].as_string()
                if bool(m[isout]):
                    cex2 = m[varout].as_string()
                if cex1 is not None and cex2 is not None: # inductive cex
                    return (cex1, cex2)
                if cex1 is not None:
                    return cex1
                else:
                    return cex2
        return equivalence
    
    def check_sat_based(self):
        """Check satifiability, using SAT-based RMC with length-preserving
        clauses only""" 
        start_time = datetime.now()
        l = ICELearner(self.alpha)
        #equiv_functions = [c.build_equiv_check() for c in self.clauses]
        equiv_functions = self.build_equiv_oracle_list()
        # TODO move this part to a RMC lib
        refined = True
        while (refined):
            refined = False 
            for (equiv_name,f) in equiv_functions:
                print(f"Checking equivalence for {equiv_name}")
                m = l.get_hyp()
                cex = f(m)
                if cex is None:
                    continue
                if type(cex) == tuple:
                    l.solve_inductive_pair(cex)
                elif not m.membership(cex):
                    l.solve_pos_ex(cex)
                elif m.membership(cex):
                    l.solve_neg_ex(cex)
                refined = True
                break
            else:
                l.get_hyp().show(f"Proof of satisfiability, Elapsed time:{datetime.now() - start_time}")
                return True
                break


    def check_lstar_based(self, greatest=True, approx: int=None):
        """Check satifiability, using L*-based RMC with length-preserving
        clauses only.
        This is based on membership oracles for reachable and unsafe states.
        If a state is nor reachable nor bad, a default answer has to be given:
        if True is returned, the learning process aims at learning the greatest
        inductive set, namely the safety set.
        If False is returned, the process learns the smallest inductive set.
        Similar decisions have to be taken for inductive counterexamples.

        approx: how much a transition can change the length of a word?
        If None, will refuse to deal with non-length preserving transitions.
        """
        start_time = datetime.now()
        l = lstar.LStar(self.alpha)
        # Two oracles
        c_init = [c for c in self.clauses if c.hc_type == HornClauseType.INIT]
        c_bad = [c for c in self.clauses if c.hc_type == HornClauseType.BLOCK]
        c_tr = [c for c in self.clauses if c.hc_type == HornClauseType.INDUCTIVE]

        # Check that it's length preserving
        if approx is None:
            for c in self.clauses:
                if c.hc_type != HornClauseType.INDUCTIVE:
                    continue
                if not c.is_length_preserving():
                    raise NotImplementedError(f"Clause {c} is not length preserving, use another method or -a")

        reachable = ReachabilityOracle(
            (c.build_set_oracle() for c in c_init),
            (c.build_transition_oracle() for c in c_tr),
            approx=approx,
        )
        unsafe = ReachabilityOracle(
            (c.build_set_oracle() for c in c_bad),
            (c.build_transition_oracle(post=False) for c in c_tr),
            approx=approx,
        )

        equiv_functions = self.build_equiv_oracle_list()
        refined = True
        while refined:
            refined = False
            while l.get_membership_query() is not None:
                w = l.get_membership_query()
                print("Query %r" % w, end='')
                w_reach = reachable.query(w)
                w_unsafe = unsafe.query(w)
                w_answer = w_reach
                if w_reach and w_unsafe:
                    print(f"{w} is both reachable and unsafe")
                    return False
                elif not w_reach and not w_unsafe:
                    # blury area
                    w_answer = greatest
                print(f"-> {w_reach},{w_unsafe},{w_answer}")
                l.answer_membership_query(w_answer)

            for (equiv_name,f) in equiv_functions:
                print(f"Checking equivalence for {equiv_name}")
                cex = f(l.get_hypothesis())
                if cex is None:
                    continue
                print(f"Got CEX {repr(cex)}")
                if type(cex) == tuple:
                    w_reach = reachable.query(cex[0])
                    w_unsafe = unsafe.query(cex[1])
                    print(f"  (R,U) = ({w_reach}, {w_unsafe})")
                    print(f"membership: ({l.get_hypothesis().membership(cex[0])}, {l.get_hypothesis().membership(cex[1])})")
                    if w_reach and w_unsafe:
                        print(f"init->{cex[0]}->{cex[1]}->bad")
                        return False
                    if w_reach:
                        cex = cex[1]
                    elif w_unsafe:
                        cex = cex[0]
                    else: # arbitrary choice here
                        print(f"Make the inductive choice here {cex}")
                        cex = cex[1] if greatest else cex[0]
                l.feed_cex(cex)
                refined = True
                break
            else:
                l.get_hypothesis().show(f"Proof of satisfiability, Elapsed time:{datetime.now() - start_time}")
                return True
                break


class HornClause(object):
    def __init__(self, c, chc_solver):
        self.c = c
        self.chc_solver = chc_solver
        self.vars = set()
        self.uninterpreted = set()
        while type(c) == z3.z3.QuantifierRef:
            if not c.is_forall():
                raise NotImplementedError(f"clause {c} is not supported")
            body = c.body()
            n = c.num_vars()
            for i in range(n):
                # enumerate range(c.num_vars()) in DESCENDING order
                # thanks z3 for the glitch.
                # TODO: check that this stays correct (unit test)
                v_name, v_sort = c.var_name(n-i-1), c.var_sort(n-i-1)
                if v_sort.name() != "String":
                    raise NotImplementedError(f"Unsupported sort {v_sort}")
                var = z3.Const(v_name, v_sort)
                self.vars.add(var)
                body = z3.substitute(body, (z3.Var(i, v_sort), var))
            c = body

        if body.decl().name() != '=>':
            raise NotImplementedError(f"is this a horn clause? {body}")

        [left, right] = body.children()
        if right.decl().name() == 'not':  #
            print("W: Not is not implemented yet on the right side")
        elif right.decl().name() == 'false':
            right = None
        elif right.decl().kind() != z3.Z3_OP_UNINTERPRETED:
            raise NotImplementedError(f"right side {right} should be uninterpreted")

        # List of uninterpreted predicate on the on left side of =>
        self.pre = list(set(self.collect_uninterpreted(left)))
        # List of uninterpreted predicate on the on right side of =>
        self.post = list(set(self.collect_uninterpreted(right)))

        # Condition for the implication, replace everything uninterpreted by True
        for uint in self.pre:
            left = z3.substitute(left, (uint, z3.BoolVal(True)))

        if len(self.pre + self.post) == 0:
            raise NotImplementedError(f"Cannot deal with {c} without uninterpreted predicate")
        elif max(len(self.pre), len(self.post)) > 1:
            print(f"{repr(self.pre)}, {repr(self.post)} in {c}")
            raise NotImplementedError(f"More than one uninterpreted predicate")
        elif not self.pre:
            self.hc_type = HornClauseType.INIT
        elif not self.post:
            self.hc_type = HornClauseType.BLOCK
        else:
            self.hc_type = HornClauseType.INDUCTIVE
        
        self.condition = left
        self.alpha = list(set(self.collect_letters(self.c)))
        self.varin = self.varout = None
        for pc in self.post:
            self.varout = pc.children()[0]
        for pc in self.pre:
            self.varin = pc.children()[0]

    def __str__(self):
        return f"{self.hc_type.name}: cond: {self.condition}, {self.pre} => {self.post}"

    def collect_uninterpreted(self, f, allowed=True):
        """Collect uninterpreted predicates, they shouldn't be negated.
        """
        yield from ()
        if f is None:
            return

        if hasattr(f, 'children'):
            try:
                if f.decl().name() == 'not':
                    allowed = False
            except z3.z3types.Z3Exception:
                pass
            for c in f.children():
                yield from self.collect_uninterpreted(c,allowed=allowed)

        if hasattr(f, 'body'):
            yield from self.collect_uninterpreted(f.body())
        try:
            decl = f.decl()
        except z3.Z3Exception:
            #print(f"Skipping {f} (has no decl())")
            return False
        if decl.kind() == z3.Z3_OP_UNINTERPRETED:
            name = decl.name()
            if decl.arity() == 0:
                if z3.Const(name, decl.range()) not in self.vars:
                    raise NotImplementedError(f"Free variable {name} ?")
                return
            if decl.arity() > 2:
                raise NotImplementedError(f"Cannot deal with {f}")
            
            d = decl.domain(0)
            r = decl.range()
            if d.name() != "String" or r.name() != "Bool":
                raise NotImplementedError(f"{f}: {d}->{r} but only String->Bool is supported")

            fct = z3.Function(name, d, r)

            if fct not in self.uninterpreted:
                self.uninterpreted.add(fct)
                #print(f"Adding uninterpreted function {fct}")
            #print(f"Adding {f}")
            yield f

    def collect_letters(self, f):
        """Collect all constant letters appearing in a formula"""
        yield from ()
        if hasattr(f, 'children'):
            for c in f.children():
                yield from self.collect_letters(c)
        if hasattr(f, 'is_string_value') and f.is_string_value():
            yield from f.as_string()

    def build_solver(self, negate=False, varout=None, mem=False):
        """Build a solver for the condition.
        It is user's job to add extra conditions for pre/post computations.
        negate: negate the formula (for cex search)
        varout: variable to bound alphabet
        """
        s = self.chc_solver.build_solver(mem=mem)

        if varout is not None:
            s.add(z3.InRe(varout, self.chc_solver.universe))
        if negate:
            s.add(z3.Not(self.condition))
        else:
            s.add(self.condition)
        return s
    
    def is_length_preserving(self):
        """Is the clause length preserving ?"""
        if self.hc_type != HornClauseType.INDUCTIVE:
            return True
        s = self.build_solver()
        # find pre/post variables
        va = self.pre[0].children()[0]
        vb = self.post[0].children()[0]

        s.add(z3.Length(va) != z3.Length(vb))
        res = s.check()

        if res == z3.unsat:
            return True
        elif res == z3.sat:
            return False
        else:
            raise NotImplementedError("Cannot say if len-preserving")

    def build_membership_oracle(self):
        """Make a membership function whether w is in set"""
        if self.hc_type == HornClauseType.INDUCTIVE:
            raise NotImplementedError("No membership for an inductive clause")
        elif self.hc_type == HornClauseType.INIT:
            var = self.post[0].children()[0]
        elif self.hc_type == HornClauseType.BLOCK:
            var = self.pre[0].children()[0]
        solver = self.build_solver(mem=True)
        def mem(w):
            nonlocal var, solver
            with solver.context():
                solver.add(var == z3.StringVal(w))
                res = solver.check()
                if res == z3.unknown:
                    raise NotImplementedError(f"Cannot check membership for {w}")
                return res == z3.sat
        return mem

    def build_transition_oracle(self, post=True):
        """Make a transition function, returning all successors (resp pred)
        of a given word if post=True (resp post=False).
        """
        if self.hc_type != HornClauseType.INDUCTIVE:
            raise NotImplementedError("transition oracle only for inductive clauses")
        if post:
            varin = self.varin
            varout = self.varout
        else: # PRE case: we swap them
            varin = self.varout
            varout = self.varin
        solver = self.build_solver(varout=varout, mem=True)
        def gen(w):
            nonlocal varin, varout, solver
            yield from ()
            with solver.context():
                solver.add(varin == z3.StringVal(w))
                while (res := solver.check()) != z3.unsat:
                    if res == z3.unknown:
                        raise NotImplementedError(f"Cannot proccess succ of {w}")
                    out = solver.model()[varout]
                    yield out.as_string()
                    solver.add(varout != out)
        return gen

    def build_set_oracle(self):
        if self.hc_type == HornClauseType.INDUCTIVE:
            raise NotImplementedError("No membership for an inductive clause")
        elif self.hc_type == HornClauseType.INIT:
            var = self.post[0].children()[0]
        elif self.hc_type == HornClauseType.BLOCK:
            var = self.pre[0].children()[0]
        solver = self.build_solver(varout=var, mem=True)
        def gen(n):
            nonlocal var, solver
            #print(f"Query for {self} and n={n}")
            yield from ()
            with solver.context():
                native_len = False
                if native_len:
                    solver.add(z3.Length(var) == n)
                else:
                    auto = automata.MatrixNFA([0], [n],
                        [ {a: [i+1] for a in self.chc_solver.alpha} for i in range(n)] + [{}])
                    solver.add_word_membership(var, auto)

                while (res := solver.check()) != z3.unsat:
                    if res == z3.unknown:
                        raise NotImplementedError(f"Cannot states of size {n}")
                    out = solver.model()[var]
                    #print(f" --> {out}")
                    yield out.as_string()
                    solver.add(var != out)
        return gen

    def build_equiv_check(self):
        """Check that auto satisfies the given clause. Returns None if this
        is True, or a counterexample, which can be a word or a pair or words
        (inductive counterexample)"""
        #return learner.manual_equivalence_oracle # for testing
        # recall: clause is of the form φ(varin) /\ C(varin,varout) => φ(varout)
        # with φ(varin) or φ(varout) possibly missing.

        # In theory, we just need to bound to Σ* the varin variable
        bound = self.varin if self.varin is not None else self.varout
        solver = self.build_solver(varout=bound)
        def equiv(auto):
            nonlocal solver
            with solver.context():
                # there is a φ(varin) to constraint
                if self.varin is not None:
                    solver.add_word_membership(self.varin, auto)
                # Negate since it appears on the right of ->
                if self.varout is not None:
                    solver.add_word_membership(self.varout, auto, negate=True)
 
                res = solver.check()
                if res == z3.unknown:
                    raise NotImplementedError("Cannot check equivalence")
                if res == z3.unsat:
                    return None

                # Build a counterexample
                m = solver.model()
                cex1 = cex2 = None
                if self.varin is not None:
                    cex1 = m[self.varin].as_string()
                if self.varout is not None:
                    cex2 = m[self.varout].as_string()
                if cex1 is not None and cex2 is not None: # inductive cex
                    return (cex1, cex2)
                if cex1 is not None:
                    return cex1
                else:
                    return cex2
        return equiv
            

class ReachabilityOracle(object):
    """A reachability oracle with caching.
    TODO: move this part to a RMC lib.
    """

    def __init__(self, inits, posts, approx:int = None):
        """Inits = set of initial set of states (oracles),
           posts = set of post functions (oracles),
           """
        self._cache = {}
        self.inits = list(inits)
        self.posts = list(posts)
        self.approx = approx
        self._cache_tr = {}

    def _compute(self, n):
        """Compute the set of reachable states of size n. Simple BFS"""
        if n in self._cache:
            return
        #print(f"Visiting state space for n={n}")
        visited = set()
        for r in range(1 if self.approx is None else (self.approx+1)):
            for init in self.inits:
                visited.update(init(n+r))
                if r>0 and n-r >= 0:
                    visited.update(init(n-r))
        todo = list(visited)
        #print(f"Initial states={todo}")
        while todo:
            src = todo.pop()
            if src not in self._cache_tr:
                self._cache_tr[src] = list()
                for post in self.posts:
                    for dst in post(src):
                        self._cache_tr[src].append(dst)
                        #print(f"{src}->{dst}")
            for dst in self._cache_tr[src]:
                if dst in visited:
                    continue
                if self.approx is None:
                    assert(len(dst) == n)
                elif abs(len(dst) - n) > self.approx:
                    continue
                visited.add(dst)
                todo.append(dst)
        self._cache[n] = visited

    def query(self, w):
        n = len(w)
        self._compute(n)
        return w in self._cache[n]

def test_clauses(fname):
    s = CHCStrSolver(fname)
    for c in s.clauses:
        print(f"Clause {c}")
        print(f"  length preserving?\n  {'yes' if c.is_length_preserving() else 'no'}")

def test_memtr(fname):
    s = CHCStrSolver(fname)
    print("Check some memberships")
    mem1 = s.clauses[0].build_membership_oracle()
    assert(mem1("tnnn"))
    assert(not mem1("ntnnn"))
    assert(mem1("t"))
    assert(not mem1(""))

    print("Check some sucessors")
    post = s.clauses[2].build_transition_oracle()
    pre = s.clauses[2].build_transition_oracle(post=False)
    assert(set(post('tn')) == {'nt'})
    assert(set(post('t')) == set())
    assert(set(pre('tn')) == set())
    assert(set(pre('nt')) == {'tn'})

def test_init(fname):
    s = CHCStrSolver(fname)
    print("Check some initial states")
    init = s.clauses[0].build_set_oracle()
    assert(set(init(3)) == {'tnn'})
    bad = s.clauses[1].build_set_oracle()
    assert(set(bad(3)) == {'tnt', 'ttn', 'ttt', 'ntt', 'nnn'})

def test_reach(fname):
    s = CHCStrSolver(fname)
    o = ReachabilityOracle([s.clauses[0].build_set_oracle()],
                [s.clauses[2].build_transition_oracle()])
    assert(o.query('nnt'))
    assert(not o.query('nttn'))
    assert(o._cache[3] == {'tnn', 'nnt', 'ntn'})

def test_check(fname):
    s = CHCStrSolver(fname)
    print(s.check_sat_based())
solver_list = ['ostrich', 'ostrich-regex', 'z3']
parser = argparse.ArgumentParser(description='Check sat of a SMT2 file in'+\
    "SMT2 format.")
parser.add_argument('fname')
parser.add_argument('--debug', '-d', action='store_true')
parser.add_argument('--least', '-l', action='store_true', default=False,
    help="Prioritize learning the reachable fragment/lfp (def: False, gfp/safety)",
)
parser.add_argument('--approx', '-a', type=int, default=None,
    help="approximate reachability",
)
parser.add_argument('--solver', choices=solver_list,
    help=f"SMT solver (from list {', '.join(solver_list)})",
    )
parser.add_argument('--solver-mem', choices=solver_list,
    help=f"Override SMT solver for MEM queries only",
    )
parser.add_argument('--method', choices=['lstar', 'sat'])
parser.add_argument('--group-oracles', choices=['no', 'by-type', 'all'],
    default='no',
    help="Group all equivalence oracles into one single (default: no), " + \
        "or several oracles, one per clause type (inductive, init and block).")

if __name__ == '__main__':
#    fname = (sys.argv[1:] + ["../chcstr/ex4.smt2"])[0]
#    test_clauses(fname)
#    test_memtr(fname)
#    test_init(fname)
#    test_reach(fname)
#    test_check(fname)
    args = parser.parse_args()

    s = CHCStrSolver(args.fname,
        debug=args.debug,
        solver=args.solver or solver_list[0],
        solver_mem=args.solver_mem or args.solver or solver_list[0],
        group_oracles=args.group_oracles,
    )
    if args.method == 'lstar':
        print("Solving using L* method")
        print(s.check_lstar_based(greatest=not args.least, approx=args.approx))
    else:
        print("Solving using SAT-based method")
        print(s.check_sat_based())
