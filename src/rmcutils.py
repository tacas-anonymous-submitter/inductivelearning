
import automata

class UnsafeSystem(Exception):
    def __init__(self, proof):
        super().__init__(f"System unsafe: {proof}")

class AbstractMemOracle(object):
    """A Membership oracle, in full generality"""
    def query(self, w, extra_a=[]):
        """Query membership of w, that is to say:
        Should a word w be in the set, the answer is in form a generator
        with values:
         * True if w must be in the set
         * False if w must not be in the set
         * possibly other pairs (a,w) where a is in extra_a if a in the set
         implies w in the set.

        Boolean values are assumed to be yield first. An empty generator
        is possible if w's status is unknown.
        """
        raise NotImplementedError

class AbstractReachabilityOracle(AbstractMemOracle):
    """A reachability oracle with caching.

    A query always returns an non-empty generator:
     * [True] if w is reachable
     * [False] if w is not reachable
     * a list of pairs (a,w) or (w,a) with a provided
    """

    def __init__(self):
        # : cached accessibility, either from a given length n, or from a state
        self._cache = {}
        # : cached transitions
        self._cache_tr = {}

    def init_states(self, n):
        """Enumerate all states of length n"""
        raise NotImplementedError

    def post(self, state):
        """Enumerate sucessor of a state"""
        raise NotImplementedError
    
    def _get_transition(self, src):
        """Internal cached transition"""
        if src not in self._cache_tr:
            self._cache_tr[src] = list()
            for dst in self.post(src):
                self._cache_tr[src].append(dst)
        return self._cache_tr[src]
    
    def _compute(self, n):
        """Compute the set of reachable states of size n. Simple BFS"""
        if n in self._cache:
            return self._cache[n]
        #print(f"Visiting state space for n={n}")
        visited = set()
        for st in self.init_states(n):
            visited.add(st)
        todo = list(visited)
        #print(f"Initial states={todo}")
        while todo:
            src = todo.pop()
            for dst in self._get_transition(src):
                if dst in visited:
                    continue
                visited.add(dst)
                todo.append(dst)
        self._cache[n] = visited
        return self._cache[n]

    def _compute_extra(self, init_s):
        """Compute the set of reachable states from init_s. Simple BFS"""
        if init_s in self._cache:
            return self._cache[init_s]
        #print(f"Visiting state space for {init_s}")
        visited = {init_s}
        todo = list(visited)
        #print(f"Initial states={todo}")
        while todo:
            src = todo.pop()
            for dst in self._get_transition(src):
                if dst in visited:
                    continue
                # If dst is also an extra, directly add them
                if dst in self._cache:
                    visited.update(self._cache[dst])
                else:
                    visited.add(dst)
                    todo.append(dst)
        self._cache[init_s] = visited
        return self._cache[init_s]
        

    def query(self, w, extra_a=[]):
        """Query membership of w, that is to say: is w reachable from an initial
        state of the same length?
        """
        n = len(w)
        self._compute(n)
        if w in self._compute(n):
            yield True
            return
        # Look for extras
        found = False
        for extra in extra_a:
            if len(w) != len(extra):
                continue
            if w in self._compute_extra(extra):
                yield (extra, w)
                found = True
        # None found
        if not found:
            yield False

class TransducerReachabilityOracle(AbstractReachabilityOracle):
    """A reachability oracle given by a regular language is initial state
    and a length-preserving transducer.
    """

    def __init__(self, init, trans, backward=False):
        super().__init__()
        self.init = init
        self.trans = trans
        self.backward = backward

    def init_states(self, n):
        """Enumerate all words of length n"""
        return automata.enumerate_words(self.init, n)

    def post(self, word):
        """Compute all successor of a word by the length-p transducer"""
        auto = automata.Post(self.trans,
            automata.SingleWordAcceptor(word),
            backward=self.backward)
        return automata.enumerate_words(auto, len(word))
    
    def query(self, w, extra_a=[]):
        """If backwards, also reverse the tuples"""
        if not self.backward:
            yield from super().query(w, extra_a)
        else:
            for it in super().query(w, extra_a):
                if it in [True, False]:
                    yield it
                else:
                    yield it[::-1]

class SafetyMemOracle(AbstractMemOracle):
    def __init__(self, init, bad, trans):
        self.init = init
        self.bad = bad
        self.trans = trans
        self.reach_oracle = TransducerReachabilityOracle(init, trans)
        self.unsafe_oracle = TransducerReachabilityOracle(bad, trans, backward=True)

    def query(self, w, extra_a=[]):
        res_r = self.reach_oracle.query(w, extra_a)
        res_u = self.unsafe_oracle.query(w, extra_a)

        res_r0 = next(res_r, None)
        res_u0 = next(res_u, None)
        if res_r0 is True and res_u0 is True:
            raise Exception(f"Unsafe system: {w} is both reachable and unsafe")
        if res_r0 is True: # Definitely reachable
            #print("(Reachable)", end="")
            yield True
        if res_u0 is True:
            #print("(Unsafe)", end="")
            yield False
        else:
            # We will dump all known pairs
            yield from ()
            if res_r0 not in [False, None]:
                yield res_r0
            yield from res_r
            if res_u0 not in [False, None]:
                yield res_u0
            yield from res_u

class SureSafetyMemOracle(SafetyMemOracle):
    def __init__(self, init, bad, trans, strict):
        """strict: if unknown answer, always return "not strict" """
        super().__init__(init, bad, trans)
        self.strict = strict

    def query(self, w, extra_a=[]):
        # NB: it's probably not optimal to evaluate all, but we might
        # assume that a sure teacher won't make the teacher ask queries with
        # assumptions to in turn we will never have answer longer than 1
        res = list(super().query(w, extra_a))
        if not res: # Unknown ? then accept the word iff non strict
            #print(f"Default answer for {w} -> {not self.strict}")
            yield (not self.strict)
        else:
            yield from res

class EquivalenceOracle(object):
    def __init__(self, mem:SafetyMemOracle):
        self.mem = mem

    def query(self, hyp):
        # All initial states should be in hyp
        cex = automata.find_word(automata.Difference(self.mem.init, hyp))
        if cex is not None:
            return cex

        # Bad states should not be in hyp
        cex = automata.find_word(automata.Intersection(self.mem.bad, hyp))
        if cex is not None:
            return cex

        # Inductive invariant
        cex = automata.find_word(automata.InductiveFalsifier(self.mem.trans, hyp))
        if cex is not None:
            w1 = self.mem.init.format_word(a for (a,_) in cex)
            w2 = self.mem.init.format_word(a for (_,a) in cex)
            #print(f"Got inductive pair {w1}->{w2}")
            if hyp.membership(w2) or not hyp.membership(w1):
                raise Exception("This pair is satisfied")
            ans1 = list(self.mem.query(w1))
            if not ans1:   # There is no clear answer (empty list)
                return (w1, w2)
            elif ans1[0] is True: # First answer is True, then w2 should also be True
                return w2
            elif ans1[0] is False:
                return w1
            else: # should never happen
                return Exception(f"Weird membership oracle answer: {ans}")

        # No cex found !
        return None
