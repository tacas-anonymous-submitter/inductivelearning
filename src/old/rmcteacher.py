"""
IdMAT Teacher for a RMC problem"""

from automata import Difference, Intersection, find_word, InductiveFalsifier

class RMCTeacher:
    """A IdMAT teacher for a RMC problem. Takes as an input the alphabet,
    an DFA of init-itial states, a DFA of bad states, and a 
    DFA of transition, the latter one on alphabet^2"""
    def __init__(self, alphabet, init, bad, transition):
        self.alphabet = alphabet
        self.init = init
        self.bad = bad
        self.transition = transition

    def answer_membership_query(self, word, unknowns):
        if self.init.membership(word):
            return True, None, None
        if self.bad.membership(word):
            return False, None, None
        if word in unknowns:
            return None, None, None

        pre_star = {word}
        post_star = {word}
        previous_pre_star = {word}
        previous_post_star = {word}
        while len(previous_post_star) != 0 and len(previous_pre_star) != 0:
            next_pre = set()
            next_post = set()

            for pre in previous_pre_star:
                next_pre = next_pre.union(self.transition.get_pre(pre))
            previous_pre_star = next_pre.difference(pre_star)
            for prev_word in previous_pre_star:
                if self.init.membership(prev_word):
                    return True, None, None
                if prev_word in unknowns:
                    return None, prev_word, False

            for post in previous_post_star:
                next_post = next_post.union(self.transition.get_post(post))
            previous_post_star = next_post.difference(post_star)
            for post_word in previous_post_star:
                if self.bad.membership(post_word):
                    return False, None, None
                if post_word in unknowns:
                    return None, post_word, True

            pre_star = pre_star.union(next_pre)
            post_star = post_star.union(previous_post_star)
        return None, None, None

    def answer_equivalence_query(self, hypothesis):
        missing_init_automaton = Difference(self.init, hypothesis)
        missing_init_word = find_word(missing_init_automaton)
        if missing_init_word is not None:
            return missing_init_word, None

        present_bad_automaton = Intersection(self.bad, hypothesis)
        present_bad_word = find_word(present_bad_automaton)
        if present_bad_word is not None:
            return present_bad_word, None

        induction_missing_automaton = InductiveFalsifier(self.transition, hypothesis)
        induction_missing_words = find_word(induction_missing_automaton)
        if induction_missing_words is not None:
            pre = ()
            post = ()
            for l in induction_missing_words:
                pre += (l[0],)
                post += (l[1],)
            assert post in self.transition.get_post(pre), (pre, post)
            return pre, post

        return None, None

class UnknownInductiveTeacher(L_ICE_Teacher):
    def __init__(self, l_ice_teacher, include_non_post):
        super().__init__(l_ice_teacher.alphabet, l_ice_teacher.init, l_ice_teacher.bad, l_ice_teacher.transition)
        self.include_non_post = include_non_post

    def __answer_membership_query(self, word):
        if self.init.membership(word):
            return True
        if self.bad.membership(word):
            return False

        pre_star = {word}
        post_star = {word}
        previous_pre_star = {word}
        previous_post_star = {word}
        while len(previous_post_star) != 0 and len(previous_pre_star) != 0:
            next_pre = set()
            next_post = set()

            for pre in previous_pre_star:
                next_pre = next_pre.union(self.transition.get_pre(pre))
            previous_pre_star = next_pre.difference(pre_star)
            for prev_word in previous_pre_star:
                if self.init.membership(prev_word):
                    return True

            for post in previous_post_star:
                next_post = next_post.union(self.transition.get_post(post))
            previous_post_star = next_post.difference(post_star)
            for post_word in previous_post_star:
                if self.bad.membership(post_word):
                    return False
            pre_star = pre_star.union(next_pre)
            post_star = post_star.union(previous_post_star)
        return self.include_non_post

    def answer_membership_query(self, word, unknowns):
        return self.__answer_membership_query(word), None, None

    def __answer_equivalence_query(self, hypothesis):
        missing_init_automaton = Difference(self.init, hypothesis)
        missing_init_word = find_word(missing_init_automaton)
        if missing_init_word is not None:
            return missing_init_word, None

        present_bad_automaton = Intersection(self.bad, hypothesis)
        present_bad_word = find_word(present_bad_automaton)
        if present_bad_word is not None:
            return present_bad_word, None

        induction_missing_automaton = InductiveFalsifier(self.transition, hypothesis)
        induction_missing_words = find_word(induction_missing_automaton)
        if induction_missing_words is not None:
            pre = ()
            post = ()
            for l in induction_missing_words:
                pre += (l[0],)
                post += (l[1],)
            assert post in self.transition.get_post(pre), (pre, post)
            pre_membership = self.__answer_membership_query(pre)
            post_membership = self.__answer_membership_query(post)

            if pre_membership is False:
                return pre, None
            if post_membership is True:
                return post, None
            return pre, post

        return None, None

    def answer_equivalence_query(self, hypothesis):
        return self.__answer_equivalence_query(hypothesis)#, None
