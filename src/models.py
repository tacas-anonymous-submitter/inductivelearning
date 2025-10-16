#!/bin/env python3

"""Read a RMC model from a file"""

import string

import automata
from automata import MatrixNFA, Morphism

import evenprot

PYTHON_RTS = {
    'evenprot1': (evenprot.init_even, evenprot.bad_simple, evenprot.trans),
    'evenprot2': (evenprot.init_even_all, evenprot.bad_simple, evenprot.trans),
    'evenprot3': (evenprot.init_even, evenprot.bad_mild, evenprot.trans),
    'evenprot4': (evenprot.init_even_all, evenprot.bad_mild, evenprot.trans),
    'evenprot5': (evenprot.init_even, evenprot.bad, evenprot.trans),
    'evenprot6': (evenprot.init_even_all, evenprot.bad, evenprot.trans),
}

def handle_eps_transitions(automaton_set, transitions):
    matrix = automaton_set[2]
    for start_t in transitions.keys():
        if start_t not in matrix.keys():
            matrix[start_t] = {}
        for end_t in transitions[start_t]:
            if end_t not in matrix.keys():
                matrix[end_t] = {}

    for start_t in transitions.keys():
        if start_t not in matrix.keys():
            matrix[start_t] = {}
        for end_t in transitions[start_t]:
            if end_t not in matrix.keys():
                matrix[end_t] = {}

            if start_t in automaton_set[0]:
                automaton_set[0].add(end_t)
            if end_t in automaton_set[1]:
                automaton_set[1].add(start_t)

            for letter in matrix[end_t].keys():
                if letter not in matrix[start_t].keys():
                    matrix[start_t][letter] = []
                matrix[start_t][letter] = list(set(matrix[start_t][letter] + matrix[end_t][letter]))


def reformat_transition_matrix(matrix, alphabet):
    res = dict()
    for src in matrix.keys():
        res[src] = dict()
        for letter in matrix[src].keys():
            letters = letter.split('/')
            alphabet.add(letters[0])
            alphabet.add(letters[1])
            if not letters[0] in res[src].keys():
                res[src][letters[0]] = dict()
            res[src][letters[0]][letters[1]] = matrix[src][letter]
    return res


def parse_file(file_path):
    curr_set = None
    curr_eps_transitions = dict()
    alphabet = set()

    init_init = set()
    init_acc = set()
    init_matrix = dict()

    bad_init = set()
    bad_acc = set()
    bad_matrix = dict()

    transition_init = set()
    transition_acc = set()
    transition_matrix = dict()

    is_commented = False

    with open(file_path, 'r') as f:
        lines = f.readlines()

    for line in lines:
        nline = line.strip('\n').lstrip()

        if is_commented and '*/' in nline:
            is_commented = False
            nline = ''.join(nline.split('*/')[1:])
        if not is_commented and '/*' in nline:
            is_commented = True
            nline = nline.split('/*')[0]

        if len(nline) == 0 or nline.startswith("//") or is_commented:
            continue
        if curr_set is None and not '{' in line:
            continue

        if nline.startswith("Initial"):
            curr_set = (init_init, init_acc, init_matrix)
            continue
        if nline.startswith("Bad"):
            curr_set = (bad_init, bad_acc, bad_matrix)
            continue
        if nline.startswith("Transition"):
            curr_set = (transition_init, transition_acc, transition_matrix)
            continue
        if '}' in line:
            handle_eps_transitions(curr_set, curr_eps_transitions)
            curr_set = None
            curr_eps_transitions = dict()
            continue

        if ':' in nline:
            line_list = nline.replace(' ', '').replace(';', '').split(':')
            curr_set_spec = curr_set[0] if line_list[0] == "init" else curr_set[1]
            for state in line_list[1].split(','):
                curr_set_spec.add(state)
        elif '->' in nline:
            line_list = nline.replace(';', '').split(' ')
            if len(line_list) == 3:
                if line_list[0] not in curr_eps_transitions.keys():
                    curr_eps_transitions[line_list[0]] = []
                curr_eps_transitions[line_list[0]].append(line_list[2])
                continue
            state_dep, state_arr, letter = line_list[0], line_list[2], line_list[3]
            matrix = curr_set[2]
            if not '/' in letter:
                alphabet.add(letter)
            if state_dep not in matrix.keys():
                matrix[state_dep] = {}
            if state_arr not in matrix.keys():
                matrix[state_arr] = {}
            if letter not in matrix[state_dep].keys():
                matrix[state_dep][letter] = []
            matrix[state_dep][letter].append(state_arr)

    init = MatrixNFA(init_init, init_acc, init_matrix)
    bad = MatrixNFA(bad_init, bad_acc, bad_matrix)
    transition_tab = reformat_transition_matrix(transition_matrix, alphabet)
    transducer = automata.Transducer(alphabet, transition_tab, transition_init, transition_acc)

    init.alphabet = alphabet
    bad.alphabet = alphabet
    
    return reduce_alphabet(init, bad, transducer)

def reduce_alphabet(init, bad, trans):
    """Reduce the alphabet to one letter if possible"""
    replacable = string.ascii_letters
    if all(len(x)==1 for x in init.alphabet):
        return (init, bad, trans)
    if len(replacable) < len(init.alphabet):
        raise NotImplementedError(f"Not enough letters to represent " + \
                f"this system ({len(init.alphabet)})")
    map1d = {}
    map2d = {}
    for (i,x) in enumerate(init.alphabet):
        map1d[replacable[i]] = [x]
        for (j,y) in enumerate(init.alphabet):
            map2d[(replacable[i], replacable[j])] = [(x,y)]
    
    return (
        Morphism(init, map1d.keys(), map1d.get),
        Morphism(bad, map1d.keys(), map1d.get),
        Morphism(trans, map2d.keys(), map2d.get),
    )
if __name__ == '__main__':
    parse_file("../models/transducers/mux-array.txt")
