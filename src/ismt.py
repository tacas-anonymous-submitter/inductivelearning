#!/bin/env python3

"""Interactive smt2 solver wrapper"""

import z3
import json
import os
import select
import subprocess
import sexpdata
import sys
import regex
from contextlib import contextmanager

CONFIG_FILES = [
    'config.json',
    '../config.json',
    'config.json.sample',
    '../config.json.sample',
]

def _get_default_solver(name):
    for fname in CONFIG_FILES:
        if not os.path.exists(fname):
            continue
        with open(fname, 'r') as f:
            config = json.load(f)
        return config[name]['bin']
    else:
        raise Exception("Please configure config.json correctly or run from " +\
            "the correct directory")

class Solver():
    
    def __init__(self, path, debug=False, silent=True, native_auto=False):
        if silent:
            stderr = subprocess.DEVNULL
        else:
            stderr = sys.stderr
        try:
            self._proc = subprocess.Popen(path, stdin=subprocess.PIPE,
                stdout=subprocess.PIPE, stderr=stderr)
        except FileNotFoundError:
            raise Exception(f"Solver path {path} incorrect (not found), " +\
                "please verify your setup and especially your config.json")

        self.debug = debug
        self.native_auto = native_auto
        self._declared_vars = [set()]


    def _cmd(self, cmd):
        if self.debug:
            print(f"Sending({id(self)}) {repr(cmd)}")
        self._proc.stdin.write(cmd.encode('ascii') + b'\n')
        self._proc.stdin.flush()

    def push(self):
        self._cmd('(push 1)')
        self._declared_vars.append(set(self._declared_vars[-1]))

    def pop(self):
        self._cmd('(pop 1)')
        self._declared_vars.pop()

    
    def declare_var(self, v):
        if v not in self._declared_vars[-1]:
            self._declared_vars[-1].add(v)
            self._cmd(v.decl().sexpr())

    def check(self):
        self._cmd('(check-sat)')
        res = self._proc.stdout.readline().decode('ascii').strip()
        return {'sat': z3.sat, 'unsat': z3.unsat, 'unknown': z3.unknown}[res]

    
    def add(self, form):
        for v in z3.z3util.get_vars(form):
            self.declare_var(v)
        self._cmd(f"(assert {form.sexpr()})")

    def add_word_membership(self, v, auto, negate=False, flag=None):
        """Add a constraint of the form "v in Language(auto)".
        negate= True means "notin" instead of "in"
        flag is a boolean expression enabling this membership.
        """
        if not self.native_auto:
            f = z3.InRe(v, auto.to_regex(regex.Z3Builder()))
            # TODO: better to just revert the auto ?
            if negate:
                f = z3.Not(f)
            self.add(f)
        else:
            self.declare_var(v)
            e = f"(str.in.re {v.sexpr()} " + \
                f"(re.from_automaton \"{auto.to_ostrich_auto()}\"))"
            if negate:
                e = f"(not {e})"
            if flag is not None:
                for v in z3.z3util.get_vars(flag):
                    self.declare_var(v)
                e = f"(=> {flag.sexpr()} {e})"
            self._cmd(f"(assert {e})")
                

    def model(self):
        self._cmd("(get-model)")
        buff = last = self._proc.stdout.readline().decode('ascii')
        while last.rstrip() != ')': # TODO find a better way
            last = self._proc.stdout.readline().decode('ascii')
            buff += last
        if self.debug:
            print(f"Got model: {repr(buff)}")
        # Parse the result to make a simple dict
        data = sexpdata.loads(buff)
        res = {}
        for entry in data:
            if type(entry) == sexpdata.Symbol:
                if entry.value() == 'model':
                    # Ok, ostrich likes to say useless things
                    continue
                raise NotImplementedError(f"Weird symbol found in model")
            assert(len(entry) == 5)
            assert(entry[0].value() == 'define-fun')
            v_name = entry[1].value()
            if len(entry[2]) != 0:
                raise NotImplementedError("Sorry can't deal with functions")
            v_type = entry[3].value()
            v_value = entry[4]
            # Ostrich returns some extra values (TODO why ?)
            if v_type == 'RegLan':
                print("W: RegLan type in model, skipping")
                continue
            if not hasattr(z3, v_type + 'Val'):
                raise NotImplementedError(f"Unknown type {v_type}")
            v_var = getattr(z3, v_type)(v_name)
            if v_value == sexpdata.loads('false'):
                res[v_var] = getattr(z3, v_type + 'Val')(False)
            elif v_value == sexpdata.loads('true'):
                res[v_var] = getattr(z3, v_type + 'Val')(True)
            else:   
                res[v_var] = getattr(z3, v_type + 'Val')(v_value)
        return res
        
    def model_fail(self):
        self._cmd("(get-model)")
        return sexpdata.load(self._proc.stdout)
    
    
    _in_context = False
    @contextmanager
    def context(self):
        """Enter a context whose extra clauses are removed when exited"""
        if self._in_context:
            raise NotImplementedError("Nested context not supported")
        self._in_context = True
        self.push()
        try:
            yield self
        finally:
            self.pop()
            self._in_context = False

class Z3(Solver):
    def __init__(self, path=None, debug=False, silent=True):
        if path is None:
            path = _get_default_solver('z3')
        super().__init__(path, debug, silent)

class Ostrich(Solver):
    def __init__(self, path=None,
        debug=False,
        silent=True,
        native_auto=True,
        ):
        if path is None:
            path = _get_default_solver('ostrich')
        super().__init__(path, debug, silent, native_auto)


def test_z3():
    s = Z3()
    x = z3.Int('x')
    y = z3.String('y')
    s.add(z3.Or(x*2 == 84, x == 0))
    s.add(y == "Hello world")
    print(s.check()) # sat
    s.add(x != 0)
    print(s.check()) # sat
    s.push()
    s.add(x != 42)
    print(s.check()) # unsat
    s.pop()
    print(s.check()) # sat again
    print(f"model: {repr(s.model())}")



def test_ostrich():
    s = Ostrich()
    x = z3.String('x')
    s.add(z3.InRe(x, z3.Star(z3.Re("ab"))))
    for i in range(5):
        print(s.check())
        m = s.model()
        print(m)
        s.add(x != m[x])

if __name__ == '__main__':
    test_z3()
    test_ostrich()
    

