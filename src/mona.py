from test import NFA
class MonaDFA(NFA):
    """DFA as exported by MONA (export() feature)
    """
    def __init__(self, f):
        f.readline() # expect 'MONA DFA\n'
        (_, nbvar) = f.readline().split(':', 1) # expect "number of variables: 2\n"
        nbvar = int(nbvar.strip())
        (_, variables) = f.readline().split(':',1) # expect 'number of variables: 2\n'
        variables = variables.strip().split(' ')
        assert(len(variables) == nbvar)
        (_, varorders) = f.readline().split(':',1) # expect 'orders: 2 2\n'
        varorders = varorders.strip().split(' ')
        varorders = [int(o) for o in varorders]
        assert(len(varorders) == nbvar)
        (_, nbstates) = f.readline().split(':',1) # expect 'states: 3\n'
        self.nbStates = int(nbstates.strip())
        (_, initial) = f.readline().split(':',1) # expect initial: 0\n'
        assert(initial.strip() == '0')
        (_, bddnodes) = f.readline().split(':',1) #expect 'bdd nodes: 4\n'
        bddnodes = int(bddnodes.strip())
        (_, final) = f.readline().split(':', 1) # expect 'final: ...\n'
        self.final = [acc == '1' for acc in final.strip().split(' ')]
        (_, behaviour) = f.readline().split(':', 1) # expect: 'behaviour: ...\n'
        self.behaviour = [int(st) for st in behaviour.strip().split(' ')]
        f.readline() # expect "bdd:\n"
        self.bdd = {}
        for (i, line) in enumerate(iter(f.readline, "end\n")):
            self.bdd[i] = [int(x) for x in line.strip().split(' ')]
        assert(len(self.bdd) == bddnodes)
        self.varorders = varorders
        self.variables = variables
        super().__init__(range(1<<nbvar))

    def getNbStates(self):
        return self.nbStates

    def getInitial(self):
        yield 0

    def isAccepting(self, st):
        return self.final[st]

    def getSucc(self, src, letter):
        node = self.behaviour[src]
        while self.bdd[node][0] != -1:
            if bool(letter & (1<<self.bdd[node][0])):
                node = self.bdd[node][2]
            else:
                node = self.bdd[node][1]
        yield self.bdd[node][1]


if __name__ == '__main__':
    a = MonaDFA(open('tests/test.dfa', 'r'))
    a.show()


