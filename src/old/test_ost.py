#!/bin/env python3

import automata
if __name__ == "__main__":
#    target = automata.Kleene(automata.Disjunction(
#         automata.SingleWordAcceptor("ab"),
#         automata.SingleWordAcceptor("aab"),
#    ))
#    target = automata.Determinization(target)
#    target.show()
    target = automata.MatrixNFA(
        [0], [0],
        {0: {'a': [1]},
         1: {'a': [2], 'b': [0]},
         2: {'b': [0]},
        }
    )

    print(target.to_ostrich_transducer(preamble=True))
