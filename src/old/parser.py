#!/bin/env python3


"""transducer to CHC SMT converter"""

import automata
import regex
import re
from collections import deque
import networkx as nx
import sys
from collections import defaultdict

def bfs(graph, start, dict):
    visited = set()          
    queue = deque([start])     
    visited.add(start)          
    res = []
    while queue:
        vertex = queue.popleft()   
        res.append(vertex)     
        for neighbor in graph[vertex]:
            if neighbor not in visited:
                visited.add(neighbor)
                queue.append(neighbor) 
    return res

def trans2smt(filename):
    content = ""

    with open(filename,'r',encoding='utf-8') as f:
        for line in f.readlines():
            line = line.strip()
            if line.startswith("//"):
                pass
            else:
                content += line

    ini = re.findall('Initial\s*\{(.*)\}closedUnderTransitions;', content,re.S)
    ini_str = ini[0].strip()
    bad = re.findall('Bad\s*\{(.*)\}\s*.*monolithicWitness;', content,re.S)
    bad_str = bad[0].strip()
    trans = re.findall('Transition\s*\{(.*)\}\s*.*Bad', content,re.S)
    trans_str = trans[0].strip()
    ini_smt = AutomatonModel(ini_str).ini_to_regex()
    bad_smt = AutomatonModel(bad_str).bad_to_regex()
    trans_smt = AutomatonModel(trans_str).to_transducer()
    return ini_smt + "\n\n\n" +  bad_smt + "\n\n\n" + trans_smt

class DFAModel(automata.NFA):
    def __init__(self, alphabet, init, states, trans, accepts):
        super().__init__(alphabet)
        self.size = len(states)
        self.initial = init
        self.transition = trans
        self.final = accepts
        self.graph = dict()

    def getNbStates(self):
        return self.size

    def get_succ(self, src, letter):
        for tran in self.transition:
            if src == tran[0] and letter == tran[1]:
                yield tran[2]

    def get_initial(self):
        yield self.initial

    def is_accepting(self, st):
        return (st in self.final)
    
class AutomatonModel():
    def __init__(self, str) -> None:
        self.str = str
        self.alpha = set()
        self.accepting_states = []
        self.init = []
        self.states = []
        self.trans = []
        self.transition = dict()
        self.alph_dict = dict() 
        self.sequence = list()
        self.loop_flag = set()
        self.model_str = self.preprocess()

    def preprocess(self):
        for i in self.str.split(";"):
            if i.startswith("init:"):
                self.init = i.split(":")[1].strip()
                self.states.extend(self.init)
            elif i.startswith("accepting:"):
                accepting_state = i.split(":")[1].strip()
                if "," in accepting_state:
                    for i in accepting_state.split(","): 
                        self.accepting_states.append(i.strip())
                else:
                    self.accepting_states.append(accepting_state)
                self.states.extend(self.accepting_states)
            elif "->" in i:
                    transition_parts =i.split("->")
                    from_state, to_and_symbol = transition_parts[0].strip(), transition_parts[1].strip()
                    if not " " in to_and_symbol:
                        to_state = to_and_symbol
                        symbol = ""
                        self.alpha.add("")
                    else:
                        to_state, symbol = to_and_symbol.split()
                        if "/" in symbol:
                            for i in symbol.split("/"):
                                self.alpha.add(i)
                        else:
                            self.alpha.add(symbol)
                        self.alpha.add(symbol)
                    self.trans.append((from_state, symbol, to_state))

                    if from_state == to_state and '/' in symbol:   # self loop
                        self.loop_flag.add(from_state)
                        if from_state not in self.alph_dict.keys():
                            self.alph_dict[from_state] = symbol
                        else:
                            self.alph_dict[from_state] = self.alph_dict[from_state] + '+' + symbol
                    elif from_state == to_state and "" in symbol:
                        self.loop_flag.add(from_state)
                        if from_state not in self.alph_dict.keys():
                            self.alph_dict[from_state] = "/"
                        else:
                            self.alph_dict[from_state] = self.alph_dict[from_state] + '+' + "/"
                    else:
                        if (from_state, to_state) not in self.transition.keys():
                            self.transition[(from_state, to_state)] = symbol
                        else:
                            self.transition[(from_state, to_state)] = self.transition[(from_state, to_state)] + '+' + symbol

        model = DFAModel(self.alpha, self.init, self.states, self.trans, self.accepting_states)
        return model.to_regex(regex.Z3Builder()).sexpr().replace("\n", "")        
    
    def to_transducer(self):
        in_edge_dict = dict() # recode the in-edge relations
        label_dict = dict() # variable v_inx1:regular expression, variable str: smt clause
        G = nx.DiGraph()
        G.add_edges_from(self.transition.keys())
        sort_dict = dict()
        cyc_f = False
        for i in (nx.simple_cycles(G)):
            cyc_f = True
        if cyc_f:
            raise NotImplementedError("can not support cycle rmc example now")
        else:
            for i in G.edges():
                if i[0] in sort_dict.keys():
                    if i[1] not in sort_dict.keys():
                        sort_dict[i[1]] = sort_dict[i[0]]+1
                    else:
                        sort_dict[i[1]] = max(sort_dict[i[1]], sort_dict[i[0]]+1)
                else:
                    sort_dict[i[0]] = 0
                    if i[1] not in sort_dict.keys():
                        sort_dict[i[1]] = 1
                    else:
                        sort_dict[i[1]] = max(sort_dict[i[1]], 1)

        for i in G.nodes():
            in_edge_dict[i] = list (map (lambda x: x[0], G.in_edges(i)))
    
        sequence = ([k for k, v in sorted(sort_dict.items(), key=lambda item: item[1])]) # sequence of traverse


        label_dict[self.init] = [("", "", [])]

        for i in sequence:
            if i == self.init:
                continue 
            for j in in_edge_dict[i]:
                alp = self.transition[(j,i)]
                if '+' in alp:
                    edges = alp.split('+')
                    for e in edges:
                        if '/' not in e:
                            print("fix it!")
                        else:
                            input, output= e.split("/")
                            if i not in label_dict.keys():
                                if j != self.init:
                                    label_dict[i] =  list((map(lambda x: (f'{x[0]} "{input}"', f'{x[1]} "{output}"', x[2]), label_dict[j])))
                                else:
                                    label_dict[i] =  list((map(lambda x: (f'"{input}"', f'"{output}"', x[2]), label_dict[j])))
                            else:
                                if j != self.init:
                                    label_dict[i].extend(list((map(lambda x: (f'{x[0]} "{input}"', f'{x[1]} "{output}"', x[2]), label_dict[j]))))
                                else:
                                    label_dict[i].extend(list((map(lambda x: (f'"{input}"', f'"{output}"', x[2]), label_dict[j]))))
                else:
                    if '/' in alp:
                        input, output = alp.split('/')
                    else:
                        input, output = "", ""
                    if i not in label_dict.keys():
                        if j != self.init:
                            label_dict[i] =  list((map(lambda x: (f'{x[0]} "{input}"', f'{x[1]} "{output}"', x[2]), label_dict[j])))
                        else:
                            label_dict[i] =  list((map(lambda x: (f'"{input}"', f'"{output}"', x[2]), label_dict[j])))
                    else:
                        if j != self.init:
                            label_dict[i].extend(list((map(lambda x: (f'{x[0]} "{input}"', f'{x[1]} "{output}"', x[2]), label_dict[j]))))
                        else:
                            label_dict[i].extend(list((map(lambda x: (f'"{input}"', f'"{output}"', x[2]), label_dict[j]))))

            if i in self.loop_flag:
                if '+' in (self.alph_dict[i]):
                    alps = self.alph_dict[i].split('+')
                    tmp_list = []
                    for a in alps:
                        input1, output1 = a.split('/')
                        if input1 == output1:
                            tmp_list.extend(list(map(lambda x: (f'{x[0]} A{len(x[2])}', f'{x[1]} A{len(x[2])}', x[2] + ([f're.* (str.to_re "{input1}")'])), label_dict[i])))
                        else:
                            raise NotImplementedError("can not support non-copy self loop")
                    
                    label_dict[i] = tmp_list
                else:
                    input1, output1 = self.alph_dict[i].split('/')
                    if input1 == output1:
                        label_dict[i] = list (map (lambda x: (f'{x[0]} A{len(x[2])}', f'{x[1]} A{len(x[2])}', x[2] + ([f're.* (str.to_re "{input1}")'])), label_dict[i]))
                    else:
                        raise NotImplementedError("can not support non-copy self loop")
                    
        # Below part output the generated formula 
        tab = " "
        def solve_tuple(t):
            y_str, x_str, y_reg = t
            temp_y = ""
            nonlocal tab 
            for (i,yr) in enumerate(y_reg):
                temp_y += f"{tab*8}(str.in_re A{i} ({yr}))\n"
            return (f"{tab*6}(and\n{tab*8}(Acc Y)\n{tab*8}(= Y (str.++ {y_str}))\n{tab*8}(= X (str.++ {x_str}))\n{temp_y}{tab*6})")    

        variable_decl = ""
        num_var = 0
        result1 = ""
        for k, v in label_dict.items():
            if k in self.accepting_states:
                temp = ""
                if len(v) > 1:
                    for ele in v:
                        num_var = max(num_var, len(ele[2]))
                        temp += f"{solve_tuple(ele)}\n"
                else:
                    for j in v:
                        num_var = max(num_var, len(j[2]))
                        temp = (solve_tuple(j))+"\n" 
                result1 += (temp)
        for i in range(num_var):
            variable_decl+=f" (A{i} String)"
        result = f"(assert\n{tab*2}(forall ((X String) (Y String) {variable_decl})\n{tab*4}(=>\n{tab*4}(or\n{result1}"
        result += f'{tab*4})\n{tab*4}(Acc X)\n{tab*4})\n{tab*2})\n)'
        return result
    
    def ini_to_regex(self):
        result = '(assert\n  (forall ((X String))\n    (=>\n'
        result += f'      (str.in_re X ' + self.model_str + ')\n'
        result += '      (Acc X)\n    )\n  )\n)\n'
        return result
    
    def bad_to_regex(self):
        result = '(assert\n  (forall ((X String))\n    (=>\n      (and\n'
        result += f'      (str.in_re X ' + self.model_str + ')\n'
        result += '        (Acc X)\n      )\n      false\n    )\n  )\n)\n'
        return result


if __name__ == '__main__':
    filename =  sys.argv[1] + ".txt"
    output_name = "../chcstr/" + filename[:-4] + ".smt2"
    f = open(output_name, "w")
    f.write("(set-logic HORN)\n\n(declare-fun Acc (String) Bool)\n\n")
    f.write(trans2smt('../benchmarks/' + filename))
    f.write("\n\n(check-sat)")
    f.close()
