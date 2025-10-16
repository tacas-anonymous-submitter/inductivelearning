class Graph:
    def __init__(self):
        self.edges = dict()

    def add_node(self, node):
        if node not in self.edges.keys():
            self.edges[node] = set()

    def add_edge(self, start_node, end_node):
        self.edges[start_node].add(end_node)

    def remove_edge(self, start_node, end_node):
        if end_node in self.edges[start_node]:
            self.edges[start_node].remove(end_node)

    def remove_node(self, node):
        if node not in self.get_nodes():
            return
        self.edges.pop(node)
        for other in self.get_nodes():
            self.remove_edge(other, node)

    def get_nodes(self):
        return self.edges.keys()

    def get_neighbors(self, node):
        return self.edges[node]


if __name__ == '__main__':
    g = Graph()
    g.add_node('A')
    g.add_node('B')
    g.add_node('C')
    g.add_edge('A', 'B')
    g.add_edge('B', 'A')
    g.add_edge('A', 'A')
    g.add_edge('B', 'C')
    print(g.get_nodes())
    print(g.get_neighbors('A'))
    print(g.get_neighbors('B'))
    print(g.get_neighbors('C'))

    g.remove_node('A')

    print(g.get_nodes())
    print(g.get_neighbors('B'))
    print(g.get_neighbors('C'))

    g.remove_node('X')