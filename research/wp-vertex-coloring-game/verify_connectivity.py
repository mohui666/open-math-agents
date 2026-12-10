"""Finite checks of the connectivity construction. The manuscript proves the general bound."""
from collections import deque
from itertools import combinations
from recompute import CASES

def expanded(k0, b0, k, b, copies):
    inner, fixed, _ = CASES[k0]
    core_b=10-k0
    graph=[set() for _ in range(b+k*copies)]
    def edge(i,j):
        graph[i].add(j); graph[j].add(i)
    def pinned(c,t): return b+c*copies+t
    for u,v in inner: edge(u,v)
    forbidden=[set(range(k0,k)) for _ in range(b0)]
    for u,v in fixed: forbidden[u].add(v-core_b)
    if b0>core_b:
        assert (k0,b0)==(3,8)
        edge(0,7);edge(2,7)
        forbidden[7].add(2)
    for v in range(b):
        for c in forbidden[v] if v<b0 else {0}:
            for t in range(copies): edge(v,pinned(c,t))
    for a in range(k):
        for c in range(a):
            for i in range(copies):
                for j in range(copies): edge(pinned(a,i),pinned(c,j))
    return graph

def radius_check(graph,drop):
    for root in range(len(graph)):
        if root in drop: continue
        seen={root};layer={root}
        for step in range(3):
            layer={v for u in layer for v in graph[u] if v not in drop and v not in seen}
            seen.update(layer)
        assert len(seen)==len(graph)-len(drop)

if __name__=='__main__':
    for k0,b0 in [(3,7),(3,8),(4,6)]:
        for k in (k0,k0+1):
            for b in (b0,b0+2):
                for m in (1,2,3):
                    g=expanded(k0,b0,k,b,m)
                    for h in range(m):
                        for drop in combinations(range(len(g)),h):
                            radius_check(g,set(drop))
    print('Verified every deletion of fewer than m vertices in all 36 sample graphs.')
