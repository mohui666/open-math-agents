"""Independent exhaustive retrograde search on the two graphs from Antamansid's notes."""
from functools import cache
from collections import Counter
import json
from pathlib import Path

CASES = {
    3: ([(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,5),(3,6),(4,6),(5,6)],
        [(0,9),(1,9),(2,9),(3,7),(3,9),(4,9),(5,9),(6,7),(6,8)], 6),
    4: ([(0,3),(0,4),(0,5),(1,5),(3,4),(3,5),(4,5)],
        [(0,7),(0,8),(0,9),(1,6),(1,7),(2,6),(2,7),(2,8),(3,6),(3,9),(4,6),(4,8),(5,6),(5,7)], 0)
}

def search(base_k, extra_old=0, extra_blank=0, augmented=False):
    b = 10-base_k
    internal, fixed, fresh_vertex = CASES[base_k]
    k=base_k+extra_old
    assert not augmented or base_k == 3
    n=10+extra_old+extra_blank+int(augmented)
    edges = internal + fixed + [(i,10+j) for i in range(b) for j in range(extra_old)]
    if augmented:
        w=10+extra_old
        edges += [(0,w),(2,w),(9,w)] + [(w,10+j) for j in range(extra_old)]
    nb = [set() for _ in range(n)]
    for u,v in edges:
        nb[u].add(v)
        nb[v].add(u)
    s = (-1,)*b + tuple(range(k)) + (-1,)*(extra_blank+int(augmented))
    assert len(s)==n and 5<=s.count(-1) and set(range(k))<=set(s)
    assert all(s[i]<0 or s[i]!=s[j] for i,j in edges)
    assert any(y in nb[x] and y not in nb[z] and x not in nb[z]
               for x in range(n) for y in range(n) for z in range(n))
    t = s[:fresh_vertex]+(k,)+s[fresh_vertex+1:]
    def solve(root,palette,turn):
        counts=Counter()
        @cache
        def val(pos,alice):
            counts['states']+=1
            if -1 not in pos: return True
            moves=[]
            for i,c in enumerate(pos):
                if c!=-1:continue
                avail=set(range(palette))-{pos[j] for j in nb[i]}
                if not avail:
                    counts['blocked']+=1
                    return False
                moves.extend((i,c) for c in sorted(avail))
            kids=[val(pos[:i]+(c,)+pos[i+1:],not alice) for i,c in moves]
            return any(kids) if alice else all(kids)
        w=val(root,turn)
        return w,dict(counts)
    return dict(base_k=base_k,augmented=augmented,k=k,blanks=s.count(-1),old=solve(s,k,False),fresh=solve(t,k+1,True))

if __name__ == '__main__':
    data=[search(k,j,0) for k in CASES for j in range(3)]
    data += [search(k,0,2) for k in CASES]
    data += [search(3,j,0,True) for j in range(3)]
    data += [search(3,0,2,True)]
    print(json.dumps(data,indent=2))
    assert all(row['old'][0] and not row['fresh'][0] for row in data)
