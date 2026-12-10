from functools import lru_cache
from itertools import combinations
from recompute import CASES
def solve(b,adj,lists,BobFirst):
    @lru_cache(None)
    def visit(lsts,alice):
        if 0 in lsts:return False
        if all(x<0 for x in lsts):return True
        for i,m in enumerate(lsts):
            if m<0:continue
            while m:
                c=m&-m
                m^=c
                t=tuple(-1 if i==j else x&~c if j in adj[i] and x>=0 else x for j,x in enumerate(lsts))
                if visit(t,not alice)==alice: return alice
        return not alice
    return visit(tuple(lists),not BobFirst)

def trial(neighbors,allowed):
    k=3
    edges=CASES[k][0]
    b=8
    adj=[set() for _ in range(b)]
    for i,j in edges+[(7,i) for i in neighbors]:
        adj[i].add(j);adj[j].add(i)
    old=[3,3,3,2,3,3,4,allowed]
    new=[x|8 if i not in adj[6] else x for i,x in enumerate(old)]
    new[6]=-1
    return solve(b,adj,old,True),solve(b,adj,new,False)

if __name__=='__main__':
    for n in range(8):
        for nb in combinations(range(7),n):
            for allowed in range(1,8):
                if trial(nb,allowed)==(True,False):
                    print(nb,allowed,flush=True)
                    raise SystemExit
