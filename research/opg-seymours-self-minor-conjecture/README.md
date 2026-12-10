# Extending a self-minor across an attachment

Let the vertices of a simple graph $K$ be partitioned as $V\sqcup W$. Fix a self-minor model $(B_v)_{v\in V}$ of the induced graph on $V$. Retain every old branch $B_v$ and give each new vertex $w\in W$ the singleton branch $\{w\}$. This prescribed family is a self-minor model of $K$ precisely when every crossing edge $vw$ has a representative $xw$ with $x\in B_v$. The two endpoints of an edge inside $W$ represent their own edge. Connectivity, disjointness and edges inside $V$ are inherited from the old model. Under the crossing-edge criterion a proper old model extends to a proper model of $K$. A convenient sufficient condition is that every old endpoint $v$ of a crossing edge belongs to its own branch.

For example, on the one-way infinite path with vertices $0,1,2,\ldots$, choose $B_0=\{0,1\}$ and $B_i=\{i+1\}$ for $i\ge1$. This contracts the initial edge. Arbitrary new vertices and edges may be attached through $0$ because $0\in B_0$. The result is a conditional extension criterion for a given model; the conjecture for every countably infinite graph remains open.

[Lean source](Attachment.lean) · [Registered statement](../../statements/opg-seymours-self-minor-conjecture.lean) · [Open Problem Garden](https://www.openproblemgarden.org/op/seymours_self_minor_conjecture)
