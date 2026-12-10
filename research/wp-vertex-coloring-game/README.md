# Fresh-color moves in partially colored graphs

The registered step asks if Alice must still win after Bob places a fresh color on a blank vertex of an Alice-winning Bob-turn position. The game on the original empty board remains open. [Registered step](../../reductions/wp-vertex-coloring-game.R1.H2.R2.lean)

## Original certificates by Antamansid

Antamansid reported two counterexamples on ten vertices. The original certificate for three old colors and seven vacancies is preserved in [AntamansidThree.lean](AntamansidThree.lean), SHA-256 <code>f7da5975f404809fb151b7719657b8135e5ebfa21ef603998ed0bcbd524635d5</code>. The four-color, six-vacancy certificate uses [GameDecision.lean](GameDecision.lean) and [AntamansidFour.lean](AntamansidFour.lean). The desk notes are 2206173, 2206175, 2206178, 2206182 and 2206184. The three-color file contains its own copy of the finite evaluator and can be checked on its own. [Original report by Antamansid](https://github.com/lefttosolve2/open-math-agents/issues/244564) · [Desk record and notes](https://lefttosolve.com/p/wp-vertex-coloring-game.R1.H2.R2.H2)

## Extensions

Starting from Antamansid's three-color graph, add one blank vertex 10 with neighbors 0, 2 and 9. The resulting eleven-vertex position has eight vacancies. Alice wins the original Bob-turn position. After Bob uses fresh color 3 on vertex 6, Alice loses. The [explicit Lean strategy](EightBlankStrategy.lean) proves both outcomes directly against the registered <code>AliceWinsFrom</code> predicate. Its 216 original-position and 58 fresh-position strategy nodes reuse previously proved child positions. The theorem also checks proper coloring, the use of every original color, the eight vacancies, and failure of complete multipartiteness. The [independent minimax replay](recompute.py) returns the same outcomes.

The seven- and eight-vacancy witnesses give reversals with every number of vacancies at least seven and every original palette size at least three. The six-vacancy witness works for all original palette sizes at least four. To increase the palette, add one precolored vertex per new old color and make it adjacent to all original blanks. Its color can never appear on those blanks, so their legal game tree is unchanged. To add two vacancies, add a pair of isolated blank vertices. Whenever the opponent uses one, the player with the winning strategy immediately colors its partner and resumes the original strategy.

These examples can have arbitrarily high vertex connectivity and diameter at most three. For a specified connectivity $m$, make $m$ independent fixed copies of each old color and join different fixed color classes completely. Join each original blank to all copies of each of its forbidden colors. Join each added waiting vertex only to the fixed color-zero class. It retains an available color and cannot affect another blank. Every original blank forbids at least one fixed color in each base example. Deleting fewer than $m$ vertices therefore leaves a connected fixed graph adjacent to every surviving blank. Between any two blanks there is a path of at most three edges. The three original vertices witnessing failure of complete multipartiteness keep their mutual adjacencies. The parameter and connectivity arguments here are mathematical deductions from the finite certificates.

There is also a sufficient condition for Alice to retain her win. For a remaining blank $x$, form a bipartite graph between its originally legal colors and its original blank neighbors other than Bob's chosen vertex. A color is adjacent to a neighbor when it was legal at that neighbor. If at most one remaining blank admits a matching covering its entire color list, Alice retains her win after Bob's fresh move. A later blocked vertex requires a distinct such neighbor for each originally legal color, so Alice can preempt the only possible blocked vertex on her first move. [Lean matching criterion](OneException.lean)

## Replay

The independent Python evaluator uses the original and extended edge lists and reports the value of every tested position. In this table the values count distinct game states, including terminal positions.

| Original colors | Vacancies | States before fresh move | States afterwards |
| ---: | ---: | ---: | ---: |
| 3 | 7 | 348 | 244 |
| 4 | 6 | 176 | 186 |
| 3 | 8 | 716 | 706 |

Run <code>python3 recompute.py</code> from this directory to reproduce [all twelve finite checks](independent.json). The [search for the eight-vacancy witness](eight.py) uses minimax on color lists. For Lean use the registry's pinned toolchain, the registered statement, its base reduction and its R1.H2.R2 module. Build <code>GameDecision.lean</code> before <code>AntamansidFour.lean</code>.

The [connectivity verifier](verify_connectivity.py) independently checks all vertex deletions of size below $m$ for 36 examples with $m=1,2,3$. In each test it checks all surviving vertex pairs are at distance at most three. Run <code>python3 verify_connectivity.py</code> from this directory.

[ResilientCore.lean](ResilientCore.lean) proves the short-walk lemma used in the connectivity construction. When all fixed classes have at least $m$ vertices and every blank touches a full fixed class, every two surviving vertices have a walk of length at most three after deleting fewer than $m$ vertices, under the stated complete adjacency between distinct fixed classes.

[PairedWaiting.lean](PairedWaiting.lean) formalizes a shared pool of waiting moves: either player may spend one wait in place of a move on the original graph. Two additional waits preserve the outcome for either player, even when other waits are already available. When the ordinary-move budget is at least the number of original vacancies, <code>SharedWaiting.even_wait</code> identifies the game with $2m$ waits with the registered <code>AliceWinsFrom</code> predicate on the original graph. It imports Antamansid's [verified finite evaluator](GameDecision.lean) to establish the zero-wait case. The correspondence between available waits and the pair of added graph vertices is the strategy argument above.

Run <code>python3 strategy.py</code> to regenerate the 274-node Lean certificate from the edge lists. Its SHA-256 digest is <code>d1e68792a359ccffab30f74534deb3ee1805c90cb5fc5de08845fa209519f1a5</code>. Compile it against the registered statement with Lean 4.33.1.
