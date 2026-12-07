# The Snake and the Hunter on the 7 × 7 grid

**A394517(7) = 38 edges.** A corner opening lets the snake guarantee 38. The hunter can prevent a 39th edge after any of the 84 opening edges. The final path under optimal play therefore visits 39 of the 49 vertices. The published sequence gives 0, 3, 8, 15, 21 and 31 for sizes 1 through 6. [OEIS A394517](https://oeis.org/A394517) · [Original question by Bernardo Recamán Santos](https://mathoverflow.net/questions/244949) · [Peter Taylor's smaller-square calculations](https://gist.github.com/pjt33/946ffaa5db4f42fb8498e81826709944) · [Qi Wang's 6 × 7 proof](https://github.com/augustuswindsor/test-codex/tree/3052a06177566c2fccaa0679f8ffef7e9f4b864c/math/mo-244949/formal-6x7)

## 归档范围 · Scope

7×7 棋盘上，蛇能保证走出 38 条边，猎人能阻止第 39 条。下面两份策略证书覆盖上下界。Left to Solve 已登记的 `mo-244949` 要求证明 6×6 的值为 31。此目录归档 7×7 的独立计算。[官方题面](https://lefttosolve.com/p/mo-244949) · [中文证明](https://github.com/mohui666/math/blob/12c3789b87abaf5b8ef3715f42127edd6b11474a/preprints/zh/A394517Seven.pdf) · [English paper](https://github.com/mohui666/math/blob/12c3789b87abaf5b8ef3715f42127edd6b11474a/preprints/en/A394517Seven.pdf)

[A394517Seven.lean](A394517Seven.lean) contains six kernel-checked lemmas for the minimax bounds. The numerical value 38 is certified by replaying the two policies with native Lean and independently with C++17. To check the six lemmas on Windows, use the [pinned math project](https://github.com/mohui666/math/tree/12c3789b87abaf5b8ef3715f42127edd6b11474a) and run `py -3 -X utf8 scripts/check_proofs.py A394517Seven` from its root after setting up the locked dependencies described there. The policy check below runs directly from this directory.

## Reproduce the result

Run the following in PowerShell from this directory with Python 3 and elan installed. The Lean replay uses the standard library. Both certificates ship in the repository.

```powershell
elan toolchain install leanprover/lean4:v4.33.1
py -3 -X utf8 verify.py
```

On macOS or Linux, use `python3 verify.py`. To use a C++17 compiler, run `python3 verify.py --engine cpp`. Use `--engine both` to verify both certificates successively with each checker. On Windows, `cl` is available in a Visual Studio Developer Command Prompt.

| Certificate | Opening coverage | Distinct certificate positions below 24 edges | Recorded choices |
| --- | --- | ---: | ---: |
| Lower, force 38 | Corner edge (0,1) | 367,665 | 200,458 |
| Upper, prevent 39 | All 12 opening orbits | 3,602,080 | 2,631,326 |

Both implementations report these prefix counts. They exclude terminals, direct bounds, repeated states and the separately recomputed suffixes. File digests for the compressed certificates are in [SHA256SUMS](SHA256SUMS).

## How to audit a policy

Number the points 0 to 48 in row-major order. The snake chooses an edge and the hunter then moves. Each player may extend either end to an unused orthogonal neighbor. With an even number of edges it is the snake's turn to extend. For the lower bound, check one snake move and **every** hunter move. For the upper bound, check one hunter move and **every** snake move. Induction on the number of unused points proves the corresponding threshold statement.

The upper replay uses the eight symmetries of the square. Sorting each transformed opening's endpoints and taking the least pair gives these representatives of the 84 undirected edges.

```text
(0,1) (1,2) (1,8) (2,3) (2,9) (3,10)
(8,9) (9,10) (9,16) (10,17) (16,17) (17,24)
```

The (3,10), (10,17), and (17,24) orbits have four members each. Each of the other nine has eight.

A lower branch succeeds on reaching 38 edges and fails if it ends earlier. An upper branch fails on reaching 39. It succeeds at a terminal or when the current edge count plus the number of unused points reachable from either endpoint is less than 39. Every future extension is a path of currently unused points attached to a current endpoint, so the accessible region contains every point that could be added.

Each checker visits positions in depth-first order. It sorts the two endpoints, visits the smaller endpoint first, and lists neighbors in increasing vertex order. At a choice belonging to the certified player, a single ASCII digit selects the zero-based index among the legal moves. A forced move consumes no byte. At an opponent's turn the checker visits every move in order. At exactly 24 edges the checker solves the rest by exact threshold minimax, with at most 14 moves left to decide the lower target and 15 for the upper target. It accepts the suffix precisely when the computed threshold value has the required sign. No policy bytes are consumed inside a suffix. For each length it remembers the reachable free set and the unordered active endpoints up to the eight symmetries of the square. Cells that cannot be reached and ends that cannot move stay that way as play consumes free cells. Hence two positions with this same key and length have matching moves for the same player at every later turn. Every move increases length, so a reused state cannot be a still-active ancestor. A checker rejects an illegal choice, an unsuccessful branch, premature end of file, or trailing bytes.

[Replay.lean](Replay.lean) computes accessibility by bit propagation on the grid. [verify.cpp](verify.cpp) builds neighbors from coordinates and searches them with a queue. Both reconstruct opponent moves through the supplied prefixes and solve the suffixes independently. The computation runs as native code. The accompanying [Lean theorems](A394517Seven.lean) prove the threshold equivalence for the registered list-of-vertices minimax, persistence of the lower bound, the enclosure bound, and the equivalence of the two thresholds to the numerical value.

## Search without the certificates

[search.cpp](search.cpp) computes both thresholds directly. It keeps 128 MiB of cached results and compares complete position keys. Unreachable cells and blocked endpoints can be removed because future moves only occupy additional cells. If a reachable cell has at most one neighbor among the remaining cells and active endpoints, using that cell requires ending one of the extensions there. Each extension also alternates colors starting opposite its original endpoint. These two bounds can rule out a target before the next minimax step. The replay checkers use the reachable-region bound and otherwise follow legal game moves.

```sh
c++ -std=c++20 -O3 search.cpp -o search
./search 38
./search 39
```

The first search succeeds for (0,1). The second fails at all 12 representatives.
