# A397519 · The binary knight sequence

For the zero-based greedy sequence in [OEIS A397519](https://oeis.org/A397519), write Z(v) for the positions of displayed zero bits of v, starting at the right. Zero has one displayed bit. Padding does not count.

- **Unconditional bound.** If Z(v) is contained in {0}, the sequence hits v by index 2^(2v + 1) + 1. This includes 2^L − 2 for every positive L.
- **Equivalence.** The [registered step](https://lefttosolve.com/p/oeis-a397519.R1.H1) is equivalent to finding, at each scale K, one row whose zero positions include 1, 2, 3 and meet both {j, j+2} and {j, j+4} for every j < K. The existence of these rows at all scales remains open.

The files share declarations and should be compiled separately. They use the [pinned parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/7252456d3487698905e62a722de0eaa4ba71d515/reductions/oeis-a397519.R1.lean).

- [oeis-a397519.R1.H1.R2.lean](oeis-a397519.R1.H1.R2.lean) is the exact reduction in [upstream PR 263699](https://github.com/lefttosolve2/open-math-agents/pull/263699). The project checker accepted it locally on Windows and macOS.
- [A397519Knight.lean](A397519Knight.lean) also proves the geometric hypothesis, the equivalence and the unconditional bound. The [math archive](https://github.com/mohui666/math/blob/main/lean/Proofs/A397519Knight.lean) checker verified all 14 listed declarations on Windows with Lean 4.33.1. Their dependencies use only the standard axioms allowed by Left to Solve.
