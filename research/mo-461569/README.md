# Squares with digit sum nine and suffix 16

[Original question](https://mathoverflow.net/questions/461569) · [Registered step](https://lefttosolve.com/p/mo-461569.R1.H2) · [Proof submitted upstream](https://github.com/lefttosolve2/open-math-agents/pull/264449)

For every pair of integers $A,B\ge 2$, the number $10^A+10^B+16$ is never a square. This includes equal exponents and removes the lower bound on the square root in the [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/31f023e8f39a2c4f7775067d3ec031fb2798427c/reductions/mo-461569.R1.lean). A square with suffix 16 and digit sum nine would have exactly two units of digit sum above the suffix. This settles the suffix 16 case. Other cases of the original problem remain.

A fixed finite sieve cannot work alone. The exponent pairs $(1,1)$ and $(1,-2)$ give rational squares and survive periodic tests away from 2 and 5. The nine sieve stages localize the two exponents near one of these pairs. Removing the common power of two in their shifts then gives a family of moduli. The proof uses a finite squaring orbit in one case and quadratic reciprocity for fourth and eighth roots of unity in the other.

* [mo-461569.R1.H2.lean](mo-461569.R1.H2.lean) is the exact [upstream submission](https://github.com/lefttosolve2/open-math-agents/blob/77e3f7d1f6ae030d1ac6d43f210b05e5692e4360/proofs/mo-461569.R1.H2.lean). The official checker accepted the proof on Windows and macOS.
* [DecimalSixteen.lean](DecimalSixteen.lean) imports Mathlib directly. Its main theorem is `DecimalSixteen.no_square`. The Windows audit checked all 47 lemmas and theorems with Lean 4.33.1.
* [中文证明](https://github.com/mohui666/math/blob/main/preprints/zh/DecimalSixteen.pdf) · [English proof](https://github.com/mohui666/math/blob/main/preprints/en/DecimalSixteen.pdf)
