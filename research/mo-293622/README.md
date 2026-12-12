# Monochromatic cubes with prescribed minima

[Original question](https://mathoverflow.net/questions/293622) · [Left to Solve](https://lefttosolve.com/p/mo-293622) · [Reduction submitted upstream](https://github.com/lefttosolve2/open-math-agents/pull/265522)

The two four-block examples have different answers. The unrestricted infinite problem remains open.

* For every positive $n$, $\mathrm{Prop}(2,2,2,n)$ fails. A rigidity lemma on seven bits forces incompatible colors at the two endpoints of the first six bits. The two restrictions may use different subsets of the last block. They agree at both endpoints when the last bit is off.
* $\mathrm{Prop}(3,3,3,3)$ holds. A sum of five binary monomials works whenever the four lengths are at least $3,2,2,1$ respectively.

## The infinite question

[mo-293622.R1.lean](mo-293622.R1.lean) is the [exact upstream submission](https://github.com/lefttosolve2/open-math-agents/blob/bfe5f19fba8d1ccc845c9547af5397d6cfb90336/reductions/mo-293622.R1.lean). It reduces the problem to choosing faces under a common sequence of block size bounds (H1) and a finite linear alternative over the two-element field (H2). The selected incidence rows must have no odd subset summing to zero.

[BlockDifferences.lean](BlockDifferences.lean) imports Mathlib directly. It proves H2 and necessity of H1, so `BlockColor.Incidence.incidence_iff` identifies the remaining question exactly. It also gives an independent obstruction for colorings taking values in a finite abelian group. Uniform stabilization of finite tables and induction on the rank of iterated differences give a monochromatic cube whenever the one-coordinate difference relation is well-founded. Compactness then rules out any fixed sequence of local degree bounds on partial differences, even if those bounds grow without limit and the finite colorings vary with the prefix.

## Verification

The Windows audit checked 108 lemmas and theorems with Lean 4.33.1. In `BlockColor.Starter`, see `no_four`, `four_yes`, and `three_four_times`. The infinite obstruction is developed in `BlockColor.positive_requires_branch`, `no_budgets`, and `polynomial_obstruction`. The seven-bit lemma has a Lean resolution certificate with 5,121 steps. An [independent checker](https://github.com/mohui666/math/blob/main/computations/BlockDifferences/check.py) reconstructs the input clauses and replays the proof against the same Lean source.

[中文证明](https://github.com/mohui666/math/blob/main/preprints/zh/BlockDifferences.pdf) · [English proof](https://github.com/mohui666/math/blob/main/preprints/en/BlockDifferences.pdf) · [Related work by Liu](https://arxiv.org/abs/2012.13588)
