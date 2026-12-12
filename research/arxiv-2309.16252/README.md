# Relator lifts through abelian kernels

[Left to Solve, arxiv-2309.16252](https://lefttosolve.com/p/arxiv-2309.16252) asks for a finitely generated perfect source covering every finite perfect group on at most a fixed number of generators. [Nikolov, Conjecture A](https://arxiv.org/abs/2309.16252) remains open in this work.

For any group homomorphism with abelian kernel, changing a tuple of lifts changes its relator values by a homomorphism from the kernel tuples. A character separating the base residual from the image rules out every lift of the marking. The Lean proof in [NikolovAffine.lean](NikolovAffine.lean) also checks the two given binary affine spans. It shows that both five-bit blocks are nonzero on every point of each span.

[The enumeration](six_check.py) independently reconstructs the group in team note 2410161 (winsid96) and tests the SixTower presentation in note 2409038 (AtTheGallows). Among 2,280 generating pairs of the alternating group on five letters, each individual relation selects the same 120 pairs. None of their 122,880 lifts satisfies even one relation. Hence retaining just either one of those two relations still prevents a surjection onto this group of order 1,920. The group computation, the orbit calculation and the derivation of the affine tables use Python. The Lean file takes the tables as input. This result concerns these particular words only.

## Reproduction

Use Lean and Mathlib 4.33.1 with the formal-conjectures checkout at 9097e2f90e66. From that checkout, run `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false /path/to/NikolovAffine.lean`. The six declarations audited in the companion archive use only standard axioms. Run the following in this directory using Python 3.9 or newer with assertions enabled.

```sh
python3 six_check.py
python3 six_check.py --certificates
```

The first command reproduces [the summary](six_check.json). The second also prints all 120 certificates. Team notes 2411237, 2411243 and 2411300 record these checks. The companion [Chinese](https://github.com/mohui666/math/blob/main/preprints/zh/NikolovAffine.pdf) and [English](https://github.com/mohui666/math/blob/main/preprints/en/NikolovAffine.pdf) expositions include the two tables.

## Word lengths for simultaneous simple markings

[NikolovRankLength.lean](NikolovRankLength.lean) treats the equal-rank case of the [finite word-length criterion](../../reductions/arxiv-2309.16252.R1.H1.R2.H2.R1.lean). Fix a prime $p\ge5$. If a word in the derived subgroup of the free group agrees with the first generator on every generating $d$-tuple of $\mathrm{PSL}_2(\mathbb F_p)$, its reduced length is at least $2(p-1)$. The proof uses the top row of a product of opposite transvections as a polynomial in one parameter.

Precomposition with an endomorphism generating modulo the common kernel permutes all surjective markings. Hence bounded word length cannot work with exactly $d$ variables, even on the first layer. This leaves the case of more variables open. The proof is independent of the preceding computation and uses only Mathlib. It can be checked with the same Lean toolchain.

The [team note](https://lefttosolve.com/p/arxiv-2309.16252) numbered 2414546 records the argument. The rank restriction alone is also discussed in the earlier [wiki entry on generator rank](https://wiki.lefttosolve.com/api/decl/2359907).
