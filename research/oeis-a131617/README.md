# Decimal fives in powers of three

OEIS A131617 asks whether 91 is the largest exponent for which the decimal expansion of a power of three has no five. The results here cover infinite families. The unrestricted conjecture remains open. [OEIS](https://oeis.org/A131617) · [Official problem](https://lefttosolve.com/p/oeis-a131617)

For every natural number $k=a10^i+b10^j>91$ with $0\le a,b\le9$, the decimal expansion of $3^k$ contains a five. The positions $i,j$ are unrestricted. The same conclusion holds for $k=r+b10^j>91$ with $0\le r\le91$ and $1\le b\le9$. The Lean declarations are `two_digits` and `small_remainder`, in the namespace `A131617SparseExponents`.

Two additional theorems permit arbitrary higher multiplier digits. A limitation also has a proof. For every width $w\ge1$ and every $m\ge67$ with $m+1\ge w$, some multiplier $u<10^w$ ending in one gives a block equal to 2 modulo $10^w$ starting at position $m+1$ of $3^{u10^m}$. Thus a five may fall outside any prescribed window. For $668\cdot10^{82}$ the first five in the moving block occurs at offset 77.

Stripping the leading exponent digit gives a separate conditional reduction. If $k=r+a10^j$ with $j\ge2$, all of the lowest $j+1$ places of $3^r$ survive in $3^k$. The small remainders $r\le91$ are covered above. It remains to prove propagation when $r>91$, the smaller power contains a five, and every one of its fives is above those inherited places. [Official leading-digit reduction](https://github.com/lefttosolve2/open-math-agents/pull/220695)

## Reproduce

Run the following in this directory on Windows for the independent integer checks.

```powershell
py -3 -X utf8 verify.py
```

The independent replay checks 389,483 ordered parameter sets above 91 in the bounded two-term range and 54,315 in the small-offset range. It uses binary modular powering. The Lean proof checks finite predicates in the kernel and derives the statements for all positions.

For the Lean build, use the matching `mohui666/math` checkout with its locked Lean 4.33.1 toolchain. Follow its setup instructions, then run the following at its root.

```powershell
py -3 -X utf8 scripts/check_proofs.py A131617SparseExponents
```

[Lean file](A131617SparseExponents.lean) · [中文证明](https://github.com/mohui666/math/blob/main/preprints/zh/A131617SparseExponents.pdf) · [English proof](https://github.com/mohui666/math/blob/main/preprints/en/A131617SparseExponents.pdf)
