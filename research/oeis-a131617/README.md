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

## Up to five nonzero positions

Every $k>91$ with at most five nonzero decimal digits yields a power of three containing a five. The three-term stable-block theorem, its finite reduction and the digit-inheritance identity are in [A131617ThreeDigits.lean](A131617ThreeDigits.lean). The remaining bounded three-term assertions are certified by [two independent integer programs](three-digits). Their partitions have 10,776,636 and 9,327,996 terminal cases. The four-term [GMP replay](four-digits/verify.cpp) checks 977,713,722 terminal cases after treating all unbounded gaps by the stable-block and inheritance lemmas. [Proof and instructions](https://github.com/mohui666/math/tree/main/computations/A131617FourDigits) · [中文证明](https://github.com/mohui666/math/blob/main/preprints/zh/A131617ThreeDigits.pdf) · [English proof](https://github.com/mohui666/math/blob/main/preprints/en/A131617ThreeDigits.pdf)

The five-position tree checked 116,259,706,692 finite terminal cases. The two independent normalization programs agree on all 92 small-remainder cutoffs. [Five-position programs and counts](five-digits)

## Long suffixes without five

For every positive $v$ there is an exponent $10^{5v+3}\le k<10^{7v+4}$ for which the lowest $10v+5$ decimal places of $3^k$ have no five. In particular, arbitrarily large exponents evade any suffix test that inspects their own decimal length plus a fixed constant. A further pentagon packing argument gives 40v+3 five-free places at an exponent between 10^(20v+2) and 10^(27v+2). Windows Lean verifies both constructions. [A131617DeepSuffix.lean](A131617DeepSuffix.lean) · [中文证明](https://github.com/mohui666/math/blob/main/preprints/zh/A131617DeepSuffix.pdf) · [English proof](https://github.com/mohui666/math/blob/main/preprints/en/A131617DeepSuffix.pdf)

## Counting all exceptional exponents in any interval

For an interval of $N$ consecutive nonnegative exponents, the number for which $3^k$ has no decimal five is at most $C N^\beta$, where $C$ is absolute, $\alpha=\log_{10}9$, $\rho=1+\log_{10}(127/50)$ and $\beta=\rho/(\rho+2-2\alpha)=0.9388411395\ldots$. In particular every sufficiently long such interval contains a run of at least a constant times $N^{1-\beta}$ consecutive exponents whose powers all contain five.

[Six arithmetic lemmas](A131617DecimalLift.lean) establish the decimal block map, its bijection and slope multiplicities. The [exact rational computation](counting/fourier_bound.py) bounds the one-digit Fourier mask. The remaining counting argument is given in the [Chinese manuscript](https://github.com/mohui666/math/blob/main/preprints/zh/A131617DecimalLift.pdf) and [English manuscript](https://github.com/mohui666/math/blob/main/preprints/en/A131617DecimalLift.pdf). Individual exceptions above 91 are still open.

## Repeated exponent digits and signed positions

Every exponent above 91 made up of at most three constant-digit runs gives a power of three containing five. Multiplication by nine writes the exponent numerator as at most four signed decimal terms. The [signed integer verifier](signed-exponents/verify.cpp) covers every placement of four terms in either $k$ or $9k$ by stable blocks and exact branching. The two bounded parts have 11,424,649,122 and 6,258,254,346 terminals, respectively.

The [Lean module](A131617SignedExponents.lean) proves that independently repeating every digit of any positive integer at least 28 times guarantees a five in the resulting power of three. All nine listed declarations passed the Windows axiom audit. [Replay instructions](https://github.com/mohui666/math/tree/main/computations/A131617SignedExponents) · [English proof](https://github.com/mohui666/math/blob/main/preprints/en/A131617SignedExponents.pdf) · [中文证明](https://github.com/mohui666/math/blob/main/preprints/zh/A131617SignedExponents.pdf)

## Deep digit frequencies

For any interval of $N$ exponents put $U=\lfloor\log_{10}(N)\log_2(\ln N)/32\rfloor$. At positions $U$ through $2U-1$, any fixed collection of distinct digits of $3^k$ is asymptotically independent and uniform as $k$ ranges over the interval. The five-count in this block has a standard normal limit after centering by $U/10$ and scaling by $\sqrt{9U/100}$. For each fixed positive integer $s$ at most $O_s(N/U^s)$ exponents have fewer than $U/20$ fives in the block.

The [four Lean lemmas](A131617DigitFrequency.lean) prove the arithmetic of repeated differences, including their unit slope on decimal progressions. The [English](https://github.com/mohui666/math/blob/main/preprints/en/A131617DigitFrequency.pdf) and [Chinese](https://github.com/mohui666/math/blob/main/preprints/zh/A131617DigitFrequency.pdf) manuscripts prove the exponential sum, joint digit law and central limit theorem.

## Consecutive exponents through one trillion

Independent macOS and Windows scans agreed on the complete rightmost-five histogram in all 500 intervals from 50,000,000,001 through 1,000,000,000,000. The greatest zero-based position in this extension is 264, attained exactly once at exponent 168,359,171,324. [Source and report](interval-certificates) · [500 kernel-checked witnesses](A131617IntervalCertificates.lean) · [English proof](https://github.com/mohui666/math/blob/main/preprints/en/A131617IntervalCertificates.pdf) · [中文证明](https://github.com/mohui666/math/blob/main/preprints/zh/A131617IntervalCertificates.pdf)

The [standalone proof of the small-remainder step](pending-step/oeis-a131617.R2.H1.lean) compiled on Windows against the exact parent proposed in [official PR 220695](https://github.com/lefttosolve2/open-math-agents/pull/220695). The audit reported only propext, Classical.choice and Quot.sound for OMA.solution. The parent's merge into official main is the prerequisite for filing that child.

## Leading digits conditional on low places omitting five

For any interval of $N$ exponents, conditioning on the absence of five in places 4 through $m+3$ of $3^k$ preserves the limiting Benford distribution of its significand, uniformly for $10^m\le N^{7/5}$. The exceptional count in any such interval is $O(N^{0.934526})$. The proof combines the exponent Fourier transform with an exact weighted transfer estimate and Matveev's theorem.

In any interval of $N$ remainders, all but $O(N^{0.934526})$ satisfy the leading-digit propagation property for every choice and position of the leading digit. The paper also proves a growing number of fives after a one-percent fraction of the low exponent digits and every higher digit are changed. [Seven Lean lemmas](A131617LeadingTrailing.lean) establish the rectangular block permutation and the digit energies. The [transfer certificate](counting/transfer_bound.py) checks every inequality with integers and rational arithmetic. [English paper](https://github.com/mohui666/math/blob/main/preprints/en/A131617LeadingTrailing.pdf) · [中文证明](https://github.com/mohui666/math/blob/main/preprints/zh/A131617LeadingTrailing.pdf)

## Leading digits at arbitrary positions and periodic exponent suffixes

For $k>91$, removing the leading digit of any possible counterexample must leave a remainder above 5,000,000,000. The first hundred million remainders were checked by two exact implementations. The 360-place implementation checked another 35,384,819,814 extensions on Windows, and the two succeeding ranges on Windows and macOS added 70,769,135,205 and 70,767,809,406. Across five billion remainders the total is 181,345,475,781 finite extensions. If a higher position preserves an existing five, the proof covers it for every gap length.

Periodic decimal blocks of value up to 99,999,999 give a five for all padding widths and repetition counts. When the block is not entirely nines, 30 repetitions at the low end allow every higher prefix. All exponents with at most four constant-digit runs also give a five. The four-run certificate has 181,454,697 terminals. [Eight Lean lemmas](A131617PeriodicBlocks.lean) · [Exact finite programs and data](periodic-blocks) · [English paper](https://github.com/mohui666/math/blob/main/preprints/en/A131617PeriodicBlocks.pdf) · [中文证明](https://github.com/mohui666/math/blob/main/preprints/zh/A131617PeriodicBlocks.pdf)
