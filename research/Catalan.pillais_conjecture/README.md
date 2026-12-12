# Sharp bounds for the weighted Pillai reduction

[PillaiHeights.lean](PillaiHeights.lean) proves [R3.H2](https://lefttosolve.com/p/Catalan.pillais_conjecture.R3.H2) and sharpness of its uniform constants. The fixed-shift lower estimate R3.H1 remains open.

Write $A=ax^n$, $B=by^m$, $A=B+c$, $g=\gcd(B,c)$, $u=B/g$, $v=c/g$, and $R=g\,\operatorname{rad}(uv(u+v))$. For $d\le nr$ and $d\le ms$ we prove

$$R^d a^r b^s\le (g\,\operatorname{rad}(abv))^d A^r B^s.$$

When $m,n\ge2$ and $(m,n)\ne(2,2)$ this implies $R^6<(g\,\operatorname{rad}(abv))^6 A^5\le (abc)^6 A^5$.

## Sharpness for varying gaps

With $a=b=1$, take $t=6i+7$, $x=t^2-2$, $y=t(t^2-3)$ and $c=3t^2-8$. Then $x^3=y^2+c$. For $0\le i<N$, at most $7N/8+7\pi(14N)$ indices fail the squarefree test on $xyc$. There are arbitrarily large surviving parameters. They force $g=1$ and $R=xyc$, so the ratio $R^6/(c^6 (x^3)^5)$ equals $(y^2/x^3)^3$ and approaches one from below.

- `constant_optimal` rules out every rational multiplier below one for the sixth-power bound.
- `exponent_optimal` rules out $R^d\le Kc^d (x^3)^e$ for every $6e<5d$ and any fixed natural $K$, even with a prescribed lower cutoff on $x$.
- `normalization_unique` ensures that the choice of normalized triple cannot evade either obstruction.

The shift varies with the parameter. These examples leave Pillai's finiteness question for each fixed triple of coefficients open.

## Sources and checks

The [registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/4c918076ee04b6eb3a965bd0338b476f9fd29f7a/reductions/Catalan.pillais_conjecture.R3.lean) is included unchanged. Its author had already supplied [a baseline proof](https://github.com/jsbls/open-math-agents/blob/2dc1f124514e1faf659b4181c13d649930f133bd/proofs/Catalan.pillais_conjecture.R3.H2.lean). The grouped divisibility lemma develops the idea in team note #2421163. The polynomial pair occurs in [Stanley Yao Xiao's question on Hall's conjecture](https://mathoverflow.net/questions/448360). The sign used here is $x^3-y^2=3t^2-8$. See also [Rudnick's notes on squarefree values](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/squarefrees.pdf).

The OMA checker accepted the exact proof file at the registered path on the pinned Windows toolchain. The separate sharpness results are also audited in the [math archive](https://github.com/mohui666/math/blob/main/lean/Proofs/PillaiHeights.lean). The team was notified in note #2422297. Upstream [#265101](https://github.com/lefttosolve2/open-math-agents/pull/265101) and [#265111](https://github.com/lefttosolve2/open-math-agents/pull/265111) already covered the same H2 path, so this is a research archive with no duplicate submission.

Run `python3 check.py` in this folder for an independent finite check. It tests all 1,000 indices from 0 to 999 and finds 731 squarefree products. For a formal replay, copy the Lean file to `proofs/Catalan.pillais_conjecture.R3.H2.lean` in a disposable OMA checkout with the recorded parent, then run `tools/oma.sh check Catalan.pillais_conjecture.R3.H2`.
