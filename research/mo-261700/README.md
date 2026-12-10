# Exact optimizer among all rectangular corner notches

Let the original rectangle have width W and height H and the removed top-right notch have width cW and height dH, with 0<c,d<1. Write u=cd, v=(1-c)(1-d), k=v/u. Conditioning on two endpoints in opposite outer arms gives the escape probability q=2uv Q(k)/(1-u)^2, where Q is the tail probability for the ratio of two independent products of two independent uniform [0,1] variables:

- For 0<k≤1, Q(k)=1−k(2−log k)/4.
- For k≥1, Q(k)=(2+log k)/(4k).

Indeed the product has distribution F(z)=z(1−log z) and density −log z. For k≤1 integrate F(kz)(−log z) on (0,1) and subtract from one. For k≥1 interchange the two products. The score is 2π WH/(W+H)^2 · u² kQ(k)/(1−u).

The coefficient WH/(W+H)^2 is maximal exactly when W=H. The function kQ(k) is strictly increasing. Its derivative is 1−k(3−2log k)/4 on (0,1], which is at least 1/4 since k(3−2log k) increases there. For k≥1 its derivative is 1/(4k). At fixed u=cd the quantity v is maximal exactly at c=d=√u by AM–GM. Thus every global maximizer has both a square outer boundary and a square notch. The original MathOverflow discussion had already evaluated symmetric L shapes and located their maximum numerically near arm width 2/7; this argument covers the full three-parameter family.

Set x=(1−c)/c on the symmetric family. Its score is
P(x)=(π/2)x Q(x²)/((1+x)²(2+x)).
It has a unique maximizer. In the coordinate t=log x, the factor x/((1+x)²(2+x)) is strictly log-concave, since log(a+exp(t)) has positive second derivative for a>0. The remaining factor Q(exp(2t)) is log-concave as well. For t≤0 it is the positive function 1−(1−t)exp(2t)/2 with nonpositive second derivative 2t exp(2t). For t≥0 its logarithm is log(1+t)−2t−log 2; the logarithmic derivatives agree at zero. The score tends to zero at both ends, giving uniqueness.

For x<1 the logarithmic slope with respect to t equals
1−2x/(1+x)−x/(2+x)−x²(1−2log x)/(2−x²(1−log x)).
It has opposite signs at the rational endpoints 0.39762480870 and 0.39762480872. The accompanying exact-rational check uses the atanh series for log and Machin's formula for π, and bounds the maximum score between 0.1130961572 and 0.1130961573. The notch takes about 0.715499606 of each outer side. Equality cases differ only by similarities, reflection and choice of corner. This is an analytic proof with a rational verifier for the decimal enclosure. The Lean reduction for general Jordan regions is separate.

The rational interval can be replayed with <code>python3 lshape_optimum.py</code>. For the general Jordan case, the [Lean reduction](../../reductions/mo-261700.R1.H2.R1.lean) proves convergence of invisible-pair mass along decreasing compact sets. It leaves two hypotheses, the rational-polygon bound and perimeter-preserving rational outer approximation. [Original symmetric-family calculation](https://mathoverflow.net/questions/261700/shape-that-balances-isoperimetric-ratio-with-invisibility)

## A bound before computing the escape probability

The two outer arms have areas $WHc(1-d)$ and $WHd(1-c)$. Only ordered pairs in opposite arms can escape. Write $s=\sqrt{cd}$. Using $(1-c)(1-d)\le(1-s)^2$ and $4WH\le(W+H)^2$ therefore bounds the score by
$$
\frac{\pi}{2}\frac{s^2(1-s)}{1+s}\le\frac{\pi}{2}\left(\frac{\sqrt5-1}{2}\right)^5<0.142.
$$
The derivative of the rational factor is $2s(1-s-s^2)/(1+s)^2$. For three equal squares in an L-shape, the two arms account for $2/9$ of all ordered pairs and the conditional escape probability is $Q(1)=1/2$. This gives invisibility $1/9$ and score $\pi/48$.
