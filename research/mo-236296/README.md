# Two-step bounds for the self-adjusting walk

Suppose the two jump laws have finite second moments, means $-\alpha$ and $\alpha$ with $\alpha>0$, and common variance $\sigma^2$. For the [registered walk](../../statements/mo-236296.lean), write $a_n=\mathbb E|X_n|$ and $b_n=\mathbb E X_n^2$. The [research supplement](Research.lean) proves that $a_n+a_{n+1}\ge\alpha$ and $b_{n+2}\le b_n+2\sigma^2$. Starting at zero, induction yields
$$
b_n\le n\sigma^2+(n\bmod 2)\alpha^2.
$$
Consequently $a_n\le(\alpha^2+\sigma^2)/\alpha$ whenever $\alpha^2[n\sigma^2+(n\bmod2)\alpha^2]\le(\alpha^2+\sigma^2)^2$. In particular this holds at time four for every such pair of laws, including those admitting outward jumps. The all-time proof for inward-supported jumps is archived separately as the [registered H1 solution](../../proofs/mo-236296.R1.H1.lean).

Compile <code>Research.lean</code> against the [registered parent reduction](../../reductions/mo-236296.R1.lean) using Lean 4.33.1. The principal results are <code>adjacent_moments</code>, <code>paired_drift</code>, <code>parity_second_moment</code>, <code>parity_window</code> and <code>time_four</code>.
