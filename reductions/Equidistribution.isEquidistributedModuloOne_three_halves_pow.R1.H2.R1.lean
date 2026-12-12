import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1

/-!
# Two adjacent blocks of bits in powers of three

For y_m = 3^(m+1)/2^m, U and V are the k bits just before and just after
the binary point. Sample m uniformly in [0,N). The two open hypotheses
bound k log 2 - H(U) and I(U;V), respectively, by o(k), taking large N
first. The second bound is needed only at arbitrarily large scales.

The dyadic pairing of @kjeisy (#689959) and @BigBastid (#822226) concerned
varying frequencies. Here the frequency stays fixed and the integer part
varies conditionally on the fractional block. Pairing now gives a sharp
exponential moment. A finite relative entropy inequality then controls the
actual orbit average, without independence or a limit interchange.
-/

namespace OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H2_R1

open Filter Finset
open scoped Topology

/-- A sign change at a power of two gives every higher power as a period. -/
lemma period {A : Type} [AddCommGroup A] (f : ℕ → A) (j : ℕ)
    (flip : ∀ u, f (u+2^j) = - f u) (k : ℕ) (h : j < k) (u : ℕ) :
    f (u+2^k) = f u := by
  induction k, h using Nat.le_induction generalizing u with
  | base => rw [pow_succ, mul_two, ← add_assoc, flip, flip, neg_neg]
  | succ k _ ih => rw [pow_succ, mul_two, ← add_assoc, ih, ih]

lemma two_terms (x t y : ℝ) (hy : |y| ≤ 1) :
    Real.exp (x+t*y-t^2/2) + Real.exp (x-t*y-t^2/2) ≤ 2*Real.exp x := by
  have h : Real.cosh (t*y) ≤ Real.exp (t^2/2) := by
    apply (Real.cosh_le_exp_half_sq (t*y)).trans
    apply Real.exp_le_exp.mpr
    rw [mul_pow]
    have h1 : y^2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg t) h1) (by norm_num)
  calc
    _ = 2 * Real.exp (x-t^2/2) * Real.cosh (t*y) := by
        rw [Real.cosh_eq]
        rw [show x+t*y-t^2/2 = x-t^2/2+t*y by ring,
          show x-t*y-t^2/2 = x-t^2/2+ -(t*y) by ring, Real.exp_add, Real.exp_add]
        ring
    _ ≤ 2 * Real.exp (x-t^2/2) * Real.exp (t^2/2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, sub_add_cancel]

/-- Exponential moment with the sharp quadratic exponent. No independence
is required of the summands, only a dyadic sign flip at their own scale. -/
theorem paired_mgf (f : ℕ → ℕ → ℝ)
    (flip : ∀ j u, f j (u+2^j) = - f j u) (bd : ∀ j u, |f j u| ≤ 1) (t : ℝ) (k : ℕ) :
    ∑ u ∈ range (2^k), Real.exp (t*(∑ j ∈ range k, f j u) - k*(t^2/2)) ≤ (2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (2:ℕ), mul_two, sum_range_add, ← sum_add_distrib]
    apply le_trans _ (show 2 * (∑ u ∈ range (2^k),
      Real.exp (t*(∑ j ∈ range k, f j u) - k*(t^2/2))) ≤ (2:ℝ)^(k+1) by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right ih (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    have hh : ∑ j ∈ range k, f j (2^k+u) = ∑ j ∈ range k, f j u := by
      rw [Nat.add_comm (2^k)]
      exact sum_congr rfl fun j hj => period (f j) j (flip j) k (mem_range.mp hj) u
    rw [sum_range_succ, sum_range_succ, hh, Nat.add_comm (2^k) u, flip, Nat.cast_succ]
    convert two_terms (t*(∑ j ∈ range k, f j u) - k*(t^2/2)) t (f k u) (bd k u) using 2 <;>
      congr 1 <;> ring

/-- Charge an occupied cell once by dividing by its multiplicity. -/
lemma cells {α : Type} [DecidableEq α] (N : ℕ) (s : Finset α) (g : ℕ → α)
    (hg : ∀ m, g m ∈ s) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ m ∈ range N, w (g m) / (((range N).filter fun i => g i = g m).card : ℝ)) ≤
      ∑ a ∈ s, w a := by
  rw [← sum_fiberwise_of_maps_to (g:=g) (s:=range N) (t:=s) (fun i _ => hg i)]
  refine sum_le_sum fun a _ => ?_
  let T := (range N).filter fun i => g i = a
  calc
    _ = ∑ _i ∈ T, w a / (T.card : ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
    _ ≤ w a := by
      rw [sum_const, nsmul_eq_mul]
      by_cases e : (T.card : ℝ) = 0
      · simpa [e] using hw a
      · exact le_of_eq (by field_simp)

lemma mult_pos {α : Type} [DecidableEq α] (g : ℕ → α) {N m : ℕ} (hm : m ∈ range N) :
    0 < (((range N).filter fun i => g i = g m).card : ℝ) := by
  apply Nat.cast_pos.mpr
  exact card_pos.mpr ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩

/-- Compare paired data to an independent uniform first coordinate.
All logarithms in this inequality are evaluated at positive numbers. -/
theorem entropy_transfer (N M : ℕ) (hM : 0 < M) (U V : ℕ → ℕ)
    (hU : ∀ i, U i < M) (hV : ∀ i, V i < M)
    (p : ℕ → ℕ → ℝ) (hp : ∀ u v, 0 < p u v)
    (havg : ∀ v, ∑ u ∈ range M, p u v ≤ (M:ℝ)) :
    let A := fun m => (((range N).filter fun i => U i = U m).card : ℝ)
    let B := fun m => (((range N).filter fun i => V i = V m).card : ℝ)
    let C := fun m => (((range N).filter fun i => (U i,V i) = (U m,V m)).card : ℝ)
    ∑ m ∈ range N, Real.log (p (U m) (V m)) ≤
      (∑ m ∈ range N, Real.log (M*A m/N)) +
      (∑ m ∈ range N, Real.log (N*C m/(A m*B m))) := by
  intro A B C
  let b (v : ℕ) := (((range N).filter fun i => V i = v).card : ℝ)
  let w (a : ℕ × ℕ) := b a.2 * p a.1 a.2 / M
  have bm (v) : 0 ≤ b v := by dsimp [b]; positivity
  have hmr : (0:ℝ) < M := by exact_mod_cast hM
  have hw (a) : 0 ≤ w a :=
    div_nonneg (mul_nonneg (bm a.2) (hp _ _).le) hmr.le
  have total : ∑ v ∈ range M, b v = N := by
    have he := sum_fiberwise_of_maps_to (s:=range N) (t:=range M) (g:=V)
      (fun i _ => mem_range.mpr (hV i)) (fun _ => (1:ℝ))
    simpa [b] using he
  have weight : ∑ m ∈ range N, w (U m,V m) / C m ≤ N := by
    refine (cells N (range M ×ˢ range M) (fun i => (U i,V i))
      (fun i => mem_product.mpr ⟨mem_range.mpr (hU i),mem_range.mpr (hV i)⟩) w hw).trans ?_
    rw [sum_product, sum_comm]
    refine le_trans ?_ total.le
    refine sum_le_sum fun v _ => ?_
    dsimp only [w]
    rw [← sum_div, ← mul_sum]
    exact (div_le_iff₀ hmr).mpr (mul_le_mul_of_nonneg_left (havg v) (bm v))
  have point (m) (hm : m ∈ range N) :
      Real.log (p (U m) (V m)) ≤ Real.log (M*A m/N) +
        Real.log (N*C m/(A m*B m)) + (w (U m,V m)/C m - 1) := by
    have ma : 0 < A m := mult_pos U hm
    have mb : 0 < B m := mult_pos V hm
    have mc : 0 < C m := mult_pos (fun i => (U i,V i)) hm
    have mn : (0:ℝ) < N := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le m) (mem_range.mp hm)
    have pp := hp (U m) (V m)
    have key : w (U m,V m) / C m =
        p (U m) (V m) / ((M*A m/N)*(N*C m/(A m*B m))) := by
      change B m * p (U m) (V m) / M / C m = _
      field_simp
    rw [key]
    have e := Real.log_le_sub_one_of_pos (show 0 < p (U m) (V m) /
      ((M*A m/N)*(N*C m/(A m*B m))) by positivity)
    rw [Real.log_div pp.ne' (by positivity), Real.log_mul (by positivity) (by positivity)] at e
    linarith only [e]
  apply (sum_le_sum point).trans
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  exact add_le_of_nonpos_right (sub_nonpos.mpr weight)

lemma direction (w : ℂ) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (z*w).re = ‖w‖ := by
  by_cases h : w = 0
  · exact ⟨0, by simp, by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨(starRingEnd ℂ) w / (‖w‖:ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg w), div_self hn]
  · rw [div_mul_eq_mul_div, mul_comm _ w, Complex.mul_conj, Complex.div_ofReal_re,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    field_simp

/-- A finite entropy bound on a sum of windows. The second coordinate
may have any empirical distribution, including a point mass. -/
theorem window_entropy (N k : ℕ) (U V : ℕ → ℕ)
    (hU : ∀ i, U i < 2^k) (hV : ∀ i, V i < 2^k)
    (F : ℕ → ℕ → ℕ → ℂ) (hs : ∀ j u v, F j (u+2^j) v = - F j u v)
    (hb : ∀ j u v, ‖F j u v‖ ≤ 1) (t : ℝ) :
    let A := fun m => (((range N).filter fun i => U i = U m).card : ℝ)
    let B := fun m => (((range N).filter fun i => V i = V m).card : ℝ)
    let C := fun m => (((range N).filter fun i => (U i,V i) = (U m,V m)).card : ℝ)
    t * ‖∑ m ∈ range N, ∑ j ∈ range k, F j (U m) (V m)‖ ≤
      N*k*(t^2/2) + (∑ m ∈ range N, Real.log ((2:ℝ)^k*A m/N)) +
      (∑ m ∈ range N, Real.log (N*C m/(A m*B m))) := by
  intro A B C
  obtain ⟨z,hz,he⟩ := direction (∑ m ∈ range N, ∑ j ∈ range k, F j (U m) (V m))
  let f (v j u : ℕ) := (z * F j u v).re
  let p (u v : ℕ) := Real.exp (t * (∑ j ∈ range k, f v j u) - k*(t^2/2))
  have hp (u v) : 0 < p u v := Real.exp_pos _
  have avg (v) : ∑ u ∈ range (2^k), p u v ≤ ((2^k:ℕ):ℝ) := by
    push_cast
    refine paired_mgf (f v) ?_ ?_ t k
    · intro j u
      simp only [f, hs, mul_neg, Complex.neg_re]
    · intro j u
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_one₀ hz (norm_nonneg _) (hb j u v)
  have H := entropy_transfer N (2^k) (by positivity) U V hU hV p hp avg
  dsimp only [p] at H
  simp only [Real.log_exp, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at H
  have e : ‖∑ m ∈ range N, ∑ j ∈ range k, F j (U m) (V m)‖ =
      ∑ m ∈ range N, ∑ j ∈ range k, f (V m) j (U m) := by
    rw [← he]
    simp only [f, mul_sum, Complex.re_sum]
  rw [e]
  dsimp only [A,B,C]
  linarith only [H]

lemma optimize_bound (S D L : ℝ) (hl : 0 < L)
    (bound : ∀ t : ℝ, t*S ≤ L*(t^2/2)+D) : S^2 ≤ 2*L*D := by
  have H := bound (S/L)
  field_simp at H
  linarith only [H]

/-- Optimizing the projection gives a quadratic certificate at every
positive length and sample size. Its right-hand side is nonnegative. -/
theorem window_square (N k : ℕ) (hn : 0 < N) (hk : 0 < k) (U V : ℕ → ℕ)
    (hU : ∀ i, U i < 2^k) (hV : ∀ i, V i < 2^k)
    (F : ℕ → ℕ → ℕ → ℂ) (hs : ∀ j u v, F j (u+2^j) v = - F j u v)
    (hb : ∀ j u v, ‖F j u v‖ ≤ 1) :
    let A := fun m => (((range N).filter fun i => U i = U m).card : ℝ)
    let B := fun m => (((range N).filter fun i => V i = V m).card : ℝ)
    let C := fun m => (((range N).filter fun i => (U i,V i) = (U m,V m)).card : ℝ)
    ‖∑ m ∈ range N, ∑ j ∈ range k, F j (U m) (V m)‖^2 ≤
      2*(N*(k:ℝ))*((∑ m ∈ range N, Real.log ((2:ℝ)^k*A m/N)) +
      (∑ m ∈ range N, Real.log (N*C m/(A m*B m)))) := by
  intro A B C
  apply optimize_bound _ _ _ (by positivity)
  intro t
  rw [← add_assoc]
  exact window_entropy N k U V hU hV F hs hb t

lemma shift_defect (a : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (N j : ℕ) :
    ‖(∑ m ∈ range N, a (m+j)) - ∑ m ∈ range N, a m‖ ≤ 2*(j:ℝ) := by
  have small (b : ℕ) : ‖∑ i ∈ range j, a (b+i)‖ ≤ (j:ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using (sum_le_sum (s:=range j) (fun i _ => ha (b+i)))
  have eq : (∑ m ∈ range N, a (m+j)) - ∑ m ∈ range N, a m =
      (∑ i ∈ range j, a (N+i)) - ∑ i ∈ range j, a (0+i) := by
    simp only [Nat.zero_add, Nat.add_comm _ j]
    have h := sum_range_add a N j
    rw [Nat.add_comm N j, sum_range_add] at h
    linear_combination (norm := ring) h
  rw [eq, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (small N) (small 0))

/-- Prefix boundary loss after averaging all k time shifts. -/
theorem slide (a : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (N k : ℕ)
    (g : ℕ → ℕ → ℂ) (E : ℕ → ℝ)
    (hE : ∀ m j, j < k → ‖a (m+(j+1)) - g m j‖ ≤ E j) :
    (k:ℝ)*‖∑ m ∈ range N, a m‖ ≤
      ‖∑ m ∈ range N, ∑ j ∈ range k, g m j‖ +
        (N:ℝ)*(∑ j ∈ range k, E j) + k*((k:ℝ)+1) := by
  let S := ∑ m ∈ range N, a m
  let W := ∑ m ∈ range N, ∑ j ∈ range k, a (m+(j+1))
  let Z := ∑ m ∈ range N, ∑ j ∈ range k, g m j
  have h₁ : ‖W - Z‖ ≤ (N:ℝ)*(∑ j ∈ range k, E j) := by
    dsimp only [W,Z]
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (show ∑ _m ∈ range N, (∑ j ∈ range k, E j) ≤
      (N:ℝ)*(∑ j ∈ range k, E j) by simp)
    refine sum_le_sum fun m _ => ?_
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    exact sum_le_sum (fun j hj => hE m j (mem_range.mp hj))
  have h₂ : ‖W - (k:ℂ)*S‖ ≤ (k:ℝ)*((k:ℝ)+1) := by
    have hs : (k:ℂ)*S = ∑ _j ∈ range k, S := by simp
    dsimp only [W]
    rw [sum_comm, hs, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun j _ => shift_defect a ha N (j+1))).trans
    have sm (l : ℕ) : 2*(∑ j ∈ range l, ((j+1:ℕ):ℝ)) = l*((l:ℝ)+1) := by
      induction l with
      | zero => simp
      | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
    rw [← mul_sum, sm]
  have h₃ : ‖W‖ ≤ ‖Z‖ + (N:ℝ)*(∑ j ∈ range k, E j) := by
    linarith only [norm_sub_norm_le W Z,h₁]
  rw [norm_sub_rev] at h₂
  have h₄ := norm_sub_norm_le ((k:ℂ)*S) W
  rw [norm_mul, Complex.norm_natCast] at h₄
  change (k:ℝ)*‖S‖ ≤ ‖Z‖ + _ + _
  linarith only [h₄,h₂,h₃]

lemma div_error (M a b : ℕ) (hm : 0 < M) (hb : 0 < b) :
    |(a:ℝ) / b - (((M*a/b:ℕ):ℝ) / M + 1/M/2)| ≤ 1/(M:ℝ)/2 := by
  have q : (((M*a%b:ℕ):ℝ) + (b:ℝ)*((M*a/b:ℕ):ℝ)) = M*(a:ℝ) := by
    exact_mod_cast Nat.mod_add_div (M*a) b
  have hs : (↑(M*a%b):ℝ) ≤ b := by exact_mod_cast (Nat.mod_lt (M*a) hb).le
  have pos : (0:ℝ) < b := by exact_mod_cast hb
  have e : (a:ℝ) / b - ((M*a/b:ℕ):ℝ) / M = (↑(M*a%b):ℝ) / b / M := by
    field_simp
    linarith only [q]
  have lo : 0 ≤ (↑(M*a%b):ℝ) / b / M := by positivity
  have hi : (↑(M*a%b):ℝ) / b / M ≤ 1/M :=
    div_le_div_of_nonneg_right ((div_le_one pos).mpr hs) (by positivity)
  rw [← sub_sub, e, abs_le]
  constructor <;> linarith only [lo,hi]

/-- The window starts at time m+1. Changing the integer part by 2^j
flips the sign whenever q*3^j is an odd integer. -/
lemma half_turn (q : ℝ) (j : ℕ) (hq : ∃ n : ℕ, Odd n ∧ q*3^j = n) (x : ℝ) :
    Complex.exp (Complex.I * ((Real.pi*q*(3/2:ℝ)^j*(x+2^j) : ℝ):ℂ)) =
    -Complex.exp (Complex.I * ((Real.pi*q*(3/2:ℝ)^j*x : ℝ):ℂ)) := by
  obtain ⟨n, odd, hn⟩ := hq
  have e : Real.pi*q*(3/2:ℝ)^j*(x+2^j) =
      Real.pi*q*(3/2:ℝ)^j*x + (n:ℝ)*Real.pi := by
    rw [← hn, div_pow]
    field_simp
  have he : Complex.exp (Complex.I * (((n:ℝ)*Real.pi:ℝ):ℂ)) = (-1)^n := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm, mul_assoc,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [e, Complex.ofReal_add, mul_add, Complex.exp_add, he, odd.neg_one_pow, mul_neg_one]

lemma phase_close (w x y : ℝ) (hw : 0 ≤ w) :
    ‖Complex.exp (Complex.I*((w*x:ℝ):ℂ)) - Complex.exp (Complex.I*((w*y:ℝ):ℂ))‖ ≤
      w * |x-y| := by
  have fact : Complex.exp (Complex.I*((w*x:ℝ):ℂ)) - Complex.exp (Complex.I*((w*y:ℝ):ℂ)) =
      Complex.exp (Complex.I*((w*y:ℝ):ℂ)) *
        (Complex.exp (Complex.I*((w*(x-y):ℝ):ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [fact, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]

lemma trim_high (f : ℝ → ℂ) (j k : ℕ) (hj : j < k)
    (hf : ∀ x, f (x + (2:ℝ)^j) = -f x) (L : ℕ) :
    f ((L:ℝ) / 2^k) =
      f (((L/2^k%2^k:ℕ):ℝ) + ((L%2^k:ℕ):ℝ) / 2^k) := by
  let v := ((L%2^k:ℕ):ℝ) / 2^k
  let g := fun u : ℕ => f ((u:ℝ)+v)
  have per (u : ℕ) : g (u+2^j) = -g u := by
    dsimp only [g]
    push_cast
    rw [add_right_comm, hf]
  have per' (u d : ℕ) : g (u+2^k*d) = g u := by
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.mul_succ, ← add_assoc, period g j per k hj, ih]
  have e : (L:ℝ) / 2^k = ↑(L/2^k:ℕ) + v := by
    have hd : ((L%2^k:ℕ):ℝ) + (2:ℝ)^k * ↑(L/2^k:ℕ) = L := by
      exact_mod_cast Nat.mod_add_div L (2^k)
    dsimp only [v]
    field_simp
    linarith only [hd]
  rw [e]
  have he := per' (L/2^k%2^k) (L/2^k/2^k)
  rw [Nat.mod_add_div] at he
  exact he

/-- Up to s initial columns may have no sign relation. Dropping them
costs at most s per sample. -/
lemma omit_initial (N k s : ℕ) (g G : ℕ → ℕ → ℂ)
    (hb : ∀ m j, ‖g m j‖ ≤ 1)
    (he : ∀ m j, j < k → G m j = if s ≤ j then g m j else 0) :
    ‖∑ m ∈ range N, ∑ j ∈ range k, g m j‖ ≤
      ‖∑ m ∈ range N, ∑ j ∈ range k, G m j‖ + (N:ℝ)*s := by
  apply sub_le_iff_le_add'.mp
  apply (norm_sub_norm_le _ _).trans
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have total : ∑ _m ∈ range N, (s:ℝ) = N*(s:ℝ) := by simp
  apply le_trans _ total.le
  refine sum_le_sum fun m _ => ?_
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range k, if j < s then (1:ℝ) else 0 := by
      refine sum_le_sum fun j hj => ?_
      rw [he m j (mem_range.mp hj)]
      by_cases h : s ≤ j
      · simp [h,not_lt.mpr h]
      · simpa [h,lt_of_not_ge h] using hb m j
    _ ≤ (s:ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have sub : ((range k).filter fun j => j < s) ⊆ range s :=
        fun j hj => mem_range.mpr (mem_filter.mp hj).2
      exact_mod_cast (card_le_card sub).trans (card_range s).le

/-- Arithmetic rounding before reducing the integer part modulo 2^k. -/
lemma entry_error (q : ℝ) (hq : 0 ≤ q) (m j k : ℕ) :
    let L : ℕ := 2^k * 3^(m+1) / 2^m
    ‖Complex.exp (2 * Real.pi * Complex.I * (q:ℂ) *
        (((3 / 2 : ℝ) ^ (m+(j+1)) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((Real.pi*q*(3/2:ℝ)^j*((L:ℝ)/2^k + 1/2^k/2):ℝ):ℂ))‖ ≤
      Real.pi*q*(3/2:ℝ)^j*(1/2^k/2) := by
  intro L
  let w := Real.pi*q*(3/2:ℝ)^j
  let a := (↑(3^(m+1):ℕ):ℝ) / ↑(2^m:ℕ)
  have e : 2 * Real.pi * Complex.I * (q:ℂ) *
        (((3 / 2 : ℝ) ^ (m+(j+1)) : ℝ) : ℂ) = Complex.I*((w*a:ℝ):ℂ) := by
    dsimp only [w,a]
    rw [pow_add, div_pow (3:ℝ) 2 m, pow_succ (3/2:ℝ)]
    push_cast
    rw [pow_succ (3:ℂ) m]
    ring
  rw [e]
  have hw : 0 ≤ w := by dsimp [w]; positivity
  calc
    _ ≤ w*|a-((L:ℝ)/2^k + 1/2^k/2)| := phase_close w a _ hw
    _ ≤ w*(1/2^k/2) := by
      apply mul_le_mul_of_nonneg_left _ hw
      simpa only [a,L,Nat.cast_pow,Nat.cast_ofNat] using
        div_error (2^k) (3^(m+1)) (2^m) (by positivity) (by positivity)

lemma rounding_sum (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    ∑ j ∈ range k, Real.pi*q*(3/2:ℝ)^j*(1/2^k/2) ≤ Real.pi*q*(3/4:ℝ)^k := by
  have geo (l : ℕ) : ∑ j ∈ range l, (3/2:ℝ)^j = 2*((3/2:ℝ)^l-1) := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [← sum_mul, ← mul_sum, geo]
  calc
    _ ≤ Real.pi*q*(2*((3/2:ℝ)^k))*(1/2^k/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by positivity)
    _ = _ := by
      rw [show (3/4:ℝ) = (3/2)/2 by norm_num, div_pow (3/2:ℝ) 2 k]
      field_simp

/-- Finite bound on the actual Weyl sum. Each entropy sum includes the
factor N. The error terms account for s omitted columns, rounding and
shifting the ends of the prefix. For any odd frequency one can use s=0. -/
theorem orbit_bound (q : ℝ) (hq : 0 ≤ q) (s : ℕ)
    (odd : ∀ j : ℕ, s ≤ j → ∃ n : ℕ, Odd n ∧ q*3^j = n)
    (N k : ℕ) (hn : 0 < N) (hk : 0 < k) :
    let L : ℕ → ℕ := fun m => 2^k * 3^(m+1) / 2^m
    let U := fun m : ℕ => L m / 2^k % 2^k
    let V := fun m : ℕ => L m % 2^k
    let A := fun m => (((range N).filter fun i => U i = U m).card : ℝ)
    let B := fun m => (((range N).filter fun i => V i = V m).card : ℝ)
    let C := fun m => (((range N).filter fun i => (U i,V i) = (U m,V m)).card : ℝ)
    (k:ℝ)*‖∑ m ∈ range N, Complex.exp (2 * Real.pi * Complex.I * (q:ℂ) *
        (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))‖ ≤
      Real.sqrt (2*(N*(k:ℝ))*((∑ m ∈ range N, Real.log ((2:ℝ)^k*A m/N)) +
        (∑ m ∈ range N, Real.log (N*C m/(A m*B m))))) +
      (N:ℝ)*s + (N:ℝ)*(Real.pi*q*(3/4:ℝ)^k) + k*((k:ℝ)+1) := by
  intro L U V A B C
  let φ (j : ℕ) (x : ℝ) := Complex.exp (Complex.I*((Real.pi*q*(3/2:ℝ)^j*(x+1/2^k/2):ℝ):ℂ))
  let F (j u v : ℕ) := if s ≤ j then φ j ((u:ℝ)+(v:ℝ)/2^k) else 0
  let a := fun m : ℕ => Complex.exp (2 * Real.pi * Complex.I * (q:ℂ) *
        (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))
  let g (m j : ℕ) := φ j ((L m:ℝ)/2^k)
  have ha (i) : ‖a i‖ ≤ 1 := by
    have e : 2 * Real.pi * Complex.I * (q:ℂ) * (((3 / 2 : ℝ) ^ i : ℝ) : ℂ) =
        Complex.I * ((2*Real.pi*q*(3/2:ℝ)^i:ℝ):ℂ) := by push_cast; ring
    dsimp only [a]
    rw [e, Complex.norm_exp_I_mul_ofReal]
  have flip (j : ℕ) (hj : s ≤ j) (x : ℝ) : φ j (x+2^j) = - φ j x := by
    dsimp only [φ]
    rw [add_right_comm x]
    exact half_turn q j (odd j hj) _
  have hs (j u v) : F j (u+2^j) v = - F j u v := by
    by_cases hj : s ≤ j
    · simp only [F, if_pos hj, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      rw [add_right_comm (u:ℝ)]
      exact flip j hj _
    · simp [F,hj]
  have hb (j u v) : ‖F j u v‖ ≤ 1 := by
    simp only [F]
    split
    · exact (Complex.norm_exp_I_mul_ofReal _).le
    · simp
  have hU (i) : U i < 2^k := Nat.mod_lt _ (by positivity)
  have hV (i) : V i < 2^k := Nat.mod_lt _ (by positivity)
  have b := window_square N k hn hk U V hU hV F hs hb
  have h := slide a ha N k g (fun j => Real.pi*q*(3/2:ℝ)^j*(1/2^k/2))
    (fun m j _ => entry_error q hq m j k)
  have c : ‖∑ m ∈ range N, ∑ j ∈ range k, g m j‖ ≤
      ‖∑ m ∈ range N, ∑ j ∈ range k, F j (U m) (V m)‖ + (N:ℝ)*s := by
    apply omit_initial N k s g (fun m j => F j (U m) (V m))
    · exact fun _ _ => (Complex.norm_exp_I_mul_ofReal _).le
    · intro m j hj
      by_cases hjs : s ≤ j
      · simp only [F, if_pos hjs]
        exact (trim_high (φ j) j k hj (flip j hjs) (L m)).symm
      · simp [F,hjs]
  exact h.trans (add_le_add (add_le_add (c.trans
    (add_le_add (Real.le_sqrt_of_sq_le b) le_rfl))
    (mul_le_mul_of_nonneg_left (rounding_sum q hq k) (by positivity))) le_rfl)

/-- The empirical entropy deficit of the k low integer bits of
3^(m+1)/2^m is sublinear in k after taking large samples. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    let U : ℕ → ℕ := fun m => (2^k * 3^(m+1) / 2^m / 2^k) % 2^k
    let A := fun m => (((range N).filter fun i => U i = U m).card : ℝ)
    (∑ m ∈ range N, Real.log ((2:ℝ)^k*A m/N)) ≤ δ*N*k

/-- At arbitrarily large scales the information shared by the k integer
bits and the k fractional bits is small compared with k. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    let L : ℕ → ℕ := fun m => 2^k * 3^(m+1) / 2^m
    let U := fun m : ℕ => L m / 2^k % 2^k
    let V := fun m : ℕ => L m % 2^k
    let A := fun m => (((range N).filter fun i => U i = U m).card : ℝ)
    let B := fun m => (((range N).filter fun i => V i = V m).card : ℝ)
    let C := fun m => (((range N).filter fun i => (U i,V i) = (U m,V m)).card : ℝ)
    (∑ m ∈ range N, Real.log (N*C m/(A m*B m))) ≤ δ*N*k

lemma finish_estimate (N k s S D J E ε : ℝ) (hn : 0 < N) (hk : 0 < k) (he : 0 < ε)
    (hd : D ≤ (ε^2/64)*N*k) (hj : J ≤ (ε^2/64)*N*k)
    (hm : k+1 < ε/4*N) (hs : s+E < ε/4*k)
    (hw : k*S ≤ Real.sqrt (2*(N*k)*(D+J)) + N*s + N*E + k*(k+1)) :
    S/N < ε := by
  have small : Real.sqrt (2*(N*k)*(D+J)) ≤ (ε/4)*(N*k) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    apply (mul_le_mul_of_nonneg_left (add_le_add hd hj) (show 0 ≤ 2*(N*k) by positivity)).trans
    exact le_of_eq (by ring)
  rw [div_lt_iff₀ hn]
  apply lt_of_mul_lt_mul_left _ hk.le
  have h₁ : 0 < ε*N*k := by positivity
  have h₂ := mul_lt_mul_of_pos_left hm hk
  have h₃ := mul_lt_mul_of_pos_left hs hn
  linarith only [hw,small,h₁,h₂,h₃]

/-- Under the two arithmetic hypotheses the means vanish even at
frequencies which become odd integers after a fixed power of three. -/
theorem delayed_weyl (hd : H1) (hi : H2) (q : ℝ) (hq : 0 ≤ q) (s : ℕ)
    (odd : ∀ j : ℕ, s ≤ j → ∃ n : ℕ, Odd n ∧ q*3^j = n) :
    Tendsto (fun N : ℕ => (∑ m ∈ range N,
      Complex.exp (2 * Real.pi * Complex.I * (q:ℂ) * (((3/2:ℝ)^m:ℝ):ℂ))) / (N:ℂ))
        atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  have hp : 0 < ε^2/64 := by positivity
  have miss : ∀ᶠ k : ℕ in atTop, (s:ℝ) + Real.pi*q*(3/4:ℝ)^k < ε/4*k := by
    obtain ⟨K,hK⟩ := exists_nat_gt (((s:ℝ)+Real.pi*q)/(ε/4))
    filter_upwards [eventually_ge_atTop K] with k hk
    have hpow : Real.pi*q*(3/4:ℝ)^k ≤ Real.pi*q :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    apply lt_of_le_of_lt (add_le_add le_rfl hpow)
    rw [mul_comm (ε/4)]
    exact (div_lt_iff₀ (by positivity : 0 < ε/4)).mp (hK.trans_le (by exact_mod_cast hk))
  obtain ⟨k, hI, hD, hS, hk⟩ := ((hi _ hp).and_eventually
    ((hd _ hp).and (miss.and (eventually_gt_atTop 0)))).exists
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (((k:ℝ)+1)/(ε/4))
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1
    (hD.and (hI.and ((eventually_gt_atTop 0).and (eventually_ge_atTop N₀))))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨d,i,hn,hb⟩ := hN₁ N hN
  have big : (k:ℝ)+1 < ε/4*N := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε/4)).mp (hN₀.trans_le (by exact_mod_cast hb))
  rw [dist_zero_right, norm_div, Complex.norm_natCast]
  exact finish_estimate N k s _ _ _ _ ε (by exact_mod_cast hn) (by exact_mod_cast hk)
    he d i big hS (orbit_bound q hq s odd N k hn hk)

theorem ternary_weyl (hd : H1) (hi : H2) (h s : ℕ) (ho : Odd h) :
    Tendsto (fun N : ℕ => (∑ m ∈ range N,
      Complex.exp (2 * Real.pi * Complex.I * ((h:ℂ)/3^s) * (((3/2:ℝ)^m:ℝ):ℂ))) / (N:ℂ))
        atTop (𝓝 0) := by
  have odd (j : ℕ) (hj : s ≤ j) : ∃ n : ℕ, Odd n ∧ (h:ℝ)/3^s*3^j = n := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨h*3^b, ho.mul ((show Odd (3:ℕ) by decide).pow), ?_⟩
    rw [pow_add]
    push_cast
    field_simp
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_ofNat] using delayed_weyl hd hi ((h:ℝ)/3^s) (by positivity) s odd

/-- This covers both odd frequency classes of the parent. -/
theorem odd_weyl (hd : H1) (hi : H2) (h : ℕ) (ho : Odd h) :
    Tendsto (fun N : ℕ => (∑ m ∈ range N,
      Complex.exp (2 * Real.pi * Complex.I * (h:ℂ) * (((3/2:ℝ)^m:ℝ):ℂ))) / (N:ℂ))
        atTop (𝓝 0) := by
  simpa only [pow_zero, div_one] using ternary_weyl hd hi h 0 ho

theorem main : H1 → H2 → OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1.H2 := by
  intro hd hi h _ ho _
  exact odd_weyl hd hi h ho

end OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H2_R1
