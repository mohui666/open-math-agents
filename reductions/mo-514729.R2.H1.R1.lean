import OMAReductions.R_mo_514729_R2

-- Credit: @mohui666

/-!
# Layer counts and finite-population tests for weighted Bernoulli entropy

Reference: https://arxiv.org/abs/2609.05546
The five three-bit patterns are known from the answer to
https://mathoverflow.net/questions/514729 . Here the kernel checks all
66 admissible pairs of widths against their path-count multisets.

A layer records the number of left choices, not their weighted sum.
For disjoint layer images the loss is a Bernstein polynomial. The energy
estimate below treats small mean losses in any dimension. For intersecting
images the new grid is drawn without replacement, with falling factorials
in place of powers. Only adjacent tests on a cofinal set of grids remain.
-/

namespace OMA.R_mo_514729_R2_H1_R1

open OMA.S_mo_514729 Set Filter Topology

/-! A second-order variance bound for the Bernstein operator. The estimate
uses just the two children at each vertex of a Bernoulli decision tree. -/

private lemma combine_energy {n r u v d e c : ℝ} (hn : 0 < n) (hr : 0 ≤ r)
    (h : 2*n*r*u^2 + r^2*v^2 + 2*n*r^2*e^2 ≤ 2*n^2*c) :
    2*(n+1)*r*(u+d)^2 + r^2*(v+2*e)^2 ≤ 2*(n+1)^2*(c+r*d^2) := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  have h₁ : 0 ≤ 2*n*(n+1)*r*(u-n*d)^2 := by positivity
  have h₂ : 0 ≤ r^2*(2*n*(v-n*e)^2+v^2+2*n*e^2) := by positivity
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (n+1)), h₁, h₂]

private lemma blend (p u v c : ℝ) :
    ((1-p)*u+p*v)*(c-((1-p)*u+p*v)) =
      (1-p)*(u*(c-u))+p*(v*(c-v))+p*(1-p)*(v-u)^2 := by ring

private lemma blend_sq (p u v : ℝ) :
    (1-p)*u^2+p*v^2 = ((1-p)*u+p*v)^2+p*(1-p)*(v-u)^2 := by ring

private lemma binary_energy {p n c a b x y z w : ℝ} (hn : 0 < n) (hp : p ∈ Ioo (0:ℝ) 1)
    (ha : 2*n*(p*(1-p))*x^2+(p*(1-p))^2*z^2 ≤ 2*n^2*(a*(c-a)))
    (hb : 2*n*(p*(1-p))*y^2+(p*(1-p))^2*w^2 ≤ 2*n^2*(b*(c-b))) :
    2*(n+1)*(p*(1-p))*((1-p)*x+p*y+(b-a))^2 +
        (p*(1-p))^2*((1-p)*z+p*w+2*(y-x))^2 ≤
      2*(n+1)^2*(((1-p)*a+p*b)*(c-((1-p)*a+p*b))) := by
  rw [blend]
  have hr := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
  apply combine_energy hn hr
  have hw := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp.2.le))
    (mul_le_mul_of_nonneg_left hb hp.1.le)
  have hz : ((1-p)*z+p*w)^2 ≤ (1-p)*z^2+p*w^2 := by
    rw [blend_sq]
    exact le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg _))
  linarith only [hw, congrArg (fun t => 2*n*(p*(1-p))*t) (blend_sq p x y),
    mul_le_mul_of_nonneg_left hz (sq_nonneg (p*(1-p)))]

section Bernstein

variable (B : ℕ → (ℕ → ℝ) → ℝ → ℝ)
  (b0 : ∀ f p, B 0 f p = f 0)
  (bs : ∀ m f p, B (m+1) f p =
    (1-p)*B m f p + p*B m (fun i => f (i+1)) p)

include b0 bs

private lemma b_smooth (m : ℕ) (f : ℕ → ℝ) : ContDiff ℝ 2 (B m f) := by
  induction m generalizing f with
  | zero =>
    rw [show B 0 f = fun _ => f 0 from funext (b0 _)]
    fun_prop
  | succ m ih =>
    rw [show B (m+1) f = fun t => (1-t)*B m f t + t*B m (fun i => f (i+1)) t
          from funext (bs _ _)]
    fun_prop (disch := exact ih _)

private lemma b_first (m : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    deriv (B (m+1) f) p = (1-p)*deriv (B m f) p +
      p*deriv (B m (fun i => f (i+1))) p + (B m (fun i => f (i+1)) p-B m f p) := by
  let g := fun i => f (i+1)
  have h (u : ℕ → ℝ) := ((b_smooth B b0 bs m u).differentiable (by decide) p).hasDerivAt
  have ht := hasDerivAt_id' p
  rw [show B (m+1) f = fun t => (1-t)*B m f t+t*B m g t from funext (bs _ _)]
  rw [(((ht.const_sub 1).fun_mul (h f)).fun_add (ht.fun_mul (h g))).deriv]
  dsimp [g]
  ring

private lemma b_second (m : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    deriv (deriv (B (m+1) f)) p = (1-p)*deriv (deriv (B m f)) p +
      p*deriv (deriv (B m (fun i => f (i+1)))) p +
      2*(deriv (B m (fun i => f (i+1))) p-deriv (B m f) p) := by
  let g := fun i => f (i+1)
  have h (u : ℕ → ℝ) := ((b_smooth B b0 bs m u).differentiable (by decide) p).hasDerivAt
  have hh (u : ℕ → ℝ) :=
    ((ContDiff.deriv' (n:=1) (b_smooth B b0 bs m u)).differentiable (by decide) p).hasDerivAt
  have ht := hasDerivAt_id' p
  rw [funext (b_first B b0 bs m f)]
  have hc := (((ht.const_sub 1).fun_mul (hh f)).fun_add (ht.fun_mul (hh g))).fun_add
    ((h g).fun_sub (h f))
  rw [hc.deriv]
  dsimp [g]
  ring

private lemma b_energy (m : ℕ) (f : ℕ → ℝ) (c p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (hf : ∀ i ≤ m, f i ∈ Icc (0:ℝ) c) :
    2*(m:ℝ)*(p*(1-p))*(deriv (B m f) p)^2 +
      (p*(1-p))^2*(deriv (deriv (B m f)) p)^2 ≤
      2*(m:ℝ)^2*(B m f p*(c-B m f p)) := by
  induction m generalizing f with
  | zero =>
    rw [show B 0 f = fun _ => f 0 from funext (b0 _)]
    simp
  | succ m ih =>
    rw [b_second B b0 bs, b_first B b0 bs, bs, Nat.cast_succ]
    cases m with
    | zero =>
      have ha := hf 0 (by decide)
      have hb := hf 1 (by decide)
      have u := mul_nonneg (sub_nonneg.mpr hp.2.le) (mul_nonneg ha.1 (sub_nonneg.mpr ha.2))
      have v := mul_nonneg hp.1.le (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))
      rw [show B 0 f = fun _ => f 0 from funext (b0 _),
        show B 0 (fun i => f (i+1)) = fun _ => f 1 from funext (b0 _)]
      simp
      linarith only [u,v]
    | succ m =>
      exact binary_energy (by positivity) hp (ih _ (fun i hi => hf i (by omega)))
        (ih _ (fun i hi => hf (i+1) (by omega)))

private lemma b_linear (m : ℕ) (f g : ℕ → ℝ) (p : ℝ) :
    B m (fun i => g i - f i) p = B m g p - B m f p := by
  induction m generalizing f g with
  | zero => simp only [b0]
  | succ m ih =>
    rw [bs m, bs m g, bs m f]
    rw [ih f g, ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

private lemma b_delta (m : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    deriv (B (m+1) f) p = (m+1:ℕ) * B m (fun i => f (i+1) - f i) p := by
  induction m generalizing f with
  | zero =>
    rw [b_first B b0 bs]
    rw [show B 0 f = fun _ => f 0 from funext (b0 _),
      show B 0 (fun i => f (i+1)) = fun _ => f 1 from funext (b0 _)]
    simp [b0]
  | succ m ih =>
    rw [b_first B b0 bs, ih, ih]
    rw [← b_linear B b0 bs _ f (fun i => f (i+1))]
    rw [bs m (fun i => f (i+1)-f i)]
    push_cast
    ring

private lemma b_delta_two (m : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    deriv (deriv (B (m+2) f)) p = ((m:ℝ)+2)*(m+1) *
      B m (fun i => (f (i+2)-f (i+1))-(f (i+1)-f i)) p := by
  rw [funext (b_delta B b0 bs (m+1) f)]
  have hd := (b_smooth B b0 bs (m+1) (fun i => f (i+1)-f i)).differentiable (by decide)
  rw [deriv_const_mul _ (hd p), b_delta B b0 bs]
  push_cast
  ring

private lemma b_concavity (m : ℕ) (f : ℕ → ℝ)
    (bound : ∀ p ∈ Ioo (0:ℝ) 1, -(m:ℝ) ≤ p*(1-p)*deriv (deriv (B m f)) p) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun p => (m:ℝ)*Real.binEntropy p-B m f p) := by
  let F (p : ℝ) := (m:ℝ)*Real.binEntropy p-B m f p
  have hs := b_smooth B b0 bs m f
  have hd := hs.differentiable (by decide)
  have hd' := (ContDiff.deriv' (n:=1) hs).differentiable (by decide)
  have df (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
      HasDerivAt F ((m:ℝ)*deriv Real.binEntropy p-deriv (B m f) p) p :=
    ((Real.differentiableAt_binEntropy hp.1.ne' hp.2.ne).hasDerivAt.const_mul _).fun_sub
      (hd p).hasDerivAt
  have df' (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (deriv F) ((m:ℝ)*(-1/(p*(1-p)))-deriv (deriv (B m f)) p) p := by
    have he : DifferentiableAt ℝ (deriv Real.binEntropy) p := by
      rw [show deriv Real.binEntropy = fun x => Real.log (1-x) - Real.log x
          from funext Real.deriv_binEntropy]
      have hq : 1-p ≠ 0 := (sub_pos.mpr hp.2).ne'
      have h0 := hp.1.ne'
      fun_prop (disch := assumption)
    have he' : HasDerivAt (deriv Real.binEntropy) (-1/(p*(1-p))) p := by
      rw [← Real.deriv2_binEntropy]
      exact he.hasDerivAt
    apply ((he'.const_mul (m:ℝ)).fun_sub (hd' p).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
    exact (df x hx).deriv
  change ConcaveOn ℝ _ F
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · exact (show Continuous F from
      (continuous_const.mul Real.binEntropy_continuous).sub hs.continuous).continuousOn
  · rw [interior_Icc]
    exact fun p hp => (df p hp).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun p hp => (df' p hp).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro p hp
    change deriv (deriv F) p ≤ 0
    rw [(df' p hp).deriv, sub_nonpos, ← mul_div_assoc]
    exact (div_le_iff₀ (mul_pos hp.1 (sub_pos.mpr hp.2))).mpr (by
      rw [mul_neg_one, mul_comm _ (p*(1-p))]; exact bound p hp)

/-- Small average log multiplicity suffices at every layer. -/
theorem small_loss (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ≤ m, f i ∈ Icc (0:ℝ) (7/5)) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun p => (m:ℝ)*Real.binEntropy p-B m f p) := by
  apply b_concavity B b0 bs
  intro p hp
  have h := b_energy B b0 bs m f (7/5) p hp hf
  have hr := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
  have hn : 0 ≤ 2*(m:ℝ)*(p*(1-p))*(deriv (B m f) p)^2 := by positivity
  have hv : B m f p * (7/5-B m f p) ≤ 1/2 := by
    nlinarith only [sq_nonneg (B m f p - 7/10)]
  have hs : (p*(1-p)*deriv (deriv (B m f)) p)^2 ≤ (m:ℝ)^2 := by
    rw [mul_pow]
    linarith only [h,hn,mul_le_mul_of_nonneg_left hv (sq_nonneg (m:ℝ))]
  exact (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg m)).mp (by rwa [sq_abs]) |>
    abs_le.mp |>.1

private lemma b_sum (m : ℕ) (f g : ℕ → ℝ) (p : ℝ) :
    B m (fun i => f i+g i) p = B m f p + B m g p := by
  have h := b_linear B b0 bs m g (fun i => f i+g i) p
  simp only [add_sub_cancel_right] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

private lemma b_up (m : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    B (m+1) (fun i => (i:ℝ)*f (i-1)) p = ((m:ℝ)+1)*p*B m f p := by
  induction m generalizing f with
  | zero => simp [bs,b0]
  | succ m ih =>
    have e : (fun i : ℕ => ((i+1:ℕ):ℝ)*f (i+1-1)) =
        (fun i : ℕ => (i:ℝ)*f (i-1+1)+f i) := by
      funext i
      cases i <;> simp; ring
    rw [bs (m+1),e,b_sum B b0 bs (m+1), ih f, ih (fun i => f (i+1)), bs m f]
    push_cast
    ring

private lemma b_down (m : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    B (m+1) (fun i => ((m:ℝ)+1-i)*f i) p = ((m:ℝ)+1)*(1-p)*B m f p := by
  induction m generalizing f with
  | zero => simp [bs,b0]
  | succ m ih =>
    have e : (fun i : ℕ => (((m+1:ℕ):ℝ)+1-i)*f i) =
        (fun i : ℕ => ((m:ℝ)+1-i)*f i+f i) := by funext i; push_cast; ring
    have e' : (fun i : ℕ => (((m+1:ℕ):ℝ)+1-((i+1:ℕ):ℝ))*f (i+1)) =
        (fun i : ℕ => ((m:ℝ)+1-i)*f (i+1)) := by funext i; push_cast; ring
    rw [bs (m+1), e', e, b_sum B b0 bs, ih f, ih (fun i => f (i+1)), bs m f]
    push_cast
    ring

private lemma b_bound (m : ℕ) (f : ℕ → ℝ) (c p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : ∀ i ≤ m, c ≤ f i) : c ≤ B m f p := by
  induction m generalizing f with
  | zero => rw [b0]; exact h 0 le_rfl
  | succ m ih =>
    rw [bs]
    have u := ih f (fun i hi => h i (by omega))
    have v := ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    nlinarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hp.2.le),
      mul_le_mul_of_nonneg_left v hp.1.le]

/-- A local three-layer lower bound on the second differences of the loss
gives the desired sign of the second derivative without a bias parameter. -/
theorem layer_test (m : ℕ) (f : ℕ → ℝ)
    (h : ∀ i, 1 ≤ i → i < m →
      -(m:ℝ) ≤ (i:ℝ)*((m:ℝ)-i)*((f (i+1)-f i)-(f i-f (i-1)))) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun p => (m:ℝ)*Real.binEntropy p-B m f p) := by
  apply b_concavity B b0 bs
  intro p hp
  match m with
  | 0 =>
    rw [show B 0 f = fun _ => f 0 from funext (b0 _)]
    simp
  | 1 =>
    rw [funext (b_delta B b0 bs 0 f), show B 0 _ = fun _ => f 1-f 0 from
      funext (b0 (fun i => f (i+1)-f i))]
    simp
  | m+2 =>
    let g := fun i => (f (i+2)-f (i+1))-(f (i+1)-f i)
    have hb := b_bound B b0 bs (m+2)
      (fun i => (i:ℝ)*(((m:ℝ)+1-(↑(i-1:ℕ)))*g (i-1))) (-((m+2:ℕ):ℝ)) p hp
    have hh : ∀ i ≤ m+2, -((m+2:ℕ):ℝ) ≤ (i:ℝ)*(((m:ℝ)+1-(↑(i-1:ℕ)))*g (i-1)) := by
      intro i hi
      rcases i with _ | j
      · simp; linarith [Nat.cast_nonneg (α:=ℝ) m]
      rcases hi.eq_or_lt with he|hl
      · have he' : j=m+1 := by omega
        rw [he']
        simp; linarith [Nat.cast_nonneg (α:=ℝ) m]
      · have hu := h (j+1) (by omega) hl
        simp only [Nat.add_sub_cancel, g, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hu ⊢
        linarith only [hu]
    specialize hb hh
    rw [b_up B b0 bs (m+1) (fun i => ((m:ℝ)+1-i)*g i),
      b_down B b0 bs m g] at hb
    rw [b_delta_two B b0 bs]
    dsimp only [g] at hb
    push_cast at hb ⊢
    linarith only [hb]

end Bernstein

/-! Count the paths to each bin by the number of left choices. -/

private lemma split_row (m : ℕ) (u v w : ℕ → ℕ)
    (h0 : w 0 = v 0) (hs : ∀ i, w (i+1) = u i+v (i+1)) (hv : v (m+1) = 0)
    (t : ℕ → ℝ) :
    (∑ i ∈ Finset.range (m+2), (w i:ℝ)*t i) =
      (∑ i ∈ Finset.range (m+1), (u i:ℝ)*t (i+1)) +
      ∑ i ∈ Finset.range (m+1), (v i:ℝ)*t i := by
  have he : (∑ i ∈ Finset.range (m+1), (v (i+1):ℝ)*t (i+1))+(v 0:ℝ)*t 0 =
      ∑ i ∈ Finset.range (m+1), (v i:ℝ)*t i := by
    rw [← Finset.sum_range_succ' (fun i => (v i:ℝ)*t i), Finset.sum_range_succ, hv]
    simp
  rw [Finset.sum_range_succ' (fun i => (w i:ℝ)*t i) (m+1)]
  simp only [hs, h0, Nat.cast_add, add_mul, Finset.sum_add_distrib, add_assoc, he]

private lemma split_mass (m : ℕ) (u v w : ℕ → ℕ)
    (h0 : w 0 = v 0) (hs : ∀ i, w (i+1) = u i+v (i+1)) (hv : v (m+1) = 0)
    (p : ℝ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (m+2), (w i:ℝ)*(p^i*(1-p)^(m+1-i)*f i)) =
      (1-p)*(∑ i ∈ Finset.range (m+1), (v i:ℝ)*(p^i*(1-p)^(m-i)*f i)) +
      p*(∑ i ∈ Finset.range (m+1), (u i:ℝ)*(p^i*(1-p)^(m-i)*f (i+1))) := by
  rw [split_row m u v w h0 hs hv, add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show m+1-i=m-i+1 by omega, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_sub_add_right, pow_succ]
    ring

private lemma bernstein_exists :
    ∃ B : ℕ → (ℕ → ℝ) → ℝ → ℝ, (∀ f p, B 0 f p = f 0) ∧
      (∀ m f p, B (m+1) f p = (1-p)*B m f p+p*B m (fun i => f (i+1)) p) ∧
      ∀ m f p, B m f p =
        ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(p^k*(1-p)^(m-k)*f k) := by
  refine ⟨fun m f p => ∑ k ∈ Finset.range (m+1),
    (m.choose k:ℝ)*(p^k*(1-p)^(m-k)*f k), ?_,?_, fun _ _ _ => rfl⟩
  · intro f p; simp
  · intro m f p
    exact split_mass m m.choose m.choose (m+1).choose (by simp) (Nat.choose_succ_succ m)
      (Nat.choose_eq_zero_of_lt (by omega)) p f

section Paths

variable (a : ℕ → ℕ) (ha : StrictMono a) (start : a 0=2)
  (C : ℕ → ℕ → ℕ → ℕ)
  (c0 : ∀ k i, C 0 k i = if (k=1 ∧ i=0) ∨ (k=0 ∧ i=1) then 1 else 0)
  (cs : ∀ j k i, C (j+1) k i =
    (if 0 < k ∧ i < a j then C j (k-1) i else 0) +
    (if a (j+1)-a j ≤ i then C j k (i-(a (j+1)-a j)) else 0))

include c0 cs

private lemma count_support (n k i : ℕ) (h : n+1<k) : C n k i = 0 := by
  induction n generalizing k i with
  | zero => rw [c0]; split <;> omega
  | succ n ih =>
    rw [cs, ih (k-1) i (by omega), ih k _ (by omega)]
    simp

include ha start in
theorem count_total (n k : ℕ) :
    ∑ i ∈ Finset.range (a n), C n k i = (n+1).choose k := by
  induction n generalizing k with
  | zero =>
    rw [start]
    match k with
    | 0 => simp [c0]
    | 1 => simp [c0]
    | k+2 => simp [c0, Nat.choose_eq_zero_of_lt (show 0+1 < k+2 by omega)]
  | succ j ih =>
    let d := a (j+1)-a j
    have len : d+a j=a (j+1) := Nat.sub_add_cancel (ha.monotone (Nat.le_succ j))
    simp only [cs, Finset.sum_add_distrib]
    have right : (∑ i ∈ Finset.range (a (j+1)), if d ≤ i then C j k (i-d) else 0) =
        (j+1).choose k := by
      rw [← len, Finset.sum_range_add]
      have z : (∑ i ∈ Finset.range d, if d ≤ i then C j k (i-d) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact if_neg (not_le.mpr (Finset.mem_range.mp hi))
      simp [z, ih]
    rw [right]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      congr 1
      rw [← ih k]
      have len' : a (j+1)=a j+d := by omega
      rw [len', Finset.sum_range_add]
      have l : (∑ i ∈ Finset.range (a j), if 0 < k+1 ∧ i < a j then
          C j (k+1-1) i else 0) = ∑ i ∈ Finset.range (a j), C j k i := by
        exact Finset.sum_congr rfl fun i hi => if_pos ⟨Nat.succ_pos _,Finset.mem_range.mp hi⟩
      rw [l]
      simp

include ha start in
theorem count_mass (n i : ℕ) (p : ℝ) (hi : i < a n) :
    mass a p n i = ∑ k ∈ Finset.range (n+2), (C n k i:ℝ)*(p^k*(1-p)^(n+1-k)) := by
  induction n generalizing i with
  | zero =>
    rw [start] at hi
    interval_cases i <;> norm_num [mass,c0,Finset.sum_range_succ]
  | succ n ih =>
    let d := a (n+1)-a n
    let u (k : ℕ) := if i < a n then C n k i else 0
    let v (k : ℕ) := if d ≤ i then C n k (i-d) else 0
    let w (k : ℕ) := C (n+1) k i
    have eq := split_mass (n+1) u v w (by simp [w,v,cs,d])
      (by intro k; simp [w,u,v,cs,d])
      (by simp [v,count_support a C c0 cs n (n+2) (i-d) (by omega)]) p (fun _ => 1)
    simp only [mul_one] at eq
    rw [eq, mass]
    have len : d+a n=a (n+1) := Nat.sub_add_cancel (ha.monotone (Nat.le_succ n))
    have l : (if i < a n then mass a p n i else 0) =
        ∑ k ∈ Finset.range (n+2), (u k:ℝ)*(p^k*(1-p)^(n+1-k)) := by
      by_cases hl : i < a n
      · simp only [u,if_pos hl,ih i hl]
      · simp [u,hl]
    have r : (if d ≤ i ∧ i < a (n+1) then mass a p n (i-d) else 0) =
        ∑ k ∈ Finset.range (n+2), (v k:ℝ)*(p^k*(1-p)^(n+1-k)) := by
      by_cases hr : d ≤ i
      · simp only [v,if_pos hr,if_pos (And.intro hr hi),ih (i-d) (by omega)]
      · simp [v,hr]
    rw [l,r,add_comm]

end Paths

/-! Loss from collisions within a layer. -/

private lemma phi_product (x y : ℝ) :
    x*y*Real.log (x*y) = y*(x*Real.log x)+x*(y*Real.log y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_mul hx hy]
  ring

private lemma path_entropy (m : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
      (p^k*(1-p)^(m-k)*Real.log (p^k*(1-p)^(m-k)))) = -(m:ℝ)*Real.binEntropy p := by
  induction m with
  | zero => simp
  | succ m ih =>
    let t (k : ℕ) := p^k*(1-p)^(m-k)
    have one : (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*t k) = 1 := by
      rw [← show (p+(1-p))^m = 1 by rw [show p+(1-p)=1 by ring,one_pow], add_pow]
      exact Finset.sum_congr rfl fun i _ => by dsimp [t]; ring
    rw [split_row m m.choose m.choose (m+1).choose (by simp) (Nat.choose_succ_succ m)
      (Nat.choose_eq_zero_of_lt (by omega)), ← Finset.sum_add_distrib]
    calc
      _ = ∑ k ∈ Finset.range (m+1), ((m.choose k:ℝ)*(t k*Real.log (t k))-
          (m.choose k:ℝ)*t k*Real.binEntropy p) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi' := Finset.mem_range.mp hi
            rw [show p^(i+1)*(1-p)^(m+1-(i+1))=t i*p by
                  dsimp [t]; rw [Nat.add_sub_add_right,pow_succ];ring,
                show p^i*(1-p)^(m+1-i)=t i*(1-p) by
                  dsimp [t]; rw [show m+1-i=m-i+1 by omega,pow_succ];ring,
                phi_product (t i) p, phi_product (t i) (1-p)]
            simp only [Real.binEntropy,Real.log_inv]
            ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,one,ih,Nat.cast_succ]
        ring

private lemma one_layer (m : ℕ) (c : ℕ → ℕ) (t : ℕ → ℝ)
    (pure : ∀ k ≤ m, ∀ j ≤ m, c k ≠ 0 → c j ≠ 0 → k = j) :
    (∑ k ∈ Finset.range (m+1), (c k:ℝ)*t k) *
      Real.log (∑ k ∈ Finset.range (m+1), (c k:ℝ)*t k) =
    ∑ k ∈ Finset.range (m+1), ((c k:ℝ)*t k*Real.log ((c k:ℝ)*t k)) := by
  by_cases h : ∃ k ≤ m, c k ≠ 0
  · obtain ⟨k,hk,hc⟩ := h
    have hz (j : ℕ) (hj : j ∈ Finset.range (m+1)) (hj' : j≠k) : c j = 0 := by
      by_contra hn
      exact hj' (pure j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) k hk hn hc)
    have hmem : k ∈ Finset.range (m+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single_of_mem k hmem (fun j hj hj' => by simp [hz j hj hj']),
      Finset.sum_eq_single_of_mem k hmem (fun j hj hj' => by simp [hz j hj hj'])]
  · push Not at h
    have h₁ (j : ℕ) (hj : j ∈ Finset.range (m+1)) := h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [Finset.sum_eq_zero (fun j hj => by simp [h₁ j hj]),
      Finset.sum_eq_zero (fun j hj => by simp [h₁ j hj])]
    simp

section Layers

variable (m r : ℕ) (C : ℕ → ℕ → ℕ)
  (total : ∀ k, ∑ i ∈ Finset.range r, C k i = m.choose k)
  (flat : ∀ i < r, ∀ k ≤ m, ∀ j ≤ m, C k i ≠ 0 → C j i ≠ 0 → k=j)

include total in
private lemma sum_column (k : ℕ) (hk : k ≤ m) (t : ℝ) :
    (∑ i ∈ Finset.range r, (C k i:ℝ)*t*Real.log ((C k i:ℝ)*t)) =
      (m.choose k:ℝ)*(t*Real.log t) +
      (m.choose k:ℝ)*(t*((∑ i ∈ Finset.range r, (C k i:ℝ)*Real.log (C k i))/(m.choose k:ℝ))) := by
  have ht : (∑ i ∈ Finset.range r, (C k i:ℝ)) = (m.choose k:ℝ) := by
    exact_mod_cast total k
  have hz : (m.choose k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  simp only [phi_product (↑(C k _)) t, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ht]
  field_simp
  ring

include total flat in
theorem layer_expansion (p : ℝ) :
    let u (i : ℕ) := ∑ k ∈ Finset.range (m+1), (C k i:ℝ)*(p^k*(1-p)^(m-k));
    let l (k : ℕ) := (∑ i ∈ Finset.range r, (C k i:ℝ)*Real.log (C k i))/(m.choose k:ℝ);
    -(∑ i ∈ Finset.range r, u i*Real.log (u i)) =
      (m:ℝ)*Real.binEntropy p -
        ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(p^k*(1-p)^(m-k)*l k) := by
  intro u l
  let t (k : ℕ) := p^k*(1-p)^(m-k)
  have e : (∑ i ∈ Finset.range r, u i*Real.log (u i)) =
      ∑ i ∈ Finset.range r, ∑ k ∈ Finset.range (m+1),
        (C k i:ℝ)*t k*Real.log ((C k i:ℝ)*t k) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact one_layer m (fun k => C k i) t (flat i (Finset.mem_range.mp hi))
  rw [e,Finset.sum_comm]
  have f : (∑ k ∈ Finset.range (m+1), ∑ i ∈ Finset.range r,
      (C k i:ℝ)*t k*Real.log ((C k i:ℝ)*t k)) =
      ∑ k ∈ Finset.range (m+1), ((m.choose k:ℝ)*(t k*Real.log (t k)) +
        (m.choose k:ℝ)*(t k*l k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact sum_column m r C total k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) (t k)
  rw [f,Finset.sum_add_distrib,path_entropy]
  dsimp only [t]
  ring

private lemma loss_nonneg (k : ℕ) :
    0 ≤ (∑ i ∈ Finset.range r, (C k i:ℝ)*Real.log (C k i))/(m.choose k:ℝ) := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i _
  by_cases h : C k i = 0
  · simp [h]
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)))

include total in
private lemma four_implies_small (h : ∀ i < r, ∀ k ≤ m, C k i ≤ 4) (k : ℕ) (hk : k ≤ m) :
    (∑ i ∈ Finset.range r, (C k i:ℝ)*Real.log (C k i))/(m.choose k:ℝ) ≤ 7/5 := by
  have hc : 0 < (m.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have ht : (∑ i ∈ Finset.range r, (C k i:ℝ)) = (m.choose k:ℝ) := by
    exact_mod_cast total k
  rw [div_le_iff₀ hc,← ht, mul_comm (7/5:ℝ), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hz : C k i = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hpos : 0 < (C k i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hle : (C k i:ℝ) ≤ (2:ℝ)^2 := by
    rw [show (2:ℝ)^2=4 by norm_num]
    exact_mod_cast h i (Finset.mem_range.mp hi) k hk
  apply (Real.log_le_log hpos hle).trans
  rw [Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

end Layers

/-! Sampling from a finite population. A word with k left choices can be
labelled in (x)_k (y)_{m-k} ways using distinct labels from the two urns. -/

private lemma falling_step (x k : ℕ) :
    (x.descFactorial (k+1) : ℝ) = ((x:ℝ)-k)*x.descFactorial k := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt k x with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    simp

private lemma falling_total (x y m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (m.choose i:ℝ)*
      ((x.descFactorial i:ℝ)*y.descFactorial (m-i))) = (x+y).descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [falling_step (x+y),← ih, Finset.mul_sum, Nat.cast_add]
    rw [split_row m m.choose m.choose (m+1).choose (by simp) (Nat.choose_succ_succ m)
      (Nat.choose_eq_zero_of_lt (by omega)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Nat.add_sub_add_right,show m+1-i=m-i+1 by omega,
      falling_step x,falling_step y,Nat.cast_sub hi']
    ring

private lemma urn_total (m r : ℕ) (C : ℕ → ℕ → ℕ)
    (total : ∀ k, ∑ i ∈ Finset.range r, C k i = m.choose k) (D j : ℕ) (hj : j ≤ D) :
    let c (i : ℕ) := ∑ k ∈ Finset.range (m+1),
      C k i * (j.descFactorial k * (D-j).descFactorial (m-k));
    ∑ i ∈ Finset.range r, (c i:ℝ) = (D.descFactorial m:ℝ) := by
  intro c
  dsimp only [c]
  simp only [Nat.cast_sum,Nat.cast_mul]
  rw [Finset.sum_comm]
  have h (k : ℕ) : (∑ i ∈ Finset.range r, (C k i:ℝ)) = (m.choose k:ℝ) := by
    exact_mod_cast total k
  simp only [← Finset.sum_mul,h]
  rw [falling_total, Nat.add_sub_of_le hj]

private lemma product_positive (c : ℕ → ℕ) (r : ℕ) :
    0 < ∏ i ∈ Finset.range r, c i ^ c i := by
  apply Finset.prod_pos
  intro i _
  by_cases h : c i = 0
  · simp [h]
  · exact pow_pos (Nat.pos_of_ne_zero h) _

private lemma entropy_product (r : ℕ) (c : ℕ → ℕ) {T : ℝ} (hT : 0 < T)
    (total : ∑ i ∈ Finset.range r, (c i:ℝ) = T) :
    T * (-(∑ i ∈ Finset.range r, ((c i:ℝ)/T)*Real.log ((c i:ℝ)/T))) =
      T*Real.log T - Real.log ((∏ i ∈ Finset.range r, c i ^ c i : ℕ):ℝ) := by
  have h (i : ℕ) : ((c i:ℝ)^c i) ≠ 0 := by
    by_cases e : c i = 0
    · simp [e]
    · exact pow_ne_zero _ (by exact_mod_cast e)
  rw [Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [Real.log_prod (fun i _ => h i)]
  conv_rhs => lhs; lhs; rw [← total]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_pow]
  by_cases hz : c i = 0
  · simp [hz]
  rw [Real.log_div (by exact_mod_cast hz) hT.ne']
  field_simp
  ring

private lemma urn_step (r : ℕ) (c : ℕ → ℕ → ℕ) (D j : ℕ) {T : ℝ} (hT : 0<T)
    (total : ∀ k ≤ D, ∑ i ∈ Finset.range r, (c k i:ℝ) = T)
    (hj : j+2 ≤ D)
    (h : (∏ i ∈ Finset.range r, c (j+1) i ^ c (j+1) i)^2 ≤
      (∏ i ∈ Finset.range r, c j i ^ c j i) *
      (∏ i ∈ Finset.range r, c (j+2) i ^ c (j+2) i)) :
    let F (k : ℕ) := -(∑ i ∈ Finset.range r, ((c k i:ℝ)/T)*Real.log ((c k i:ℝ)/T))
    F j+F (j+2) ≤ 2*F (j+1) := by
  intro F
  let P (k : ℕ) : ℝ := ((∏ i ∈ Finset.range r, c k i ^ c k i : ℕ):ℝ)
  have pos (k : ℕ) : 0 < P k := by dsimp only [P]; exact_mod_cast product_positive (c k) r
  have hn : P (j+1)^2 ≤ P j*P (j+2) := by
    dsimp only [P]
    exact_mod_cast h
  have hl := Real.log_le_log (pow_pos (pos (j+1)) 2) hn
  rw [Real.log_pow,Real.log_mul (pos j).ne' (pos (j+2)).ne'] at hl
  push_cast at hl
  have e (k : ℕ) (hk : k ≤ D) : T*F k=T*Real.log T-Real.log (P k) :=
    entropy_product r (c k) hT (total k hk)
  apply le_of_mul_le_mul_left _ hT
  linarith only [hl,e j (by omega),e (j+1) (by omega),e (j+2) hj]

/-- Adjacent comparisons imply the chord inequality on every integer interval. -/
theorem discrete_chord (f : ℕ → ℝ) (N : ℕ)
    (hd : ∀ i, i+2 ≤ N → f i+f (i+2) ≤ 2*f (i+1))
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ N) :
    ((k:ℝ)-j)*f i + ((j:ℝ)-i)*f k ≤ ((k:ℝ)-i)*f j := by
  rcases hjk.eq_or_lt with he|hl
  · subst k; exact le_of_eq (by ring)
  let d (r : ℕ) := f (r+1)-f r
  have dec (x y : ℕ) (hxy : x ≤ y) (hy : y<N) : d y ≤ d x := by
    induction y,hxy using Nat.le_induction with
    | base => exact le_rfl
    | succ y h ih =>
      apply le_trans _ (ih (by omega))
      dsimp [d]
      linarith only [hd y (by omega)]
  have left (b : ℕ) (hib : i ≤ b) (hb : b ≤ j) :
      ((b:ℝ)-i)*d j ≤ f b-f i := by
    induction b,hib using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      have ht := dec b j (by omega) (by omega)
      have he : f (b+1)=f b+d b := by dsimp [d];ring
      push_cast
      linarith only [ht,he,ih (by omega)]
  have right (b : ℕ) (hjb : j ≤ b) (hb : b ≤ k) :
      f b-f j ≤ ((b:ℝ)-j)*d j := by
    induction b,hjb using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      have ht := dec j b h (by omega)
      have he : f (b+1)=f b+d b := by dsimp [d];ring
      push_cast
      linarith only [ht,he,ih (by omega)]
  have a : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij)
  have b : 0 ≤ (k:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hl.le)
  linarith only [mul_le_mul_of_nonneg_left (left j hij le_rfl) b,
    mul_le_mul_of_nonneg_left (right k hl.le le_rfl) a]

private lemma falling_limit (s : ℕ → ℕ) (x : ℝ)
    (hs : Tendsto (fun D => (s D:ℝ)/D) atTop (𝓝 x)) (k : ℕ) :
    Tendsto (fun D => ((s D).descFactorial k:ℝ)/(D:ℝ)^k) atTop (𝓝 (x^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : Tendsto (fun D : ℕ => (k:ℝ)/D) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have he := (hs.sub hz).mul ih
    rw [sub_zero,← pow_succ'] at he
    apply he.congr'
    filter_upwards with D
    rw [falling_step, ← sub_div, div_mul_div_comm, pow_succ' (D:ℝ)]

private lemma grid_ratio (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    Tendsto (fun D : ℕ => (⌊x*(D:ℝ)⌋₊:ℝ)/D) atTop (𝓝 x) ∧
    Tendsto (fun D : ℕ => ((D-⌊x*(D:ℝ)⌋₊:ℕ):ℝ)/D) atTop (𝓝 (1-x)) := by
  have h : Tendsto (fun D : ℕ => (⌊x*(D:ℝ)⌋₊:ℝ)/D) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx.1).comp tendsto_natCast_atTop_atTop
  refine ⟨h,(h.const_sub 1).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with D hD
  have hu : ⌊x*(D:ℝ)⌋₊ ≤ D := Nat.floor_le_of_le
    (by nlinarith [hx.2,Nat.cast_nonneg (α:=ℝ) D])
  have hd : (D:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hu, sub_div, div_self hd]

private lemma urn_limit_atom (m : ℕ) (c : ℕ → ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    let j (D : ℕ) := ⌊x*(D:ℝ)⌋₊
    let A (D : ℕ) := ∑ k ∈ Finset.range (m+1), c k *
      ((j D).descFactorial k * (D-j D).descFactorial (m-k))
    Tendsto (fun D => (A D:ℝ)/D.descFactorial m) atTop
      (𝓝 (∑ k ∈ Finset.range (m+1), (c k:ℝ)*(x^k*(1-x)^(m-k)))) := by
  intro j A
  obtain ⟨hl,hr⟩ := grid_ratio x hx
  have hd : Tendsto (fun D : ℕ => (D:ℝ)/D) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with D hD
    exact (div_self (by positivity : (D:ℝ) ≠ 0)).symm
  have ht := falling_limit (fun D => D) 1 hd m
  rw [one_pow] at ht
  have hn : Tendsto (fun D => (A D:ℝ)/(D:ℝ)^m) atTop
      (𝓝 (∑ k ∈ Finset.range (m+1), (c k:ℝ)*(x^k*(1-x)^(m-k)))) := by
    simp only [A,Nat.cast_sum,Nat.cast_mul,Finset.sum_div]
    apply tendsto_finsetSum
    intro k hk
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h := ((falling_limit j x hl k).mul
      (falling_limit (fun D => D-j D) (1-x) hr (m-k))).const_mul (c k:ℝ)
    apply h.congr'
    filter_upwards with D
    rw [div_mul_div_comm,← pow_add, Nat.add_sub_of_le hle,← mul_div_assoc]
  have h := hn.div ht one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with D hD
  exact div_div_div_cancel_right₀ (by positivity : (D:ℝ)^m ≠ 0) _ _

private lemma grid_half (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) (D : ℕ) :
    ⌊x*(D:ℝ)⌋₊ ≤ D/2 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0<2)]
  have h := Nat.floor_le (mul_nonneg hx.1 (Nat.cast_nonneg (α:=ℝ) D))
  have hw : (⌊x*(D:ℝ)⌋₊:ℝ)*2 ≤ D := by
    nlinarith only [h, mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α:=ℝ) D)]
  exact_mod_cast hw

/-- The approximating laws need only satisfy adjacent comparisons for an
unbounded sequence of population sizes. No rate of approximation is needed. -/
theorem grid_concavity (f : ℝ → ℝ) (F : ℕ → ℕ → ℝ)
    (ht : ∀ x ∈ Icc (0:ℝ) (1/2),
      Tendsto (fun D : ℕ => F D ⌊x*(D:ℝ)⌋₊) atTop (𝓝 (f x)))
    (hd : ∀ N : ℕ, ∃ D ≥ N, ∀ j, j+2 ≤ D/2 → F D j+F D (j+2) ≤ 2*F D (j+1)) :
    ConcaveOn ℝ (Icc (0:ℝ) (1/2)) f := by
  choose s hs hstep using hd
  have htop : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  apply concaveOn_of_slope_anti_adjacent (convex_Icc _ _)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Icc (0:ℝ) (1/2) := ⟨hx.1.trans hxy.le,hyz.le.trans hz.2⟩
  have tx := (grid_ratio x hx).1.comp htop
  have ty := (grid_ratio y hy).1.comp htop
  have tz := (grid_ratio z hz).1.comp htop
  have h : (z-y)*f x + (y-x)*f z ≤ (z-x)*f y := by
    apply le_of_tendsto_of_tendsto
      (((tz.sub ty).mul ((ht x hx).comp htop)).add
        ((ty.sub tx).mul ((ht z hz).comp htop)))
      ((tz.sub tx).mul ((ht y hy).comp htop))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hp : 0 < (s N:ℝ) := by exact_mod_cast (show 0 < s N from hN.trans (hs N))
    have ho (a b : ℝ) (hab : a<b) :
        ⌊a*(s N:ℝ)⌋₊ ≤ ⌊b*(s N:ℝ)⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hab.le hp.le)
    have hch := discrete_chord (F (s N)) (s N/2) (hstep N) _ _ _
      (ho x y hxy) (ho y z hyz) (grid_half z hz _)
    dsimp only [Function.comp_apply]
    rw [← sub_div,← sub_div,← sub_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_mul_eq_mul_div,← add_div,div_le_div_iff_of_pos_right hp]
    exact hch
  rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)]
  linarith only [h]

/-- A finite urn test for a table of layer counts. The hypothesis contains
only natural numbers. It permits a different unbounded subsequence for each
table, and is needed below only when the layers have overlapping images. -/
theorem urn_concavity (m r : ℕ) (C : ℕ → ℕ → ℕ)
    (total : ∀ k, ∑ i ∈ Finset.range r, C k i = m.choose k)
    (test :
      let U (D j i : ℕ) := ∑ k ∈ Finset.range (m+1),
        C k i * (j.descFactorial k * (D-j).descFactorial (m-k))
      let P (D j : ℕ) := ∏ i ∈ Finset.range r, U D j i ^ U D j i
      ∀ N : ℕ, ∃ D ≥ N, ∀ j, j+2 ≤ D/2 → P D (j+1)^2 ≤ P D j * P D (j+2)) :
    let u (p : ℝ) (i : ℕ) := ∑ k ∈ Finset.range (m+1), (C k i:ℝ)*(p^k*(1-p)^(m-k))
    ConcaveOn ℝ (Icc (0:ℝ) (1/2)) (fun p => -(∑ i ∈ Finset.range r, u p i*Real.log (u p i))) := by
  intro u
  let U (D j i : ℕ) := ∑ k ∈ Finset.range (m+1),
    C k i * (j.descFactorial k * (D-j).descFactorial (m-k))
  let q (D j i : ℕ) := (U D j i:ℝ)/D.descFactorial m
  let F (D j : ℕ) := -(∑ i ∈ Finset.range r, q D j i*Real.log (q D j i))
  apply grid_concavity _ F
  · intro x hx
    apply Tendsto.neg
    apply tendsto_finsetSum
    intro i _
    have hi : Tendsto (fun D : ℕ => q D ⌊x*(D:ℝ)⌋₊ i) atTop (𝓝 (u x i)) :=
      urn_limit_atom m (fun k => C k i) x hx
    exact (Real.continuous_mul_log.tendsto _).comp hi
  · intro N
    obtain ⟨D,hD,h⟩ := test (N+m)
    refine ⟨D,by omega,?_⟩
    intro j hj
    have ht : (0:ℝ) < D.descFactorial m := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : m ≤ D))
    exact urn_step r (U D) D j ht (urn_total m r C total D) (by omega) (h j hj)

section Application

variable (a : ℕ → ℕ) (ha : StrictMono a) (start : a 0=2)
  (C : ℕ → ℕ → ℕ → ℕ)
  (c0 : ∀ k i, C 0 k i = if (k=1 ∧ i=0) ∨ (k=0 ∧ i=1) then 1 else 0)
  (cs : ∀ j k i, C (j+1) k i =
    (if 0 < k ∧ i < a j then C j (k-1) i else 0) +
    (if a (j+1)-a j ≤ i then C j k (i-(a (j+1)-a j)) else 0))
  (n : ℕ)

include ha start c0 cs

private lemma count_entropy (p : ℝ) :
    let u (i : ℕ) := ∑ k ∈ Finset.range (n+2), (C n k i:ℝ)*(p^k*(1-p)^(n+1-k));
    entropy a n p = -(∑ i ∈ Finset.range (a n), u i * Real.log (u i)) := by
  intro u
  unfold entropy
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [count_mass a ha start C c0 cs n i p (Finset.mem_range.mp hi)]

/-- If a bin identifies the number of left choices, the entropy loss is a
Bernstein polynomial. Either the uniform range estimate or local differences
of its coefficients suffice. -/
theorem separated
    (flat : ∀ i < a n, ∀ k ≤ n+1, ∀ j ≤ n+1, C n k i ≠ 0 → C n j i ≠ 0 → k=j)
    (h :
      let l (k : ℕ) := (∑ i ∈ Finset.range (a n), (C n k i:ℝ)*Real.log (C n k i)) /
        ((n+1).choose k:ℝ)
      (∀ k ≤ n+1, l k ≤ 7/5) ∨
      (∀ k, 1 ≤ k → k < n+1 → -((n+1:ℕ):ℝ) ≤
        (k:ℝ)*(((n+1:ℕ):ℝ)-k)*((l (k+1)-l k)-(l k-l (k-1))))) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (entropy a n) := by
  obtain ⟨B,b0,bs,expansion⟩ := bernstein_exists
  let l (k : ℕ) := (∑ i ∈ Finset.range (a n), (C n k i:ℝ)*Real.log (C n k i)) /
    ((n+1).choose k:ℝ)
  have total := count_total a ha start C c0 cs n
  have he : entropy a n = fun p => ((n+1:ℕ):ℝ)*Real.binEntropy p - B (n+1) l p := by
    funext p
    rw [count_entropy a ha start C c0 cs n p,expansion]
    exact layer_expansion (n+1) (a n) (C n) total flat p
  rw [he]
  rcases h with small|localTest
  · exact small_loss B b0 bs _ l (fun k hk =>
      ⟨loss_nonneg (n+1) (a n) (C n) k,small k hk⟩)
  · exact layer_test B b0 bs (n+1) l localTest

/-- Unconditional at any stage with no mixed layers and at most four paths
to each bin. No restriction on the width of the construction is needed. -/
theorem four_paths
    (flat : ∀ i < a n, ∀ k ≤ n+1, ∀ j ≤ n+1, C n k i ≠ 0 → C n j i ≠ 0 → k=j)
    (few : ∀ i < a n, ∀ k ≤ n+1, C n k i ≤ 4) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (entropy a n) :=
  separated a ha start C c0 cs n flat (Or.inl
    (four_implies_small (n+1) (a n) (C n) (count_total a ha start C c0 cs n) few))

end Application

private lemma log_ratio (m k : ℕ) (hk : k < m) :
    Real.log (m.choose (k+1)) - Real.log (m.choose k) =
      Real.log ((m:ℝ)-k) - Real.log ((k:ℝ)+1) := by
  have h : (m.choose (k+1):ℝ) * ((k:ℝ)+1) = (m.choose k:ℝ) * ((m:ℝ)-k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq m k
  have h1 : 0 < (m.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h0 : 0 < (m.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hm : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have l := congrArg Real.log h
  rw [Real.log_mul h1.ne' (by positivity),Real.log_mul h0.ne' hm.ne'] at l
  linarith only [l]

private lemma log_gap {x : ℝ} (hx : 0 < x) :
    x*(Real.log (x+1)-Real.log x) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < x+1) hx)
  rw [Real.log_div (by positivity) hx.ne'] at h
  calc
    _ ≤ x*((x+1)/x-1) := mul_le_mul_of_nonneg_left h hx.le
    _ = 1 := by field_simp; ring

/-- At a layer where the entropy of the uniform fixed-size sum is discretely
concave, the three-layer loss inequality is automatic. In particular this
covers the binomial profile with arbitrary multiplicities. -/
theorem layer_entropy_test (m k : ℕ) (f : ℕ → ℝ) (h₀ : 1 ≤ k) (hk : k < m)
    (h : (Real.log (m.choose (k-1))-f (k-1)) + (Real.log (m.choose (k+1))-f (k+1)) ≤
      2*(Real.log (m.choose k)-f k)) :
    -(m:ℝ) ≤ (k:ℝ)*((m:ℝ)-k)*((f (k+1)-f k)-(f k-f (k-1))) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast h₀
  have hm : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have e := log_ratio m (k-1) (by omega)
  rw [Nat.sub_add_cancel h₀,Nat.cast_sub h₀,Nat.cast_one,sub_add_cancel,
    show (m:ℝ)-(k-1)=(m:ℝ)-k+1 by ring] at e
  have hdiff : -(Real.log ((k:ℝ)+1)-Real.log k) -
      (Real.log ((m:ℝ)-k+1)-Real.log ((m:ℝ)-k)) ≤ (f (k+1)-f k)-(f k-f (k-1)) := by
    linarith only [h,e,log_ratio m k hk]
  apply le_trans _ (mul_le_mul_of_nonneg_left hdiff (mul_nonneg hk'.le hm.le))
  linarith only [mul_le_mul_of_nonneg_left (log_gap hk') hm.le,
    mul_le_mul_of_nonneg_left (log_gap hm) hk'.le]

section UnitWeights

variable (a : ℕ → ℕ) (ha : StrictMono a) (start : a 0=2)
  (C : ℕ → ℕ → ℕ → ℕ)
  (c0 : ∀ k i, C 0 k i = if (k=1 ∧ i=0) ∨ (k=0 ∧ i=1) then 1 else 0)
  (cs : ∀ j k i, C (j+1) k i =
    (if 0 < k ∧ i < a j then C j (k-1) i else 0) +
    (if a (j+1)-a j ≤ i then C j k (i-(a (j+1)-a j)) else 0))

include c0 cs

private lemma unit_support (n : ℕ) (unit : ∀ j ≤ n, a j = j+2)
    (k i : ℕ) (hc : C n k i ≠ 0) : i+k=n+1 := by
  induction n generalizing k i with
  | zero =>
    rw [c0] at hc
    split at hc <;> omega
  | succ n ih =>
    have u : ∀ j ≤ n, a j=j+2 := fun j hj => unit j (by omega)
    have hd : a (n+1)-a n=1 := by rw [u n le_rfl,unit _ le_rfl];omega
    rw [cs,hd] at hc
    by_cases hl : 0 < k ∧ i < a n ∧ C n (k-1) i ≠ 0
    · have h := ih u (k-1) i hl.2.2
      omega
    · have hz : (if 0 < k ∧ i < a n then C n (k-1) i else 0) = 0 := by
        split
        · next h => by_contra hn; exact hl ⟨h.1,h.2,hn⟩
        · rfl
      rw [hz,zero_add] at hc
      split at hc
      · have h := ih u k (i-1) hc
        omega
      · contradiction

include ha start in
theorem unit_weights (n : ℕ) (unit : ∀ j ≤ n, a j = j+2) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (entropy a n) := by
  have supp := unit_support a C c0 cs n unit
  have hflat : ∀ i < a n, ∀ k ≤ n+1, ∀ j ≤ n+1, C n k i ≠ 0 → C n j i ≠ 0 → k=j := by
    intro i _ k _ j _ hk hj
    exact Nat.add_left_cancel ((supp k i hk).trans (supp j i hj).symm)
  apply separated a ha start C c0 cs n hflat
  right
  intro k hk hk'
  let l (j : ℕ) := (∑ i ∈ Finset.range (a n), (C n j i:ℝ)*Real.log (C n j i)) /
      ((n+1).choose j:ℝ)
  have he (j : ℕ) (hj : j ≤ n+1) : l j = Real.log ((n+1).choose j) := by
    have hm : n+1-j ∈ Finset.range (a n) := by
      rw [Finset.mem_range,unit n le_rfl]
      omega
    have z (i : ℕ) (h : i≠n+1-j) : C n j i = 0 := by
      by_contra hn
      have := supp j i hn
      omega
    have ht := count_total a ha start C c0 cs n j
    rw [Finset.sum_eq_single_of_mem _ hm (fun i _ h => z i h)] at ht
    have hc : (((n+1).choose j):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    dsimp only [l]
    rw [Finset.sum_eq_single_of_mem _ hm (fun i _ h => by simp [z i h]),ht]
    field_simp
  apply layer_entropy_test (n+1) k l hk hk'
  rw [he (k-1) (by omega),he (k+1) (by omega),he k (by omega)]
  simp

end UnitWeights


/-! The five three-bit classes and their curvature. -/


set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma shapes :
    let A (k i : ℕ) : ℕ := if (k=1 ∧ i=0) ∨ (k=0 ∧ i=1) then 1 else 0
    let V (x k i : ℕ) := (if 0<k ∧ i<2 then A (k-1) i else 0) +
      (if x-2 ≤ i then A k (i-(x-2)) else 0)
    let W (x y k i : ℕ) := (if 0<k ∧ i<x then V x (k-1) i else 0) +
      (if y-x ≤ i then V x k (i-(y-x)) else 0)
    ∀ b c : Fin 15, 3 ≤ b.val → b.val < c.val →
    let S := (Finset.range c.val).val.map
      (fun i => (W b c 0 i, W b c 1 i, W b c 2 i, W b c 3 i))
    let z (d : ℕ) := Multiset.replicate (c.val-d) (0,0,0,0)
    S = {(1,0,0,0),(0,0,0,1),(0,1,0,0),(0,1,0,0),(0,1,0,0),
      (0,0,1,0),(0,0,1,0),(0,0,1,0)} + z 8 ∨
    S = {(1,0,0,0),(0,0,0,1),(0,2,0,0),(0,1,0,0),(0,0,2,0),(0,0,1,0)} + z 6 ∨
    S = {(1,0,0,0),(0,0,0,1),(0,3,0,0),(0,0,3,0)} + z 4 ∨
    S = {(1,0,0,0),(0,0,0,1),(0,1,1,0),(0,1,0,0),(0,1,0,0),(0,0,1,0),(0,0,1,0)} + z 7 ∨
    S = {(1,0,0,0),(0,0,0,1),(0,1,1,0),(0,2,0,0),(0,0,2,0)} + z 5 := by
  dsimp only
  decide +kernel

/-- A loss of the form p(1-p) times an affine function of binary entropy.
The mixed case includes a carry between two adjacent layers. -/
theorem carry_loss (m a b : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (cap : 2*a+3*b ≤ 4*m) :
    ConcaveOn ℝ (Icc (0:ℝ) 1)
      (fun t => m*Real.binEntropy t-t*(1-t)*(a+b*Real.binEntropy t)) := by
  let H := Real.binEntropy
  let r (t : ℝ) := t*(1-t)
  let F (t : ℝ) := m*H t-r t*(a+b*H t)
  have hd (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : HasDerivAt H (deriv H p) p :=
    (Real.differentiableAt_binEntropy hp.1.ne' hp.2.ne).hasDerivAt
  have hr (p : ℝ) : HasDerivAt r (1-2*p) p := by
    have h := hasDerivAt_id' p
    rw [show 1-2*p=1*(1-p)+p*(-1) by ring]
    exact h.fun_mul (h.const_sub 1)
  have df (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
      HasDerivAt F (m*deriv H p-((1-2*p)*(a+b*H p)+r p*(b*deriv H p))) p :=
    ((hd p hp).const_mul m).fun_sub ((hr p).fun_mul (((hd p hp).const_mul b).const_add a))
  have dd (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (deriv F)
        (m*(-1/r p) - ((-(2:ℝ))*(a+b*H p) + (1-2*p)*(b*deriv H p) +
          ((1-2*p)*(b*deriv H p)+r p*(b*(-1/r p))))) p := by
    have hq : 1-p ≠ 0 := (sub_pos.mpr hp.2).ne'
    have hu := hp.1.ne'
    have he : DifferentiableAt ℝ (deriv H) p := by
      rw [show deriv H = fun x => Real.log (1-x) - Real.log x from funext Real.deriv_binEntropy]
      fun_prop (disch := assumption)
    have he' : HasDerivAt (deriv H) (-1/r p) p := by
      have ht : deriv (deriv H) p = -1/r p := Real.deriv2_binEntropy
      rw [← ht]; exact he.hasDerivAt
    have hl : HasDerivAt (fun x : ℝ => 1-2*x) (-2) p := by
      simpa using (((hasDerivAt_id' p).const_mul 2).const_sub 1)
    apply ((he'.const_mul m).fun_sub
      ((hl.fun_mul (((hd p hp).const_mul b).const_add a)).fun_add
        ((hr p).fun_mul (he'.const_mul b)))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
    exact (df x hx).deriv
  change ConcaveOn ℝ _ F
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · unfold F H r; fun_prop
  · rw [interior_Icc]
    exact fun p hp => (df p hp).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun p hp => (dd p hp).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro p hp
    have hpos : 0 < r p := mul_pos hp.1 (sub_pos.mpr hp.2)
    have hle : r p ≤ 1/4 := by dsimp only [r]; nlinarith [sq_nonneg (p-1/2)]
    have he : (1-2*p)*deriv H p ≥ 0 := by
      rw [show deriv H p = _ from Real.deriv_binEntropy p]
      rcases le_total p (1-p) with hx|hx
      · exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.log_le_log hp.1 hx))
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (sub_nonpos.mpr (Real.log_le_log (sub_pos.mpr hp.2) hx))
    have hH : H p ≤ 1 := Real.binEntropy_le_log_two.trans (by linarith [Real.log_two_lt_d9])
    have hsmall : 2*(a+b*H p)+b-2*(1-2*p)*(b*deriv H p) ≤ 4*m := by
      linarith only [cap,mul_le_mul_of_nonneg_left hH hb,mul_nonneg hb he]
    change deriv (deriv F) p ≤ 0
    rw [(dd p hp).deriv]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hsmall hpos.le,mul_le_mul_of_nonneg_left hle hm]


private lemma triple_values (p : ℝ) :
    let φ (x : ℝ) := x*Real.log x
    let q := 1-p
    let E := φ (q^3)+φ (p^3)
    let M (d : ℝ) := φ (d*(p*q^2))+φ (d*(p^2*q))
    let L := φ (p*q^2+p^2*q)
    E+3*M 1 = -3*Real.binEntropy p ∧
    M 2 = 2*M 1 + 2*(p*q)*Real.log 2 ∧
    M 3 = 3*M 1 + 3*(p*q)*Real.log 3 ∧
    L = M 1+(p*q)*Real.binEntropy p := by
  intro φ q E M L
  have he : p*q^2+p^2*q=p*q := by dsimp [q]; ring
  have hd (d : ℝ) : M d = d*M 1 + d*(p*q)*Real.log d := by
    dsimp only [M,φ]
    rw [one_mul,one_mul,phi_product d,phi_product d]
    dsimp [q]
    ring
  have hh : Real.binEntropy p = -(p*Real.log p + q*Real.log q) := by
    dsimp [q,Real.binEntropy]
    rw [Real.log_inv,Real.log_inv]
    ring
  have hm : M 1 = p*q*(q*(Real.log p+2*Real.log q)+p*(2*Real.log p+Real.log q)) := by
    simp only [M,φ,one_mul]
    rw [phi_product p,phi_product (p^2), Real.log_pow, Real.log_pow]
    push_cast
    ring
  refine ⟨?_,hd 2,hd 3,?_⟩
  · rw [hm,hh]
    dsimp only [E,φ]
    rw [Real.log_pow,Real.log_pow]
    push_cast
    dsimp [q]
    ring
  · dsimp only [L,φ]
    rw [he,phi_product p q,hm,hh]
    dsimp [q]
    ring

private lemma three_classes (c : ℕ) (S : Multiset (ℕ × ℕ × ℕ × ℕ))
    (h :
      let z (d : ℕ) := Multiset.replicate (c-d) (0,0,0,0)
      S = {(1,0,0,0),(0,0,0,1),(0,1,0,0),(0,1,0,0),(0,1,0,0),
        (0,0,1,0),(0,0,1,0),(0,0,1,0)} + z 8 ∨
      S = {(1,0,0,0),(0,0,0,1),(0,2,0,0),(0,1,0,0),(0,0,2,0),(0,0,1,0)} + z 6 ∨
      S = {(1,0,0,0),(0,0,0,1),(0,3,0,0),(0,0,3,0)} + z 4 ∨
      S = {(1,0,0,0),(0,0,0,1),(0,1,1,0),(0,1,0,0),(0,1,0,0),(0,0,1,0),(0,0,1,0)} + z 7 ∨
      S = {(1,0,0,0),(0,0,0,1),(0,1,1,0),(0,2,0,0),(0,0,2,0)} + z 5) :
    let w (p : ℝ) (v : ℕ × ℕ × ℕ × ℕ) :=
      (v.1:ℝ)*(1-p)^3 + v.2.1*(p*(1-p)^2) + v.2.2.1*(p^2*(1-p)) + v.2.2.2*p^3
    ConcaveOn ℝ (Icc (0:ℝ) 1)
      (fun p => -(S.map (fun v => w p v*Real.log (w p v))).sum) := by
  intro w
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))]
  suffices ∃ a b : ℝ, 0 ≤ b ∧ 2*a+3*b ≤ 4*3 ∧
      ∀ p, -(S.map (fun v => w p v*Real.log (w p v))).sum =
        3*Real.binEntropy p-p*(1-p)*(a+b*Real.binEntropy p) by
    obtain ⟨a,b,hb,hcap,eq⟩ := this
    rw [funext eq]
    exact carry_loss 3 a b (by norm_num) hb hcap
  rcases h with h|h|h|h|h
  · refine ⟨0,0,by norm_num,by norm_num,?_⟩
    intro p
    obtain ⟨e,_,_,_⟩ := triple_values p
    rw [h]
    simp [w,Multiset.map_replicate,Multiset.sum_replicate]
    simp at e
    linarith only [e]
  · refine ⟨2*Real.log 2,0,by norm_num,by linarith only [h2],?_⟩
    intro p
    obtain ⟨e,g,_,_⟩ := triple_values p
    rw [h]
    simp [w,Multiset.map_replicate,Multiset.sum_replicate]
    simp at e g
    linarith only [e,g]
  · refine ⟨3*Real.log 3,0,by norm_num,by linarith only [h3],?_⟩
    intro p
    obtain ⟨e,_,g,_⟩ := triple_values p
    rw [h]
    simp [w,Multiset.map_replicate,Multiset.sum_replicate]
    simp at e g
    linarith only [e,g]
  · refine ⟨0,1,by norm_num,by norm_num,?_⟩
    intro p
    obtain ⟨e,_,_,g⟩ := triple_values p
    rw [h]
    simp [w,Multiset.map_replicate,Multiset.sum_replicate]
    simp at e g
    linarith only [e,g]
  · refine ⟨2*Real.log 2,1,by norm_num,by linarith only [h2],?_⟩
    intro p
    obtain ⟨e,g,_,l⟩ := triple_values p
    rw [h]
    simp [w,Multiset.map_replicate,Multiset.sum_replicate]
    simp at e g l
    linarith only [e,g,l]


section Small

variable (a : ℕ → ℕ) (ha : StrictMono a) (start : a 0=2)
  (C : ℕ → ℕ → ℕ → ℕ)
  (c0 : ∀ k i, C 0 k i = if (k=1 ∧ i=0) ∨ (k=0 ∧ i=1) then 1 else 0)
  (cs : ∀ j k i, C (j+1) k i =
    (if 0 < k ∧ i < a j then C j (k-1) i else 0) +
    (if a (j+1)-a j ≤ i then C j k (i-(a (j+1)-a j)) else 0))

include ha start c0 cs

theorem stage_one : ConcaveOn ℝ (Icc (0:ℝ) 1) (entropy a 1) := by
  have hw := ha (show 0 < 1 by decide)
  by_cases h : a 1=3
  · apply unit_weights a ha start C c0 cs 1
    intro i hi
    interval_cases i <;> assumption
  apply four_paths a ha start C c0 cs 1
  · intro i _ k hk j hj hk' hj'
    have h0 : a 0 = 2 := start
    have hlen : 2 ≤ a 1-a 0 := by omega
    by_cases hi : i < a 0
    · have hn : ¬ a 1-a 0 ≤ i := by omega
      rw [cs 0] at hk' hj'
      simp only [if_neg hn,c0] at hk' hj'
      split_ifs at hk' hj' <;> omega
    · rw [cs 0] at hk' hj'
      simp only [hi,and_false,if_false,c0] at hk' hj'
      split_ifs at hk' hj' <;> omega
  · intro i hi k hk
    have hle := Finset.single_le_sum (f:=C 1 k) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    rw [count_total a ha start C c0 cs] at hle
    apply hle.trans
    interval_cases k <;> decide

/-- The five possible laws on three bits in the bounded problem. -/
theorem stage_two (hsize : a 2 ≤ 14) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (entropy a 2) := by
  let v (i : ℕ) := (C 2 0 i,C 2 1 i,C 2 2 i,C 2 3 i)
  let S := (Finset.range (a 2)).val.map v
  let w (p : ℝ) (u : ℕ × ℕ × ℕ × ℕ) :=
    (u.1:ℝ)*(1-p)^3 + u.2.1*(p*(1-p)^2) + u.2.2.1*(p^2*(1-p)) + u.2.2.2*p^3
  have ht : entropy a 2 = fun p => -(S.map (fun u => w p u*Real.log (w p u))).sum := by
    funext p
    dsimp only [S]
    rw [Multiset.map_map]
    change entropy a 2 p = -(∑ i ∈ Finset.range (a 2), w p (v i)*Real.log (w p (v i)))
    unfold entropy
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have he : mass a p 2 i = w p (v i) := by
      rw [count_mass a ha start C c0 cs 2 i p (Finset.mem_range.mp hi)]
      norm_num [Finset.sum_range_succ,w,v]
    rw [he]
  rw [ht]
  have hx := ha (show 0 < 1 by decide)
  have hy := ha (show 1 < 2 by decide)
  apply three_classes (a 2) S
  have h := shapes ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  have h1 (k i : ℕ) : C 1 k i = (if 0 < k ∧ i < 2 then C 0 (k-1) i else 0) +
      (if a 1-2 ≤ i then C 0 k (i-(a 1-2)) else 0) := by
    simpa only [start] using cs 0 k i
  have h2 (k i : ℕ) : C 2 k i = (if 0 < k ∧ i < a 1 then C 1 (k-1) i else 0) +
      (if a 2-a 1 ≤ i then C 1 k (i-(a 2-a 1)) else 0) := cs 1 k i
  simp only [S,v,h2,h1,c0] at h ⊢
  exact h

end Small

/-- Only a layer below the average entropy of its two neighbors needs testing,
and only when some layer exceeds the uniform log-loss bound. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 →
  ∀ n : ℕ, 3 ≤ n → a n ≤ 2 + 3*n*n.factorial →
  ∀ C : ℕ → ℕ → ℕ → ℕ,
    (∀ k i, C 0 k i = if (k=1 ∧ i=0) ∨ (k=0 ∧ i=1) then 1 else 0) →
    (∀ j k i, C (j+1) k i =
      (if 0 < k ∧ i < a j then C j (k-1) i else 0) +
      (if a (j+1)-a j ≤ i then C j k (i-(a (j+1)-a j)) else 0)) →
    (∀ i < a n, ∀ k ≤ n+1, ∀ j ≤ n+1, C n k i ≠ 0 → C n j i ≠ 0 → k=j) →
    let l (k : ℕ) := (∑ i ∈ Finset.range (a n), (C n k i:ℝ)*Real.log (C n k i)) /
      ((n+1).choose k:ℝ)
    (∃ k ≤ n+1, 7/5 < l k) →
    let s (k : ℕ) := Real.log ((n+1).choose k)-l k
    ∀ k, 1 ≤ k → k < n+1 → 2*s k < s (k-1)+s (k+1) → -((n+1:ℕ):ℝ) ≤
      (k:ℝ)*(((n+1:ℕ):ℝ)-k)*((l (k+1)-l k)-(l k-l (k-1)))

/-- When some bin contains paths from different layers, it is enough to test
the local product inequality for arbitrarily large urns. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 →
  ∀ n : ℕ, 3 ≤ n → a n ≤ 2 + 3*n*n.factorial →
  ∀ C : ℕ → ℕ → ℕ → ℕ,
    (∀ k i, C 0 k i = if (k=1 ∧ i=0) ∨ (k=0 ∧ i=1) then 1 else 0) →
    (∀ j k i, C (j+1) k i =
      (if 0 < k ∧ i < a j then C j (k-1) i else 0) +
      (if a (j+1)-a j ≤ i then C j k (i-(a (j+1)-a j)) else 0)) →
    (∃ i < a n, ∃ k ≤ n+1, ∃ j ≤ n+1, C n k i ≠ 0 ∧ C n j i ≠ 0 ∧ k≠j) →
    let U (D j i : ℕ) := ∑ k ∈ Finset.range (n+2),
      C n k i * (j.descFactorial k * (D-j).descFactorial (n+1-k))
    let P (D j : ℕ) := ∏ i ∈ Finset.range (a n), U D j i ^ U D j i
    ∀ N : ℕ, ∃ D ≥ N, ∀ j, j+2 ≤ D/2 → P D (j+1)^2 ≤ P D j * P D (j+2)

theorem main : H1 → H2 → OMA.R_mo_514729_R2.H1 := by
  intro dense mixed a ha start n bound
  let C : ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun k i => if (k=1 ∧ i=0) ∨ (k=0 ∧ i=1) then 1 else 0)
    (fun j prev k i => (if 0 < k ∧ i < a j then prev (k-1) i else 0) +
      (if a (j+1)-a j ≤ i then prev k (i-(a (j+1)-a j)) else 0))
  have c0 : ∀ k i, C 0 k i = if (k=1 ∧ i=0) ∨ (k=0 ∧ i=1) then 1 else 0 :=
    fun _ _ => rfl
  have cs : ∀ j k i, C (j+1) k i =
      (if 0 < k ∧ i < a j then C j (k-1) i else 0) +
      (if a (j+1)-a j ≤ i then C j k (i-(a (j+1)-a j)) else 0) := fun _ _ _ => rfl
  by_cases hn : 3 ≤ n
  swap
  · apply (OMA.R_mo_514729_R2.entropy_concave_iff_half ha.monotone start n).mp
    have : n ≤ 2 := by omega
    interval_cases n
    · exact unit_weights a ha start C c0 cs 0 (by intro i hi; interval_cases i; exact start)
    · exact stage_one a ha start C c0 cs
    · exact stage_two a ha start C c0 cs (by simpa [Nat.factorial] using bound)
  by_cases flat : ∀ i < a n, ∀ k ≤ n+1, ∀ j ≤ n+1, C n k i ≠ 0 → C n j i ≠ 0 → k=j
  · apply (OMA.R_mo_514729_R2.entropy_concave_iff_half ha.monotone start n).mp
    apply separated a ha start C c0 cs n flat
    apply or_iff_not_imp_left.mpr
    intro h
    push Not at h
    intro k hk hk'
    let l (j : ℕ) := (∑ i ∈ Finset.range (a n), (C n j i:ℝ)*Real.log (C n j i)) /
      ((n+1).choose j:ℝ)
    let s (j : ℕ) := Real.log ((n+1).choose j)-l j
    rcases le_or_gt (s (k-1)+s (k+1)) (2*s k) with hconc|hp
    · exact layer_entropy_test (n+1) k l hk hk' hconc
    · exact dense a ha start n hn bound C c0 cs flat h k hk hk' hp
  · have hmix : ∃ i < a n, ∃ k ≤ n+1, ∃ j ≤ n+1,
        C n k i ≠ 0 ∧ C n j i ≠ 0 ∧ k≠j := by
      push Not at flat
      exact flat
    rw [funext (count_entropy a ha start C c0 cs n)]
    exact urn_concavity (n+1) (a n) (C n) (count_total a ha start C c0 cs n)
      (mixed a ha start n hn bound C c0 cs hmix)

end OMA.R_mo_514729_R2_H1_R1
