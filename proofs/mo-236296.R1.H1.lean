import OMAReductions.R_mo_236296_R1

/-!
# Inward jumps in the self-adjusting random walk

The two convolutions may use different laws.  A function whose two
convolutions agree at zero gives a continuous, nonexpansive transition.
Inward support lets the next step use the opposite law on each side.
Fubini then preserves the agreement, including when either law charges zero.
-/

namespace OMA.InwardWalk

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_236296 OMA.R_mo_236296_R1
open scoped ENNReal

private noncomputable def trans (A B : ProbabilityMeasure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∫ y, f (x+y) ∂(A : Measure ℝ) else ∫ y, f (x+y) ∂(B : Measure ℝ)

private def agrees (A B : ProbabilityMeasure ℝ) (f : ℝ → ℝ) : Prop :=
  (∫ y, f y ∂(A : Measure ℝ)) = ∫ y, f y ∂(B : Measure ℝ)

private theorem nonpositive_branch (A B : ProbabilityMeasure ℝ) (f : ℝ → ℝ)
    (h : agrees A B f) {x : ℝ} (hx : x ≤ 0) :
    trans A B f x = ∫ y, f (x+y) ∂(B : Measure ℝ) := by
  rcases hx.lt_or_eq with hn | rfl
  · simp [trans, not_le.mpr hn]
  · simpa [trans, agrees] using h

private theorem convolution_lip (A : ProbabilityMeasure ℝ) (hA : Integrable (fun x : ℝ => x) A)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (fun r : ℝ => ∫ y, f (r+y) ∂(A : Measure ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun r s => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hi (t : ℝ) : Integrable (fun y : ℝ => f (t+y)) A :=
    testIntegrable ((integrable_const t).add hA) hf
  rw [← integral_sub (hi r) (hi s), ← Real.norm_eq_abs]
  have bound := norm_integral_le_of_norm_le_const (μ := (A : Measure ℝ)) (C := |r-s|)
    (f := fun y : ℝ => f (r+y) - f (s+y))
  apply le_trans (bound ?_)
  · simp
  · filter_upwards with y
    rw [Real.norm_eq_abs]
    simpa using oscillation hf (r+y) (s+y)

/-- Glue the two Lipschitz convolutions at the common value at zero. -/
private theorem trans_lip (A B : ProbabilityMeasure ℝ)
    (hA : Integrable (fun x : ℝ => x) A) (hB : Integrable (fun x : ℝ => x) B)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hg : agrees A B f) :
    LipschitzWith 1 (trans A B f) := by
  have pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      |trans A B f x - trans A B f y| ≤ |x-y| := by
    simpa [trans,hx,hy] using oscillation (convolution_lip A hA hf) x y
  have neg {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
      |trans A B f x - trans A B f y| ≤ |x-y| := by
    rw [nonpositive_branch A B f hg hx, nonpositive_branch A B f hg hy]
    exact oscillation (convolution_lip B hB hf) x y
  have cross {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
      |trans A B f x - trans A B f y| ≤ |x-y| := by
    have h₁ := pos hx (le_refl 0)
    have h₂ := neg (le_refl 0) hy
    have ht := abs_sub_le (trans A B f x) (trans A B f 0) (trans A B f y)
    rw [sub_zero,abs_of_nonneg hx] at h₁
    rw [zero_sub,abs_neg,abs_of_nonpos hy] at h₂
    rw [abs_of_nonneg (sub_nonneg.mpr (le_trans hy hx))]
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact pos hx hy
  · exact cross hx hy
  · simpa only [abs_sub_comm] using cross hy hx
  · exact neg hx hy

/-- Inward signs make the two boundary values after the next step precisely
the same double integral in opposite orders. -/
private theorem trans_agrees (A B : ProbabilityMeasure ℝ)
    (hA : Integrable (fun x : ℝ => x) A) (hB : Integrable (fun x : ℝ => x) B)
    (sA : ∀ᵐ x ∂(A : Measure ℝ), x ≤ 0) (sB : ∀ᵐ x ∂(B : Measure ℝ), 0 ≤ x)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hg : agrees A B f) : agrees A B (trans A B f) := by
  have hi : Integrable (fun q : ℝ × ℝ => f (q.1+q.2)) ((A : Measure ℝ).prod B) :=
    testIntegrable ((hA.comp_fst (B : Measure ℝ)).add (hB.comp_snd (A : Measure ℝ))) hf
  calc
    (∫ x, trans A B f x ∂(A : Measure ℝ)) = ∫ x, ∫ y, f (x+y) ∂(B : Measure ℝ) ∂(A : Measure ℝ) := by
      apply integral_congr_ae
      filter_upwards [sA] with x hx
      exact nonpositive_branch A B f hg hx
    _ = ∫ y, ∫ x, f (x+y) ∂(A : Measure ℝ) ∂(B : Measure ℝ) :=
      integral_integral_swap (f := fun x y : ℝ => f (x+y)) hi
    _ = ∫ y, trans A B f y ∂(B : Measure ℝ) := by
      apply integral_congr_ae
      filter_upwards [sB] with y hy
      simp only [trans, if_pos hy, add_comm y]

private theorem step_test (A B : ProbabilityMeasure ℝ)
    (hA : Integrable (fun x : ℝ => x) A) (hB : Integrable (fun x : ℝ => x) B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hg : Integrable (fun x : ℝ => x) μ)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (match0 : agrees A B f) :
    let W := Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((μ.restrict (Ici 0)).prod A) +
      Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((μ.restrict (Iio 0)).prod B)
    (∫ z, f z ∂W) = ∫ x, trans A B f x ∂μ := by
  dsimp only
  have hi (s : Set ℝ) (ν : ProbabilityMeasure ℝ) (hv : Integrable (fun x : ℝ => x) ν) :
      Integrable (fun p : ℝ × ℝ => f (p.1+p.2)) ((μ.restrict s).prod ν) :=
    testIntegrable (((hg.mono_measure Measure.restrict_le_self).comp_fst (ν : Measure ℝ)).add
      (hv.comp_snd (μ.restrict s))) hf
  have im (s : Set ℝ) (ν : ProbabilityMeasure ℝ) (hv : Integrable (fun x : ℝ => x) ν) :
      Integrable f (Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((μ.restrict s).prod ν)) :=
    (integrable_map_measure hf.continuous.aestronglyMeasurable (by fun_prop)).mpr (hi s ν hv)
  rw [integral_add_measure (im _ A hA) (im _ B hB),integral_map (by fun_prop) hf.continuous.aestronglyMeasurable,
    integral_map (by fun_prop) hf.continuous.aestronglyMeasurable,integral_prod _ (hi _ A hA),integral_prod _ (hi _ B hB)]
  have hint := testIntegrable hg (trans_lip A B hA hB hf match0)
  have hadd := integral_add_compl (s := Ici 0) measurableSet_Ici hint
  rw [compl_Ici] at hadd
  rw [← hadd]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    simp [trans, show 0 ≤ x from hx]
  · apply setIntegral_congr_fun measurableSet_Iio
    intro x hx
    simp [trans, not_le.mpr (show x < 0 from hx)]

/-- Propagate every compatible Lipschitz test, starting the process k steps later. -/
private theorem shifted_test (A B : ProbabilityMeasure ℝ)
    (hA : MemLp (fun x : ℝ => x) 2 A) (hB : MemLp (fun x : ℝ => x) 2 B)
    (sA : ∀ᵐ x ∂(A : Measure ℝ), x ≤ 0) (sB : ∀ᵐ x ∂(B : Measure ℝ), 0 ≤ x)
    (k n : ℕ) (f : ℝ → ℝ) (hf : LipschitzWith 1 f) (match0 : agrees A B f) :
    (∫ x, f x ∂walkLaw A B (k+n)) ≤ (∫ x, f x ∂walkLaw A B n) + (∫ x, |x| ∂walkLaw A B k) := by
  have hA' := hA.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hB' := hB.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have step (m : ℕ) (g : ℝ → ℝ) (h : LipschitzWith 1 g) (h₀ : agrees A B g) :
      (∫ x, g x ∂walkLaw A B (m+1)) = ∫ x, trans A B g x ∂walkLaw A B m := by
    let := mass A B m
    exact step_test A B hA' hB' _ ((squareIntegrable A B hA hB m).integrable (by norm_num)) h h₀
  induction n generalizing f with
  | zero =>
    let := mass A B k
    have hi := (squareIntegrable A B hA hB k).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    simp only [Nat.add_zero,walkLaw,integral_dirac]
    calc
      _ ≤ ∫ x, f 0 + |x| ∂walkLaw A B k := by
        apply integral_mono (testIntegrable hi hf) ((integrable_const _).add hi.abs)
        intro x
        have := (le_abs_self (f x - f 0)).trans (oscillation hf x 0)
        simp only [sub_zero] at this
        change f x ≤ f 0 + |x|
        linarith
      _ = _ := by rw [integral_add (integrable_const _) hi.abs]; simp
  | succ n ih =>
    rw [Nat.add_succ,step (k+n) f hf match0,step n f hf match0]
    exact ih _ (trans_lip A B hA' hB' hf match0) (trans_agrees A B hA' hB' sA sB hf match0)

theorem inward_bound (A B : ProbabilityMeasure ℝ) (α σ : ℝ) (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 A) (hB : MemLp (fun x : ℝ => x) 2 B)
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2) (vb : variance (fun x : ℝ => x) B = σ^2)
    (sA : ∀ᵐ x ∂(A : Measure ℝ), x ≤ 0) (sB : ∀ᵐ x ∂(B : Measure ℝ), 0 ≤ x)
    (n : ℕ) : (∫ x, |x| ∂walkLaw A B n) ≤ (α^2+σ^2)/α := by
  have h₀ : agrees A B (abs : ℝ → ℝ) := by
    calc
      (∫ x, |x| ∂(A : Measure ℝ)) = ∫ x, -x ∂(A : Measure ℝ) := by
        apply integral_congr_ae
        filter_upwards [sA] with x hx
        exact abs_of_nonpos hx
      _ = ∫ x, x ∂(B : Measure ℝ) := by rw [integral_neg, a, b, neg_neg]
      _ = ∫ x, |x| ∂(B : Measure ℝ) := by
        apply integral_congr_ae
        filter_upwards [sB] with x hx
        exact (abs_of_nonneg hx).symm
  have hLip : LipschitzWith 1 (abs : ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  refine subadditive_bound _ (fun j => ∫ x, x^2 ∂walkLaw A B j) α (α^2+σ^2) hα
    (by simp [walkLaw]) (fun j => integral_nonneg (fun _ => sq_nonneg _))
    (balance A B α σ hA hB a b va vb) ?_ n
  intro k j
  simpa only [add_comm] using shifted_test A B hA hB sA sB k j abs hLip h₀

end OMA.InwardWalk

theorem OMA.solution : OMA.R_mo_236296_R1.H1 := by
  intro A B α σ hα _ hA hB a b va vb _ ⟨sA,sB⟩ n _
  have h := OMA.InwardWalk.inward_bound A B α σ hα hA hB a b va vb sA sB n
  have h' := (le_div_iff₀ hα).mp h
  rw [OMA.R_mo_236296_R1.balance A B α σ hA hB a b va vb n]
  linarith
