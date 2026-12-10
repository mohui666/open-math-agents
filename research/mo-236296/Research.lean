import OMAReductions.R_mo_236296_R1

namespace OMA.R_mo_236296_R1_H1_R1

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_236296
open OMA.R_mo_236296_R1
open scoped ENNReal

/-- One branch of a step. The absolute change is bounded by the sum of the
distances from zero before and after the step. -/
theorem branch_triangle (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hm : Integrable (fun x : ℝ => x) μ) (hn : Integrable (fun y : ℝ => y) ν) :
    let T := Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)
    Integrable (fun z : ℝ => |z|) T ∧
      μ.real univ * |∫ y, y ∂ν| ≤ (∫ x, |x| ∂μ) + ∫ z, |z| ∂T := by
  dsimp only
  have hx := hm.comp_fst ν
  have hy := hn.comp_snd μ
  have hz : Integrable (fun q : ℝ × ℝ => |q.1+q.2|) (μ.prod ν) := (hx.add hy).abs
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).mpr hz, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop)]
  have h₁ := norm_integral_le_integral_norm (μ := ν) (fun y : ℝ => y)
  simp only [Real.norm_eq_abs] at h₁
  have h₂ : (∫ q : ℝ × ℝ, |q.2| ∂μ.prod ν) ≤ ∫ q : ℝ × ℝ, |q.1| + |q.1+q.2| ∂μ.prod ν := by
    apply integral_mono hy.abs (hx.abs.add hz)
    intro q
    change |q.2| ≤ |q.1| + |q.1+q.2|
    simpa [add_comm] using abs_sub_le (q.1+q.2) 0 q.1
  rw [integral_add hx.abs hz, integral_fun_fst (fun x : ℝ => |x|),
    integral_fun_snd (fun y : ℝ => |y|)] at h₂
  simp only [probReal_univ, smul_eq_mul, one_mul] at h₂
  exact (mul_le_mul_of_nonneg_left h₁ ENNReal.toReal_nonneg).trans h₂

/-- The neighboring absolute first moments sum to at least the magnitude of
either prescribed mean, without a restriction on the signs of the jumps. -/
theorem adjacent_moments (A B : ProbabilityMeasure ℝ) (α : ℝ) (hα : 0 ≤ α)
    (hA : MemLp (fun x : ℝ => x) 2 A) (hB : MemLp (fun x : ℝ => x) 2 B)
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (n : ℕ) : α ≤ (∫ x, |x| ∂walkLaw A B n) + ∫ x, |x| ∂walkLaw A B (n+1) := by
  let μ := walkLaw A B n
  let := mass A B n
  have hi : Integrable (fun x : ℝ => x) μ := (squareIntegrable A B hA hB n).integrable (by norm_num)
  obtain ⟨ha, ia⟩ := branch_triangle (μ.restrict (Ici 0)) A (hi.mono_measure Measure.restrict_le_self)
    (hA.integrable (by norm_num))
  obtain ⟨hb, ib⟩ := branch_triangle (μ.restrict (Iio 0)) B (hi.mono_measure Measure.restrict_le_self)
    (hB.integrable (by norm_num))
  have hweight := measureReal_add_measureReal_compl (μ := μ) (s := Ici 0) measurableSet_Ici
  rw [compl_Ici, probReal_univ] at hweight
  have hsum := integral_add_compl (s := Ici 0) measurableSet_Ici hi.abs
  rw [compl_Ici] at hsum
  simp only [a, b, abs_neg, abs_of_nonneg hα, Measure.real, Measure.restrict_apply_univ] at ia ib
  change α ≤ (∫ x, |x| ∂μ) + _
  rw [walkLaw,integral_add_measure ha hb]
  change (μ (Ici 0)).toReal + (μ (Iio 0)).toReal = 1 at hweight
  have weighted := congrArg (fun y : ℝ => y * α) hweight
  rw [add_mul, one_mul] at weighted
  linarith only [ia, ib, hsum, weighted]


/-- Every pair of steps increases the second moment by at most twice the
variance of one increment. -/
theorem paired_drift (A B : ProbabilityMeasure ℝ) (α σ : ℝ) (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 A) (hB : MemLp (fun x : ℝ => x) 2 B)
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2) (vb : variance (fun x : ℝ => x) B = σ^2)
    (n : ℕ) : (∫ x, x^2 ∂walkLaw A B (n+2)) ≤ (∫ x, x^2 ∂walkLaw A B n) + 2*σ^2 := by
  have one := balance A B α σ hA hB a b va vb n
  have two := balance A B α σ hA hB a b va vb (n+1)
  have adj := adjacent_moments A B α hα.le hA hB a b n
  nlinarith only [one, two, mul_le_mul_of_nonneg_left adj hα.le]

/-- The jitter accumulates linearly in the second moment, with a single
additional drift term at odd times. -/
theorem parity_second_moment (A B : ProbabilityMeasure ℝ) (α σ : ℝ) (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 A) (hB : MemLp (fun x : ℝ => x) 2 B)
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2) (vb : variance (fun x : ℝ => x) B = σ^2)
    (n : ℕ) : (∫ x, x^2 ∂walkLaw A B n) ≤ (n : ℝ)*σ^2 + ((n%2 : ℕ) : ℝ)*α^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [walkLaw]
  | one =>
    have h := balance A B α σ hA hB a b va vb 0
    simpa [walkLaw, add_comm] using h.le
  | more n ih _ =>
    have step := paired_drift A B α σ hα hA hB a b va vb n
    rw [show (n+2)%2 = n%2 by omega, Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [step, ih]

theorem parity_window (A B : ProbabilityMeasure ℝ) (α σ : ℝ) (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 A) (hB : MemLp (fun x : ℝ => x) 2 B)
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2) (vb : variance (fun x : ℝ => x) B = σ^2)
    (n : ℕ) (window : ((n : ℝ)*σ^2 + ((n%2 : ℕ) : ℝ)*α^2)*α^2 ≤ (α^2+σ^2)^2) :
    (∫ x, |x| ∂walkLaw A B n) ≤ (α^2+σ^2)/α := by
  let := mass A B n
  have jensen := variance_nonneg (fun x : ℝ => |x|) (walkLaw A B n)
  have hLp : MemLp (fun x : ℝ => |x|) 2 (walkLaw A B n) := (squareIntegrable A B hA hB n).abs
  rw [variance_eq_sub hLp] at jensen
  change 0 ≤ (∫ x, |x|^2 ∂walkLaw A B n) - (∫ x, |x| ∂walkLaw A B n)^2 at jensen
  simp only [sq_abs] at jensen
  have bound := parity_second_moment A B α σ hα hA hB a b va vb n
  have hs := mul_le_mul_of_nonneg_right (le_trans (sub_nonneg.mp jensen) bound) (sq_nonneg α)
  apply (le_div_iff₀ hα).2
  exact le_of_not_gt (fun h => (not_lt_of_ge (show ((∫ x, |x| ∂walkLaw A B n)*α)^2 ≤
    (α^2+σ^2)^2 by nlinarith only [hs,window])) (sq_lt_sq' (by nlinarith [sq_nonneg α, sq_nonneg σ]) h))

/-- The absolute moment bound at time four holds for all pairs of increment laws. -/
theorem time_four (A B : ProbabilityMeasure ℝ) (α σ : ℝ) (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 A) (hB : MemLp (fun x : ℝ => x) 2 B)
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2) (vb : variance (fun x : ℝ => x) B = σ^2) :
    (∫ x, |x| ∂walkLaw A B 4) ≤ (α^2+σ^2)/α := by
  apply parity_window A B α σ hα hA hB a b va vb 4
  norm_num
  nlinarith only [sq_nonneg (α^2-σ^2)]

end OMA.R_mo_236296_R1_H1_R1
