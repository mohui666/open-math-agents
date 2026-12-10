import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The angular-gap inequality for tangent polygons on a concentric circle. -/
namespace MathArchive.TangentialPolygonShells

open scoped BigOperators

/-- An angular gap of width g contributes max (g - t) 0 to the uncovered arc. -/
theorem uncovered_lower_bound {ι : Type*} [Fintype ι] (g : ι → ℝ) (t : ℝ) :
    max ((∑ i, g i) - (Fintype.card ι : ℝ) * t) 0 ≤ ∑ i, max (g i - t) 0 := by
  apply max_le
  · calc
      _ = ∑ i, (g i - t) := by simp [Finset.sum_sub_distrib]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => le_max_left _ _)
  · exact Finset.sum_nonneg (fun i _ => le_max_right _ _)

/-- At the regular polygon's circumradius equality forces every gap to be equal. -/
theorem critical_equality {ι : Type*} [Fintype ι] (g : ι → ℝ) (t : ℝ)
    (ht : (∑ i, g i) = (Fintype.card ι : ℝ) * t) :
    (∑ i, max (g i - t) 0) = 0 ↔ ∀ i, g i = t := by
  constructor
  · intro h
    have hle (i : ι) : g i ≤ t := by
      have hh := Finset.single_le_sum (f := fun j => max (g j - t) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ i)
      rw [h] at hh
      linarith [le_max_left (g i - t) 0]
    have hs : (∑ i, (t - g i)) = 0 := by simp [Finset.sum_sub_distrib, ht]
    intro i
    have hl := Finset.single_le_sum (f := fun j => t - g j)
      (fun j _ => sub_nonneg.mpr (hle j)) (Finset.mem_univ i)
    rw [hs] at hl
    linarith [hle i]
  · intro h
    simp [h]

end MathArchive.TangentialPolygonShells
