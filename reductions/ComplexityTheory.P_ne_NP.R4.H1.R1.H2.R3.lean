import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1

/-
# From an almost fiber-constant hard bit to fixed-advice one-wayness

Use two predictors with opposite fallback bits. Failed inversion gives one correct
prediction. Successful inversion gives two, except when a valid preimage has the
wrong bit. The exact finite identity charges two units for each such error.
The exceptional set can include collisions across different input lengths.

The computational hypotheses separate the existence of the hard bit from a
closure property of the stack machine model. Neither asserts an inversion bound.
-/

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2
-- Credit: @mohui666

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R3

open Finset Turing

/-- A polytime bit hard to predict from a polytime image, with negligible
exceptional mass outside which every preimage agrees on the bit. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (f : List Bool → List Bool) (bit : List Bool → Bool)
    (bad : (n : ℕ) → Finset (Fin n → Bool)),
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) bit) ∧
    (∀ (n : ℕ) (x : Fin n → Bool), x ∉ bad n →
      ∀ z, f z = f (List.ofFn x) → bit z = bit (List.ofFn x)) ∧
    (∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((bad n).card : ℚ) / (2 : ℚ) ^ n < 1 / (n : ℚ) ^ k) ∧
    ∀ (predict : ℕ × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) predict) →
      ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ r : Fin (coins.eval n) → Bool,
        ((univ.filter fun x : Fin n → Bool =>
          predict (n, f (List.ofFn x), List.ofFn r) = bit (List.ofFn x)).card : ℚ) /
          (2 : ℚ) ^ n < 1 / 2 + 1 / (n : ℚ) ^ k

/-- Polynomial-time closure under testing the computed image of a candidate
against the middle input field and returning a bit or a fixed fallback. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (f : List Bool → List Bool) (bit : List Bool → Bool)
    (g : ℕ × List Bool × List Bool → List Bool) (d : Bool),
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) bit) →
    Nonempty (TM2ComputableInPolyTime enc id g) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b])
      (fun p => if f (g p) = p.2.1 then bit (g p) else d))

/-- Exact accounting, including the penalty for a wrong but valid opening. -/
lemma prediction_count {α : Type} [Fintype α]
    (ok : α → Prop) [DecidablePred ok] (guess truth : α → Bool) :
    (univ.filter ok).card + Fintype.card α =
      (univ.filter fun x => (if ok x then guess x else false) = truth x).card +
      (univ.filter fun x => (if ok x then guess x else true) = truth x).card +
      2 * (univ.filter fun x => ok x ∧ guess x ≠ truth x).card := by
  rw [← Finset.card_univ, Finset.card_eq_sum_ones (univ : Finset α)]
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ok x <;> cases guess x <;> cases truth x <;> simp [h]

lemma bound_from_counts (n k s a b e : ℕ) (hn : 4 ≤ n)
    (hcount : s + 2 ^ n ≤ a + b + 2 * e)
    (ha : (a : ℚ) / 2 ^ n < 1 / 2 + 1 / (n : ℚ) ^ (k + 1))
    (hb : (b : ℚ) / 2 ^ n < 1 / 2 + 1 / (n : ℚ) ^ (k + 1))
    (he : (e : ℚ) / 2 ^ n < 1 / (n : ℚ) ^ (k + 1)) :
    (s : ℚ) / 2 ^ n < 1 / (n : ℚ) ^ k := by
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℚ) < n := by linarith
  have hd : (0 : ℚ) < 2 ^ n := by positivity
  have hc : (s : ℚ) + 2 ^ n ≤ a + (b : ℚ) + 2 * e := by exact_mod_cast hcount
  have hr := div_le_div_of_nonneg_right hc hd.le
  rw [add_div, div_self hd.ne', add_div, add_div, mul_div_assoc] at hr
  have hpow : (4 : ℚ) / (n : ℚ) ^ (k + 1) ≤ 1 / (n : ℚ) ^ k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hnq (by positivity)
  rw [← mul_one (4 : ℚ), mul_div_assoc] at hpow
  linarith only [hr, ha, hb, he, hpow]

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H2 := by
  rintro ⟨f, bit, bad, hf, hbit, stable, rare, hard⟩ closure
  refine ⟨f, hf, ?_⟩
  intro g coins hg k
  let predict := fun (d : Bool) (p : ℕ × List Bool × List Bool) =>
    if f (g p) = p.2.1 then bit (g p) else d
  obtain ⟨N₀, h₀⟩ := hard (predict false) coins (closure f bit g false hf hbit hg) (k + 1)
  obtain ⟨N₁, h₁⟩ := hard (predict true) coins (closure f bit g true hf hbit hg) (k + 1)
  obtain ⟨N₂, h₂⟩ := rare (k + 1)
  refine ⟨max 4 (max N₀ (max N₁ N₂)), by omega, ?_⟩
  intro n hn r
  let z := fun x : Fin n → Bool => g (n, f (List.ofFn x), List.ofFn r)
  let ok := fun x : Fin n → Bool => f (z x) = f (List.ofFn x)
  let guess := fun x : Fin n → Bool => bit (z x)
  let truth := fun x : Fin n → Bool => bit (List.ofFn x)
  have errors : (univ.filter fun x => ok x ∧ guess x ≠ truth x) ⊆ bad n := by
    intro x hx
    obtain ⟨_, valid, wrong⟩ := Finset.mem_filter.mp hx
    by_contra good
    exact wrong (stable n x good (z x) valid)
  have count := prediction_count ok guess truth
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at count
  refine bound_from_counts n k _ _ _ _ (by omega) ?_ (h₀ n (by omega) r)
    (h₁ n (by omega) r) (h₂ n (by omega))
  rw [count]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Finset.card_le_card errors)) _

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R3
