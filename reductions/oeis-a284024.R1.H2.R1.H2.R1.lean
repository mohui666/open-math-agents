import OMAReductions.R_oeis_a284024_R1_H2_R1

/-!
# Two sites on the seventh diagonal for the Rule 782 axis

The pair (4,3), (5,2) can change state. Only a simultaneous loss of both
can disrupt the (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false))riangle. Two explicit patterns characterize its
first loss and force (3,2) on four generations after the pattern.
The two exclusions below together are equivalent to darkness at (3,2)
at all odd times from 25, and imply the requested assertion about (4,1).

Source of the checkerboard and the finite grid: @adammcarter, @qu1r0ra
and @thehalvo in the imported reductions. The four-site argument and
the finite expansion technique in PR 260176 (@treybeathard-jpg)
motivated this analysis. Here (4,3) need not stay on.
-/
namespace OMA.R_oeis_a284024_R1_H2_R1_H2_R1

open OMA.S_oeis_a284024 (cell)
open OMA.R_oeis_a284024_R1.Rule782

/-- Exclude six lit sites on two consecutive odd diagonals. -/
def H1 : Prop := ∀ t : ℕ, 25 ≤ t → t % 2 = 1 →
  ¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 2 = true ∧
     cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧
     cell 782 t 6 1 = true ∧ cell 782 t 7 2 = true)

/-- The alternate obstruction needs the stored bit at (4,4). -/
def H2 : Prop := ∀ t : ℕ, 25 ≤ t → t % 2 = 1 →
  ¬ (cell 782 t 4 3 = false ∧ cell 782 t 5 2 = true ∧ cell 782 t 4 4 = true ∧
     cell 782 t 5 4 = false ∧ cell 782 t 6 3 = false ∧
     cell 782 t 6 1 = false ∧ cell 782 t 7 2 = false)

lemma expand (t u : ℕ) (h : u = t + 1) (x y : ℤ) :
    cell 782 u x y = (782 : ℕ).testBit ((cell 782 t x y).toNat + 2 *
      ((cell 782 t (x+1) y).toNat + (cell 782 t (x-1) y).toNat +
       (cell 782 t x (y+1)).toNat + (cell 782 t x (y-1)).toNat)) := by
  subst u
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma initial : (cell 782 25 2 1 = true ∧ cell 782 25 3 2 = false ∧ cell 782 25 4 1 = true ∧
       (cell 782 25 4 3 = true ∨ cell 782 25 3 3 = false)) ∧
    (cell 782 25 4 3 = true ∨ cell 782 25 5 2 = true) := by
  have init : cell 782 25 2 1 = true ∧ cell 782 25 3 2 = false ∧
      cell 782 25 4 1 = true ∧ cell 782 25 4 3 = true := by
    simp only [expand 24 25 rfl, expand 23 24 rfl, expand 22 23 rfl,
      cell_eq_gridVal 22 le_rfl]
    decide
  obtain ⟨a, b, c, d⟩ := init
  exact ⟨⟨a, b, c, Or.inl d⟩, Or.inl d⟩

lemma triangle (t : ℕ) (ht : 25 ≤ t)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false))) :
    cell 782 (t+1) 2 2 = false ∧ cell 782 (t+1) 3 1 = false ∧
    cell 782 (t+1) 3 3 = false ∧
    (cell 782 (t+1) 4 2 = false ↔ (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true)) := by
  obtain ⟨a,b,c,k⟩ := hi
  have z : cell 782 t 3 0 = false :=
    (good safeAxis t (by omega)).2 3 (by decide) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [expand t _ rfl]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 2 1, b, a]
    cases cell 782 t 2 2 <;> rfl
  · rw [expand t _ rfl]
    norm_num only
    rw [c, a, b, z]
    cases cell 782 t 3 1 <;> rfl
  · rw [expand t _ rfl]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 4 3, b]
    rcases k with d | k
    · rw [d]
      cases cell 782 t 3 3 <;> rfl
    · rw [k]
      cases cell 782 t 4 3 <;> rfl
  · rw [expand t _ rfl]
    norm_num only
    rw [b, c]
    cases cell 782 t 4 3 <;> cases cell 782 t 5 2 <;> cases cell 782 t 4 2 <;> decide

lemma detector (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false))) :
    cell 782 (t+2) 3 2 = false ↔ (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true) := by
  obtain ⟨p,q,r,s⟩ := triangle t ht hi
  rw [expand (t+1) _ rfl]
  norm_num only
  rw [Rule782Core.paired t 3 2 (by omega), hi.2.1, p, q, r, ← s]
  cases cell 782 (t+1) 4 2 <;> decide

lemma inner_next (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)))
    (hp : (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true)) :
    (cell 782 (t+2) 2 1 = true ∧ cell 782 (t+2) 3 2 = false ∧ cell 782 (t+2) 4 1 = true ∧
       (cell 782 (t+2) 4 3 = true ∨ cell 782 (t+2) 3 3 = false)) := by
  obtain ⟨p,q,r,s⟩ := triangle t ht hi
  have a := (safeAxis (t+1) (by omega)).2
  have c : cell 782 (t+1) 4 0 = false :=
    (good safeAxis (t+1) (by omega)).2 4 (by decide) (by omega)
  refine ⟨?_, (detector t ht ho hi).2 hp, ?_, Or.inr ?_⟩
  · rw [expand (t+1) _ rfl]
    norm_num only
    rw [Rule782Core.paired t 2 1 (by omega), hi.1, q, p, a]
    cases cell 782 (t+1) 1 1 <;> rfl
  · rw [expand (t+1) _ rfl]
    norm_num only
    rw [Rule782Core.paired t 4 1 (by omega), hi.2.2.1, q, s.mpr hp, c]
    cases cell 782 (t+1) 5 1 <;> rfl
  · exact (Rule782Core.paired (t+1) 3 3 (by omega)).trans r

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
/-- The only two ways to lose the pair. The terms a,b,c are respectively the
next states at (4,4), (5,3), (6,2). The bit l at (5,1) is forced off when e is on. -/
lemma pair_table : ∀ d e f h g j m n o l : Bool,
    (d = true ∨ e = true) → (e = true → l = false) →
    let tick := fun (c e w n s : Bool) =>
      (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
    let a := tick m f d f d
    let b := tick n h d f e
    let c := tick o j e h g
    (tick d b false a false = true ∨ tick e c false b l = true) ↔
      ¬ (d = true ∧ e = true ∧ f = true ∧ h = true ∧ g = true ∧ j = true) ∧
      ¬ (d = false ∧ e = true ∧ m = true ∧ f = false ∧ h = false ∧
         g = false ∧ j = false) := by
  decide

lemma pair_next (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)))
    (hp : (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true)) :
    (cell 782 (t+2) 4 3 = true ∨ cell 782 (t+2) 5 2 = true) ↔
       (¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 2 = true ∧
          cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧
          cell 782 t 6 1 = true ∧ cell 782 t 7 2 = true) ∧
       ¬ (cell 782 t 4 3 = false ∧ cell 782 t 5 2 = true ∧ cell 782 t 4 4 = true ∧
          cell 782 t 5 4 = false ∧ cell 782 t 6 3 = false ∧
          cell 782 t 6 1 = false ∧ cell 782 t 7 2 = false)) := by
  have hl : cell 782 t 5 2 = true → cell 782 (t+1) 5 1 = false := by
    intro e
    have z : cell 782 t 5 0 = false :=
      (good safeAxis t (by omega)).2 5 (by decide) (by omega)
    rw [expand t _ rfl]
    norm_num only
    rw [hi.2.2.1, e, z]
    cases cell 782 t 5 1 <;> cases cell 782 t 6 1 <;> rfl
  obtain ⟨_,_,r,s⟩ := triangle t ht hi
  rw [expand (t+1) _ rfl 4 3, expand (t+1) _ rfl 5 2]
  norm_num only
  rw [Rule782Core.paired t 4 3 (by omega), Rule782Core.paired t 5 2 (by omega),
    r, s.mpr hp, expand t _ rfl 4 4, expand t _ rfl 5 3, expand t _ rfl 6 2]
  norm_num only
  rw [cell_swap t 5 4, cell_swap t 4 3]
  exact pair_table _ _ _ _ _ _ _ _ _ _ hp hl

/-- In a protected triangle, failure has an observable four-step delay. -/
theorem delay (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)))
    (hp : (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true)) :
    cell 782 (t+4) 3 2 = false ↔
       (¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 2 = true ∧
          cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧
          cell 782 t 6 1 = true ∧ cell 782 t 7 2 = true) ∧
       ¬ (cell 782 t 4 3 = false ∧ cell 782 t 5 2 = true ∧ cell 782 t 4 4 = true ∧
          cell 782 t 5 4 = false ∧ cell 782 t 6 3 = false ∧
          cell 782 t 6 1 = false ∧ cell 782 t 7 2 = false)) := by
  exact (detector (t+2) (by omega) (by omega) (inner_next t ht ho hi hp)).trans
    (pair_next t ht ho hi hp)

lemma orbit (ok : ∀ t : ℕ, 25 ≤ t → t % 2 = 1 →
       (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)) →
       (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true) →
       (¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 2 = true ∧
          cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧
          cell 782 t 6 1 = true ∧ cell 782 t 7 2 = true) ∧
       ¬ (cell 782 t 4 3 = false ∧ cell 782 t 5 2 = true ∧ cell 782 t 4 4 = true ∧
          cell 782 t 5 4 = false ∧ cell 782 t 6 3 = false ∧
          cell 782 t 6 1 = false ∧ cell 782 t 7 2 = false)))
    (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1) :
    (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)) ∧
    (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 25 + 2*k := ⟨(t-25)/2, by omega⟩
  clear ht ho
  induction k with
  | zero => exact initial
  | succ k ih =>
    rw [show 25 + 2*(k+1) = 25 + 2*k + 2 by omega]
    exact ⟨inner_next _ (by omega) (by omega) ih.1 ih.2,
      (pair_next _ (by omega) (by omega) ih.1 ih.2).mpr
        (ok _ (by omega) (by omega) ih.1 ih.2)⟩

theorem dark_iff :
    (∀ t : ℕ, 25 ≤ t → t % 2 = 1 → cell 782 t 3 2 = false) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have step := fun t ht ho hi hp =>
      (delay t ht ho hi hp).mp (h (t+4) (by omega) (by omega))
    have goodAt := fun t ht ho => (orbit step t ht ho).elim (step t ht ho)
    exact ⟨fun t ht ho => (goodAt t ht ho).1, fun t ht ho => (goodAt t ht ho).2⟩
  · rintro ⟨a,b⟩ t ht ho
    exact (orbit (fun u hu p _ _ => ⟨a u hu p, b u hu p⟩) t ht ho).1.2.1

/-- Darkness at all odd times on (3,2) forces (4,1) on at all those times. -/
theorem light_of_dark
    (h : ∀ t : ℕ, 25 ≤ t → t % 2 = 1 → cell 782 t 3 2 = false)
    (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1) : cell 782 t 4 1 = true := by
  obtain ⟨a,b⟩ := dark_iff.mp h
  exact (orbit (fun u hu p _ _ => ⟨a u hu p, b u hu p⟩) t ht ho).1.2.2.1

theorem main : H1 → H2 → OMA.R_oeis_a284024_R1_H2_R1.H2 := by
  intro a b t ht ho
  exact light_of_dark (dark_iff.mpr ⟨a,b⟩) t (by omega) (by omega)

end OMA.R_oeis_a284024_R1_H2_R1_H2_R1
