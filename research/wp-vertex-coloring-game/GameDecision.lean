import OMAReductions.R_wp_vertex_coloring_game_R1_H2_R2

namespace VertexColoringSearch

open OMA.S_wp_vertex_coloring_game Function

variable {n k : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def full (s : Fin n → Option (Fin k)) : Prop := ∀ v, ∃ c, s v = some c

private instance (s : Fin n → Option (Fin k)) : Decidable (full s) := by
  unfold full
  infer_instance

private instance (s : Fin n → Option (Fin k)) (v : Fin n) (c : Fin k) :
    Decidable (LegalMove G s v c) := by
  unfold LegalMove
  infer_instance

private instance (s : Fin n → Option (Fin k)) : Decidable (NoBlockedVertex G s) := by
  unfold NoBlockedVertex
  infer_instance

def vacancies (s : Fin n → Option (Fin k)) : Nat :=
  (Finset.univ.filter fun v => s v = none).card

def decideWin : Nat → Player → (Fin n → Option (Fin k)) → Bool
  | 0, _, s => decide (full s)
  | fuel + 1, .alice, s => decide (full s) || (decide (NoBlockedVertex G s) &&
      decide (∃ v c, LegalMove G s v c ∧ decideWin fuel .bob (update s v (some c)) = true))
  | fuel + 1, .bob, s => decide (full s) || (decide (NoBlockedVertex G s) &&
      decide (∀ v c, LegalMove G s v c → decideWin fuel .alice (update s v (some c)) = true))

private theorem vacancy_lt {s : Fin n → Option (Fin k)} {v : Fin n} {c : Fin k}
    (hv : s v = none) : vacancies (update s v (some c)) < vacancies s := by
  unfold vacancies
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨v, by simp [hv], by simp⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_cases h : w = v
    · subst w
      simp at hw
    · rwa [update_of_ne h] at hw

private theorem full_of_no_vacancies {s : Fin n → Option (Fin k)} (hz : vacancies s = 0) : full s := by
  intro v
  cases h : s v with
  | some c => exact ⟨c,rfl⟩
  | none =>
    have hp : 0 < vacancies s := Finset.card_pos.mpr ⟨v, by simp [h]⟩
    omega

theorem decideWin_correct (fuel : Nat) (turn : Player) (s : Fin n → Option (Fin k))
    (bound : vacancies s ≤ fuel) : decideWin G fuel turn s = true ↔ AliceWinsFrom G k turn s := by
  induction fuel generalizing turn s with
  | zero =>
    have h := full_of_no_vacancies (Nat.eq_zero_of_le_zero bound)
    exact ⟨fun _ => .complete _ _ h, fun _ => decide_eq_true h⟩
  | succ fuel ih =>
    cases turn with
    | alice =>
      simp only [decideWin, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (hf | ⟨hr,v,c,hl,hwin⟩)
        · exact .complete _ _ hf
        · exact .alice _ hr v c hl ((ih .bob _ (by have := vacancy_lt (c := c) hl.1; omega)).mp hwin)
      · intro h
        cases h with
        | complete _ _ hf => exact Or.inl hf
        | alice _ hr v c hl hwin =>
          exact Or.inr ⟨hr,v,c,hl,(ih .bob _ (by have := vacancy_lt (c := c) hl.1; omega)).mpr hwin⟩
    | bob =>
      simp only [decideWin, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (hf | ⟨hr,hw⟩)
        · exact .complete _ _ hf
        · apply AliceWinsFrom.bob _ hr
          intro v c hl
          exact (ih .alice _ (by have := vacancy_lt (c := c) hl.1; omega)).mp (hw v c hl)
      · intro h
        cases h with
        | complete _ _ hf => exact Or.inl hf
        | bob _ hr hw =>
          refine Or.inr ⟨hr,fun v c hl => ?_⟩
          exact (ih .alice _ (by have := vacancy_lt (c := c) hl.1; omega)).mpr (hw v c hl)

end VertexColoringSearch
