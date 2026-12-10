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


namespace VertexColoringSearch

open OMA.S_wp_vertex_coloring_game Function

private def innerEdges : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,5),(3,6),(4,6),(5,6)]
private def forbiddenEdges : List (Nat × Nat) :=
  [(0,9),(1,9),(2,9),(3,7),(3,9),(4,9),(5,9),(6,7),(6,8)]
private def exampleGraph : SimpleGraph (Fin 10) where
  Adj x y := x ≠ y ∧ (min x.val y.val, max x.val y.val) ∈ innerEdges ++ forbiddenEdges
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, by simpa [min_comm x.val y.val, max_comm x.val y.val] using h.2⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

private instance : DecidableRel exampleGraph.Adj := by
  intro x y
  change Decidable (x ≠ y ∧ (min x.val y.val,max x.val y.val) ∈ innerEdges ++ forbiddenEdges)
  infer_instance

private def oldState : Fin 10 → Option (Fin 3) :=
  ![none,none,none,none,none,none,none,some 0,some 1,some 2]
private def colorsUp : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
private def freshState : Fin 10 → Option (Fin 4) := update (Option.map colorsUp ∘ oldState) 6 (some 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem oldWin : AliceWinsFrom exampleGraph 3 .bob oldState := by
  apply (decideWin_correct exampleGraph 7 .bob oldState (by decide +kernel)).mp
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem newLoss : ¬ AliceWinsFrom exampleGraph 4 .alice freshState := by
  intro h
  have hw := (decideWin_correct exampleGraph 6 .alice freshState (by decide +kernel)).mpr h
  have hl : decideWin exampleGraph 6 .alice freshState = false := by decide +kernel
  rw [hl] at hw
  contradiction

private theorem notMultipartite : ¬ ∃ part : Fin 10 → Fin 10,
    ∀ x y, exampleGraph.Adj x y ↔ part x ≠ part y := by
  rintro ⟨part,h⟩
  have h02 : part 0 = part 2 := by
    by_contra hb
    exact (by decide : ¬exampleGraph.Adj 0 2) ((h 0 2).mpr hb)
  have h24 : part 2 = part 4 := by
    by_contra hb
    exact (by decide : ¬exampleGraph.Adj 2 4) ((h 2 4).mpr hb)
  exact (h 0 4).mp (by decide) (h02.trans h24)

private theorem lastColor : (3 : Fin 4) ∉ Set.range colorsUp := by
  rintro ⟨c,hc⟩
  have he : c.val = 3 := congrArg Fin.val hc
  omega

theorem exact_counterexample_three : ¬ OMA.R_wp_vertex_coloring_game_R1_H2_R2.H2 := by
  intro h
  exact newLoss (h 10 3 exampleGraph (by decide) notMultipartite oldState
    (by decide +kernel) (by decide +kernel) oldWin colorsUp 6 3 (by decide) lastColor
    (by decide +kernel))

end VertexColoringSearch


theorem OMA.disproof : ¬ (OMA.R_wp_vertex_coloring_game_R1_H2_R2.H2) :=
  VertexColoringSearch.exact_counterexample_three

#print axioms OMA.disproof
