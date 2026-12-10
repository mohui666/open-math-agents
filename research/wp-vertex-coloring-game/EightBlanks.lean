import GameDecision

namespace VertexColoringSearch

open OMA.S_wp_vertex_coloring_game Function

private def innerEdges : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,5),(3,6),(4,6),(5,6)]
private def forbiddenEdges : List (Nat × Nat) :=
  [(0,10),(2,10),(9,10),(0,9),(1,9),(2,9),(3,7),(3,9),(4,9),(5,9),(6,7),(6,8)]
private def exampleGraph : SimpleGraph (Fin 11) where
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

private def oldState : Fin 11 → Option (Fin 3) :=
  ![none,none,none,none,none,none,none,some 0,some 1,some 2,none]
private def colorsUp : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
private def freshState : Fin 11 → Option (Fin 4) := update (Option.map colorsUp ∘ oldState) 6 (some 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem oldWin : AliceWinsFrom exampleGraph 3 .bob oldState := by
  apply (decideWin_correct exampleGraph 8 .bob oldState (by decide +kernel)).mp
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem newLoss : ¬ AliceWinsFrom exampleGraph 4 .alice freshState := by
  intro h
  have hw := (decideWin_correct exampleGraph 7 .alice freshState (by decide +kernel)).mpr h
  have hl : decideWin exampleGraph 7 .alice freshState = false := by decide +kernel
  rw [hl] at hw
  contradiction

private theorem notMultipartite : ¬ ∃ part : Fin 11 → Fin 11,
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

theorem eight_blank_three_color_counterexample : ¬ OMA.R_wp_vertex_coloring_game_R1_H2_R2.H2 := by
  intro h
  exact newLoss (h 11 3 exampleGraph (by decide) notMultipartite oldState
    (by decide +kernel) (by decide +kernel) oldWin colorsUp 6 3 (by decide) lastColor
    (by decide +kernel))

theorem eight_blank_witness : ∃ (G : SimpleGraph (Fin 11)) (s : Fin 11 → Option (Fin 3))
    (e : Fin 3 ↪ Fin 4) (v : Fin 11) (d : Fin 4),
    (¬ ∃ part : Fin 11 → Fin 11, ∀ x y, G.Adj x y ↔ part x ≠ part y) ∧
    (∀ x y c, G.Adj x y → s x = some c → s y ≠ some c) ∧
    (∀ c, ∃ w, s w = some c) ∧ s v = none ∧ d ∉ Set.range e ∧
    (Finset.univ.filter fun w => s w = none).card = 8 ∧
    AliceWinsFrom G 3 .bob s ∧ ¬ AliceWinsFrom G 4 .alice (update (Option.map e ∘ s) v (some d)) :=
  ⟨exampleGraph, oldState, colorsUp, 6, 3, notMultipartite, by decide +kernel,
    by decide +kernel, by decide, lastColor, by decide +kernel, oldWin, newLoss⟩

end VertexColoringSearch

#print axioms VertexColoringSearch.eight_blank_witness
