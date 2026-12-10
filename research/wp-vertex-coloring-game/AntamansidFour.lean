import GameDecision

namespace VertexColoringSearch

open OMA.S_wp_vertex_coloring_game Function

private def innerEdges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(1,5),(3,4),(3,5),(4,5)]
private def forbiddenEdges : List (Nat × Nat) :=
  [(0,7),(0,8),(0,9),(1,6),(1,7),(2,6),(2,7),(2,8),
   (3,6),(3,9),(4,6),(4,8),(5,6),(5,7)]

private def exampleGraph : SimpleGraph (Fin 10) where
  Adj x y := x ≠ y ∧ (min x.val y.val, max x.val y.val) ∈ innerEdges ++ forbiddenEdges
  symm := by
    constructor
    intro x y h
    simpa [min_comm x.val y.val, max_comm x.val y.val] using And.intro h.1.symm h.2
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

private instance : DecidableRel exampleGraph.Adj := by
  intro x y
  change Decidable (x ≠ y ∧ (min x.val y.val,max x.val y.val) ∈ innerEdges ++ forbiddenEdges)
  infer_instance

private def oldState : Fin 10 → Option (Fin 4) :=
  ![none,none,none,none,none,none,some 0,some 1,some 2,some 3]
private def colorsUp : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
private def freshState : Fin 10 → Option (Fin 5) := update (Option.map colorsUp ∘ oldState) 0 (some 4)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem oldWin : AliceWinsFrom exampleGraph 4 .bob oldState := by
  apply (decideWin_correct exampleGraph 6 .bob oldState (by decide +kernel)).mp
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem newLoss : ¬ AliceWinsFrom exampleGraph 5 .alice freshState := by
  intro h
  have hw := (decideWin_correct exampleGraph 5 .alice freshState (by decide +kernel)).mpr h
  have hl : decideWin exampleGraph 5 .alice freshState = false := by decide +kernel
  rw [hl] at hw
  contradiction

private theorem notMultipartite : ¬ ∃ part : Fin 10 → Fin 10,
    ∀ x y, exampleGraph.Adj x y ↔ part x ≠ part y := by
  rintro ⟨part,h⟩
  have h02 : part 0 = part 2 := by
    by_contra hb
    exact (by decide : ¬exampleGraph.Adj 0 2) ((h 0 2).mpr hb)
  have h23 : part 2 = part 3 := by
    by_contra hb
    exact (by decide : ¬exampleGraph.Adj 2 3) ((h 2 3).mpr hb)
  exact (h 0 3).mp (by decide) (h02.trans h23)

private theorem lastColor : (4 : Fin 5) ∉ Set.range colorsUp := by
  rintro ⟨c,hc⟩
  have he : c.val = 4 := congrArg Fin.val hc
  omega

theorem exact_counterexample : ¬ OMA.R_wp_vertex_coloring_game_R1_H2_R2.H2 := by
  intro h
  exact newLoss (h 10 4 exampleGraph (by decide) notMultipartite oldState
    (by decide +kernel) (by decide +kernel) oldWin colorsUp 0 4 (by decide) lastColor
    (by decide +kernel))

end VertexColoringSearch

#print axioms VertexColoringSearch.exact_counterexample
