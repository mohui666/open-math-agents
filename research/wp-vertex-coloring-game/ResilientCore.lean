import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Card

namespace ColorConnectivity

/-- Each fixed color has m mutually interchangeable representatives, and distinct
fixed color classes are joined completely. If each vertex sees all representatives
of one class, then deleting fewer than m vertices leaves diameter at most three. -/
theorem short_walk_after_deletion {V C : Type*} {m : ℕ} (G : SimpleGraph V)
    (fixed : C → Fin m ↪ V)
    (across : ∀ a b, a ≠ b → ∀ i j, G.Adj (fixed a i) (fixed b j))
    (touch : ∀ x, ∃ a, ∀ i, G.Adj x (fixed a i))
    (S : Finset V) (small : S.card < m)
    (x y : {v : V // v ∉ S}) :
    ∃ p : (G.induce {v : V | v ∉ S}).Walk x y, p.length ≤ 3 := by
  classical
  have survives (a : C) : ∃ i, fixed a i ∉ S := by
    by_contra! h
    let embed (i : Fin m) : S := ⟨fixed a i,h i⟩
    have inj : Function.Injective embed := fun i j eq => (fixed a).injective (congrArg Subtype.val eq)
    have bound := Fintype.card_le_of_injective embed inj
    simp only [Fintype.card_fin, Fintype.card_coe] at bound
    exact (Nat.not_le_of_gt small) bound
  obtain ⟨a,ha⟩ := touch x.val
  obtain ⟨b,hb⟩ := touch y.val
  obtain ⟨i,hi⟩ := survives a
  let u : {v : V // v ∉ S} := ⟨fixed a i,hi⟩
  let H := G.induce {v : V | v ∉ S}
  have xu : H.Adj x u := ha i
  by_cases eq : a=b
  · subst b
    have uy : H.Adj u y := (hb i).symm
    exact ⟨.cons xu (.cons uy .nil), by change 2 ≤ 3; decide⟩
  · obtain ⟨j,hj⟩ := survives b
    let v : {v : V // v ∉ S} := ⟨fixed b j,hj⟩
    have uv : H.Adj u v := across a b eq i j
    have vy : H.Adj v y := (hb j).symm
    exact ⟨.cons xu (.cons uv (.cons vy .nil)), by change 3 ≤ 3; decide⟩

end ColorConnectivity
#print axioms ColorConnectivity.short_walk_after_deletion
