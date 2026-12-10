import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Order.Minimal
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Four bridges and the bipartite case of the Erdős–Gyárfás conjecture

`bipartite_of_registered` shows that the mixed-neighborhood step implies the
conjecture for every nonempty finite bipartite graph of minimum degree three.
The construction attaches four copies of an edge-minimal spanning graph to a
new vertex. Every cycle is contained in one copy and projects with its length.

`RegisteredH2` reproduces `H2` in the reduction contributed by BobAlex1234,
`reductions/Erdos64.erdos_64.R3.H2.R1.H1.R2.H1.R1.H2.R1.lean`,
upstream commit `307d386b03b93f0052c000c626e8fbc8acc83a53` (PR #125835).
-/

namespace ErdosFourBridges

open SimpleGraph
open scoped Sym2

variable {V : Type*}

abbrev Vertex (V : Type*) := Option (Fin 4 × V)

def linked (G : SimpleGraph V) (x : V) : Vertex V → Vertex V → Prop
  | none, none => False
  | none, some (_, v) => v = x
  | some (_, u), none => u = x
  | some (i, u), some (j, v) => i = j ∧ G.Adj u v

def graph (G : SimpleGraph V) (x : V) : SimpleGraph (Vertex V) where
  Adj := linked G x
  symm := ⟨by
    rintro (_ | ⟨i,u⟩) (_ | ⟨j,v⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨i,u⟩)
    · simp [linked]
    · simp [linked]⟩

def tag (z : Vertex V) := z.map Prod.fst

private theorem constant_on_walk {A D : Type*} {G : SimpleGraph A} (f : A → D)
    {u v : A} (w : G.Walk u v)
    (h : ∀ {a b : A}, s(a,b) ∈ w.edges → f a = f b) :
    ∀ a ∈ w.support, f a = f u := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    have hstep : f a = f b := h (by simp)
    have htail : ∀ {y z : A}, s(y,z) ∈ w.edges → f y = f z := by
      intro y z hyz
      apply h
      simp [hyz]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact (ih htail _ hz).trans hstep.symm

/-- Each edge from the new vertex cuts off its entire copy when removed. -/
theorem bridge (G : SimpleGraph V) (x : V) (i : Fin 4) :
    (graph G x).IsBridge s(none, some (i,x)) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  let f (z : Vertex V) := tag z = some i
  have h : ∀ {a b : Vertex V}, s(a,b) ∈ w.edges → f a = f b := by
    intro a b hab
    have e := ((graph G x).deleteEdges {s(none, some (i,x))}).mem_edgeSet.mp (w.edges_subset_edgeSet hab)
    rw [SimpleGraph.deleteEdges_adj] at e
    rcases e with ⟨e, hne⟩
    rcases a with _ | ⟨j,u⟩ <;> rcases b with _ | ⟨k,v⟩
    · rfl
    · change v=x at e
      subst v
      by_cases hk : k = i
      · subst k; simp at hne
      · simp [f,tag,hk]
    · change u=x at e
      subst u
      by_cases hj : j = i
      · subst j; simp [Sym2.eq_swap] at hne
      · simp [f,tag,hj]
    · obtain ⟨he,_⟩ := e
      subst k
      rfl
  have he := constant_on_walk f w h _ w.end_mem_support
  simp [f,tag] at he

private def fiber (i : Fin 4) : Set (Vertex V) := Set.range (fun v : V => some (i,v))

/-- The subgraph induced by any one copy embeds back into the source graph. -/
private def fiberEmbedding (G : SimpleGraph V) (x : V) (i : Fin 4) :
    (graph G x).induce (fiber i) ↪g G where
  toFun a := a.val.elim x Prod.snd
  inj' := by
    rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ h
    change u=v at h
    subst v
    rfl
  map_rel_iff' := by
    rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
    change G.Adj u v ↔ i=i ∧ G.Adj u v
    simp

private theorem length_induce {A : Type*} {G : SimpleGraph A} {u v : A} {s : Set A}
    (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ s) : (w.induce s hw).length = w.length := by
  induction w with
  | nil => rfl
  | cons e w ih => simp [ih]

/-- Every cycle of the attached graph has a cycle of the same length in its
source. In fact its vertices all lie in a single copy. -/
theorem cycle_projects (G : SimpleGraph V) (x : V) {z : Vertex V}
    (c : (graph G x).Walk z z) (hc : c.IsCycle) :
    ∃ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = c.length := by
  have h : ∀ {a b : Vertex V}, s(a,b) ∈ c.edges → tag a = tag b := by
    intro a b hab
    have e := (graph G x).mem_edgeSet.mp (c.edges_subset_edgeSet hab)
    rcases a with _ | ⟨i,u⟩ <;> rcases b with _ | ⟨j,v⟩
    · rfl
    · change v=x at e; subst v
      exact ((bridge G x j).notMem_edges_of_isCycle hc hab).elim
    · change u=x at e; subst u
      rw [Sym2.eq_swap] at hab
      exact ((bridge G x i).notMem_edges_of_isCycle hc hab).elim
    · change i=j ∧ G.Adj u v at e
      simp [tag,e.1]
  have hs := constant_on_walk tag c h
  rcases z with _ | ⟨i,u⟩
  · have step := c.adj_snd hc.not_nil
    generalize hz : c.snd = y at step
    rcases y with _ | ⟨j,v⟩
    · exact step.elim
    · have hy := hs c.snd (c.getVert_mem_support 1)
      simp [tag,hz] at hy
  · have hf : ∀ v ∈ c.support, v ∈ fiber i := by
      rintro (_ | ⟨j,v⟩) hv
      · have := hs _ hv; simp [tag] at this
      · have he : j=i := by simpa [tag] using hs _ hv
        exact ⟨v, by simp [he]⟩
    let induced := c.induce (fiber i) hf
    have hci : induced.IsCycle := by
      apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
      simpa [induced] using hc
    let e := fiberEmbedding G x i
    exact ⟨_, induced.map e.toHom, hci.map e.injective, by
      rw [SimpleGraph.Walk.length_map]
      exact length_induce c hf⟩

end ErdosFourBridges

namespace ErdosFourBridges

open SimpleGraph
open scoped Sym2
open Classical

variable {V : Type*}

noncomputable def valency (G : SimpleGraph V) (v : V) : ℕ := Nat.card (G.neighborSet v)

theorem degree_valency (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = valency G v := by rw [valency,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]

variable [Fintype V]

/-- Deleting an edge between two vertices of degree at least four preserves
minimum degree three. -/
private theorem delete_safe (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (hu : 4 ≤ valency G u) (hv : 4 ≤ valency G v) (hmin : ∀ w, 3 ≤ valency G w) :
    ∀ w, 3 ≤ valency (G.deleteEdges {s(u,v)}) w := by
  classical
  simp only [← degree_valency] at hu hv hmin ⊢
  intro w
  have hne := huv.ne
  by_cases hwu : w=u
  · subst w
    have he : (G.deleteEdges {s(u,v)}).neighborFinset u = (G.neighborFinset u).erase v := by
      ext z
      simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff, Finset.mem_erase]
      aesop
    rw [← card_neighborFinset_eq_degree,he,Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),card_neighborFinset_eq_degree]
    omega
  by_cases hwv : w=v
  · subst w
    have he : (G.deleteEdges {s(u,v)}).neighborFinset v = (G.neighborFinset v).erase u := by
      ext z
      simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff, Finset.mem_erase]
      aesop
    rw [← card_neighborFinset_eq_degree,he,Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),card_neighborFinset_eq_degree]
    omega
  · have he : (G.deleteEdges {s(u,v)}).neighborFinset w = G.neighborFinset w := by
      ext z
      simp [mem_neighborFinset,hwu,hwv]
    rw [← card_neighborFinset_eq_degree,he,card_neighborFinset_eq_degree]
    exact hmin w

/-- A spanning, edge-minimal subgraph preserving minimum degree three has a
cubic endpoint on every edge. -/
theorem minimal_spanning (G : SimpleGraph V) (hG : ∀ v, 3 ≤ valency G v) :
    ∃ K : SimpleGraph V, K ≤ G ∧ (∀ v, 3 ≤ valency K v) ∧
      ∀ u v, K.Adj u v → valency K u = 3 ∨ valency K v = 3 := by
  classical
  let P (K : SimpleGraph V) := K ≤ G ∧ ∀ v, 3 ≤ valency K v
  obtain ⟨K,hK⟩ := exists_minimalFor_of_wellFoundedLT P (fun K ↦ Nat.card K.edgeSet) (show ∃ K, P K from ⟨G,le_rfl,hG⟩)
  refine ⟨K,hK.prop.1,hK.prop.2, ?_⟩
  intro u v huv
  by_contra! h
  have hu := hK.prop.2 u
  have hv := hK.prop.2 v
  let L := K.deleteEdges {s(u,v)}
  have hLK : L ≤ K := K.deleteEdges_le _
  have hsafe : P L := ⟨hLK.trans hK.prop.1,delete_safe K huv (by omega) (by omega) hK.prop.2⟩
  have hlt : L < K := lt_of_le_of_ne hLK (by
    intro he
    have h' : L.Adj u v := he ▸ huv
    simp [L] at h')
  apply hK.not_lt hsafe
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet]
  exact Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono hlt)

/-- A vertex can be chosen so that adding a bridge at it preserves the
cubic-endpoint condition on its original incident edges. -/
theorem exists_attachment [Nonempty V] (G : SimpleGraph V)
    (hedge : ∀ u v, G.Adj u v → valency G u=3 ∨ valency G v=3) :
    ∃ x : V, ∀ v, G.Adj x v → valency G v=3 := by
  classical
  by_cases h : ∃ x, valency G x ≠ 3
  · obtain ⟨x,hx⟩ := h
    exact ⟨x, fun v e ↦ (hedge x v e).resolve_left hx⟩
  · exact ⟨Classical.choice inferInstance, fun v _ ↦ by_contra (fun hv ↦ h ⟨v,hv⟩)⟩

end ErdosFourBridges

namespace ErdosFourBridges

open SimpleGraph
open Classical

variable {V : Type*}

private def place (i : Fin 4) : V ↪ Vertex V :=
  ⟨fun v ↦ some (i,v), fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2⟩

private def roots (x : V) : Fin 4 ↪ Vertex V :=
  ⟨fun i ↦ some (i,x), fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).1⟩

@[simp] private theorem roots_apply (x : V) (i : Fin 4) : roots x i = some (i,x) := rfl
@[simp] private theorem place_apply (i : Fin 4) (v : V) : place i v = some (i,v) := rfl

section Finite
variable [Fintype V]

theorem degree_hub (G : SimpleGraph V) (x : V) : (graph G x).degree none = 4 := by
  classical
  have hn : (graph G x).neighborFinset none = Finset.univ.map (roots x) := by
    ext z
    rw [(graph G x).mem_neighborFinset]
    rcases z with _|⟨j,v⟩ <;> simp [graph,linked,eq_comm]
  rw [← card_neighborFinset_eq_degree,hn,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem degree_copy (G : SimpleGraph V) (x : V) (i : Fin 4) (u : V) :
    (graph G x).degree (some (i,u)) = G.degree u + if u=x then 1 else 0 := by
  classical
  by_cases hu : u=x
  · subst u
    have hn : (graph G x).neighborFinset (some (i,x)) = insert none ((G.neighborFinset x).map (place i)) := by
      ext z
      rw [(graph G x).mem_neighborFinset]
      rcases z with _ | ⟨j,v⟩ <;> simp [mem_neighborFinset,graph,linked,eq_comm,and_comm]
    rw [← card_neighborFinset_eq_degree,hn,Finset.card_insert_of_notMem (by simp),Finset.card_map,card_neighborFinset_eq_degree]
    simp
  · have hn : (graph G x).neighborFinset (some (i,u)) = (G.neighborFinset u).map (place i) := by
      ext z
      rw [(graph G x).mem_neighborFinset]
      rcases z with _ | ⟨j,v⟩ <;> simp [mem_neighborFinset,graph,linked,hu,eq_comm,and_comm]
    rw [← card_neighborFinset_eq_degree,hn,Finset.card_map,card_neighborFinset_eq_degree]
    simp [hu]

end Finite

def HasDyadic (G : SimpleGraph V) : Prop := ∃ (k : ℕ) (v : V) (c : G.Walk v v),
  2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- The forbidden four-corner pattern would be a cycle of length four. -/
theorem square_free (G : SimpleGraph V) (hn : ¬HasDyadic G) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : G.Adj a b) (hcb : G.Adj c b)
    (had : G.Adj a d) : ¬G.Adj c d := by
  intro hcd
  let w : G.Walk a a := .cons hab (.cons hcb.symm (.cons hcd (.cons had.symm .nil)))
  apply hn
  refine ⟨2,a,w,by decide,?_,rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_,by change 3 ≤ 4; decide⟩
  simp [w,Walk.isPath_def,hbd,Ne.symm hac,hab.ne.symm,hcb.ne.symm,had.ne.symm,hcd.ne]

/-- Flip the colors in each copy so the four attachment points split two and two. -/
private def shiftColor (color : V → Bool) (x : V) : Vertex V → Bool
  | none => false
  | some (i,v) => if color v = color x then decide (2 ≤ i.val) else !(decide (2 ≤ i.val))

theorem coloring (G : SimpleGraph V) [Fintype V] (x : V) (color : V → Bool)
    (hcolor : ∀ u v, G.Adj u v → color u ≠ color v) :
    ∃ f : Vertex V → Bool,
      (∀ u v, u ≠ none → v ≠ none → (graph G x).Adj u v → f u ≠ f v) ∧
      2 ≤ (Finset.univ.filter (fun u => (graph G x).Adj none u ∧ f u = false)).card ∧
      2 ≤ (Finset.univ.filter (fun u => (graph G x).Adj none u ∧ f u = true)).card := by
  classical
  refine ⟨shiftColor color x, ?_, ?_, ?_⟩
  · rintro (_ | ⟨i,u⟩) (_ | ⟨j,v⟩) hu hv e <;> try contradiction
    obtain ⟨rfl,he⟩ := e
    have hn := hcolor u v he
    cases h1 : color u <;> cases h2 : color v <;> cases h3 : color x <;> simp_all [shiftColor]
  · let a : Vertex V := some (0,x)
    let b : Vertex V := some (1,x)
    have h : ({a,b} : Finset _) ⊆ (Finset.univ.filter (fun u => (graph G x).Adj none u ∧ shiftColor color x u = false)) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by simp [a,shiftColor]⟩
      · obtain rfl := Finset.mem_singleton.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by simp [b,shiftColor]⟩
    have hc : ({a,b} : Finset _).card = 2 := by simp [a,b]
    exact hc ▸ Finset.card_le_card h
  · let a : Vertex V := some (2,x)
    let b : Vertex V := some (3,x)
    have h : ({a,b} : Finset _) ⊆ (Finset.univ.filter (fun u => (graph G x).Adj none u ∧ shiftColor color x u = true)) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by simp [a,shiftColor]⟩
      · obtain rfl := Finset.mem_singleton.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by simp [b,shiftColor]⟩
    have hc : ({a,b} : Finset _).card = 2 := by simp [a,b]
    exact hc ▸ Finset.card_le_card h

end ErdosFourBridges

namespace ErdosFourBridges

open SimpleGraph

/-- Literal target of `Erdos64.erdos_64.R3.H2.R1.H1.R2.H1.R1.H2.R1.H2`. -/
def RegisteredH2 : Prop := ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    (∀ v, 3 ≤ G.degree v) → 4 ≤ G.degree r →
    (∀ u v, u ≠ r → v ≠ r → G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (G.degree r = 4 ∨ ∀ u, G.Adj r u → G.degree u = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool,
      (∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card) →
    (∀ u v, G.Adj r u → G.Adj r v → u ≠ v → ¬ G.Adj u v) →
    1 + 3 * G.degree r ≤ Fintype.card V →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- The registered mixed-neighborhood step implies the unrestricted bipartite
case of the Erdős–Gyárfás conjecture, for every finite nonempty graph. -/
theorem bipartite_of_registered (hreg : RegisteredH2) (V : Type) (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (hmin : ∀ v, 3 ≤ G.degree v) (color : V → Bool)
    (hcolor : ∀ u v, G.Adj u v → color u ≠ color v) : HasDyadic G := by
  classical
  by_contra hno
  obtain ⟨K,hKG,hKmin,hKedge⟩ := minimal_spanning G (fun v ↦ (degree_valency G v) ▸ hmin v)
  obtain ⟨x,hx⟩ := exists_attachment K hKedge
  have hnoK : ¬ HasDyadic K := by
    rintro ⟨k,v,c,hk,hc,hlen⟩
    exact hno ⟨k,v,c.mapLe hKG,hk,hc.mapLe hKG,by simpa using hlen⟩
  have hnoStar : ¬ HasDyadic (graph K x) := by
    rintro ⟨k,v,c,hk,hc,hlen⟩
    obtain ⟨v',w,hw,hlen'⟩ := cycle_projects K x c hc
    exact hnoK ⟨k,v',w,hk,hw,hlen'.trans hlen⟩
  have hub := degree_hub K x
  have hdeg (i : Fin 4) (u : V) : (graph K x).degree (some (i,u)) = valency K u + (if u=x then 1 else 0) := by
    rw [degree_copy, degree_valency K u]
  apply hnoStar
  apply hreg (Vertex V) (graph K x) none
  · rintro (_ | ⟨i,u⟩)
    · omega
    · rw [hdeg i u]; have := hKmin u; omega
  · omega
  · rintro (_ | ⟨i,u⟩) (_ | ⟨j,v⟩) hu hv e <;> try contradiction
    obtain ⟨rfl,he⟩ := e
    rw [hdeg i u, hdeg i v]
    by_cases hux : u=x
    · subst u
      right
      simp [he.ne.symm,hx v he]
    by_cases hvx : v=x
    · subst v
      left
      simp [hux,hx u he.symm]
    · simpa [hux,hvx] using hKedge u v he
  · exact Or.inl hub
  · exact fun _ _ _ _ ↦ square_free _ hnoStar
  · exact coloring K x color (fun u v he ↦ hcolor u v (hKG he))
  · rintro (_ | ⟨i,u⟩) (_ | ⟨j,v⟩) hu hv hne e <;> try contradiction
    change u=x at hu
    change v=x at hv
    obtain ⟨hij,_⟩ := e
    exact hne (by rw [hu,hv,hij])
  · have hcard := K.degree_lt_card_verts x
    rw [degree_valency] at hcard
    have := hKmin x
    rw [hub]
    simp [Vertex,Fintype.card_prod]
    omega

end ErdosFourBridges
