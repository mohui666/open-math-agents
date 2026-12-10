import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
# A paired second neighborhood forces an eight-cycle

For a square-free graph with independent root neighborhood, minimum degree three,
and bipartite root deletion, order at most two plus three times the root degree forces a simple eight-cycle.
For the larger graphs the two outstanding cases are vertex-minimal bipartite cores and
nonbipartite graphs whose root deletion has no induced subgraph of minimum degree three.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset

-- The disjoint-neighborhood count is adapted from BobAlex1234's merged reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/125835

/-- Selecting two children of each root neighbor leaves at most one residual vertex. -/
theorem paired_residual_layer {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hsq : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    (hind : ∀ u v, G.Adj r u → G.Adj r v → u ≠ v → ¬ G.Adj u v)
    (hsmall : Fintype.card V ≤ 2 + 3 * G.degree r) :
    ∃ (F : V → Prop) (par : V → V) (z : V), ¬ F z ∧ z ≠ r ∧ ¬ G.Adj r z ∧
      (∀ x, F x → x ≠ r ∧ ¬ G.Adj r x ∧ G.Adj r (par x) ∧ G.Adj (par x) x) ∧
      (∀ x y t, F x → F y → F t → par x = par y → par x = par t → x ≠ y → x ≠ t → y = t) ∧
      (∀ x, F x ∨ x = z → ∀ prev : V, ∃ y, (F y ∨ y = z) ∧ G.Adj x y ∧ y ≠ prev) := by
  classical
  have hr := hmin r
  let N := G.neighborFinset r
  have hN : N.card = G.degree r := by rw [card_neighborFinset_eq_degree]
  have hrN : r ∉ N := G.notMem_neighborFinset_self r
  let S0 := insert r N
  have hS0 : S0.card = N.card + 1 := by rw [card_insert_of_notMem hrN]
  let E : V → Finset V := fun u => G.neighborFinset u \ S0
  have hE : ∀ u ∈ N, 2 ≤ (E u).card := by
    intro u hu
    have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
    have honly : G.neighborFinset u ∩ S0 = {r} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwS⟩ := mem_inter.mp hw
        have huw := (G.mem_neighborFinset u w).mp hwN
        rcases mem_insert.mp hwS with rfl | hwN1
        · exact mem_singleton_self _
        · exfalso
          exact hind u w hru ((G.mem_neighborFinset r w).mp hwN1) (G.ne_of_adj huw) huw
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset u r).mpr hru.symm, mem_insert_self _ _⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset u) S0
    dsimp [E]
    rw [honly, card_singleton, card_neighborFinset_eq_degree] at hadd
    have h3 := hmin u
    omega
  have hdisj : (N : Set V).PairwiseDisjoint E := by
    intro u1 hu1 u2 hu2 hne
    change Disjoint (E u1) (E u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hu1w := (G.mem_neighborFinset u1 w).mp h1.1
    have hu2w := (G.mem_neighborFinset u2 w).mp h2.1
    have hru1 := (G.mem_neighborFinset r u1).mp hu1
    have hru2 := (G.mem_neighborFinset r u2).mp hu2
    have hrw : r ≠ w := by
      intro h
      exact h1.2 (by rw [← h]; exact mem_insert_self _ _)
    exact hsq r u1 w u2 hrw hne hru1 hu1w.symm hru2 hu2w.symm

  let P (u : V) : Finset V := if hu : u ∈ N then (exists_subset_card_eq (hE u hu)).choose else ∅
  have hprop (u) (hu : u ∈ N) : P u ⊆ E u ∧ (P u).card = 2 := by
    simpa only [P, dif_pos hu] using (exists_subset_card_eq (hE u hu)).choose_spec
  have hdP : (N : Set V).PairwiseDisjoint P := by
    intro a ha b hb hab
    exact (hdisj ha hb hab).mono (hprop a ha).1 (hprop b hb).1
  let C := N.biUnion P
  have hC : C.card = 2 * N.card := by
    rw [show C = N.biUnion P from rfl, card_biUnion hdP,
      sum_congr rfl (fun i hi => (hprop i hi).2)]
    simp [mul_comm]
  have hCS : Disjoint S0 C := by
    rw [Finset.disjoint_left]
    intro w hwS hwC
    obtain ⟨u,hu,hw⟩ := mem_biUnion.mp hwC
    exact (mem_sdiff.mp ((hprop u hu).1 hw)).2 hwS
  have hT : (S0 ∪ C).card = 1 + 3 * G.degree r := by
    rw [card_union_of_disjoint hCS, hS0, hC, hN]
    omega
  let T := univ \ (S0 ∪ C)
  have hsmallT : T.card ≤ 1 := by
    rw [show T = univ \ (S0 ∪ C) from rfl, card_sdiff_of_subset (subset_univ _), card_univ, hT]
    omega
  have hCnonempty : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hzS,hrest⟩ : ∃ z : V, z ∉ S0 ∧ ∀ x, x ∉ S0 → x ∉ C → x = z := by
    by_cases h : T.Nonempty
    · obtain ⟨w,hw⟩ := h
      have hw' := not_or.mp (fun h' => (mem_sdiff.mp hw).2 (mem_union.mpr h'))
      refine ⟨w, hw'.1, fun x hx hc => ?_⟩
      exact (card_le_one.mp hsmallT) x (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim hx hc⟩) w hw
    · obtain ⟨w,hw⟩ := hCnonempty
      refine ⟨w, fun h => disjoint_left.mp hCS h hw, fun x hx hc => ?_⟩
      exact False.elim (h ⟨x,mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim hx hc⟩⟩)
  let F (x : V) := x ∈ C ∧ x ≠ z
  let par (x : V) := if hx : x ∈ C then (mem_biUnion.mp hx).choose else r
  have hpar {x} (hx : x ∈ C) : par x ∈ N ∧ x ∈ P (par x) := by
    simp only [par, dif_pos hx]
    exact (mem_biUnion.mp hx).choose_spec
  have hS {x} : x ∉ S0 ↔ F x ∨ x = z := by
    constructor
    · intro h
      by_cases hx : x ∈ C
      · by_cases hne : x = z
        · exact Or.inr hne
        · exact Or.inl ⟨hx,hne⟩
      · exact Or.inr (hrest _ h hx)
    · rintro (hf | rfl)
      · exact fun h => disjoint_left.mp hCS h hf.1
      · exact hzS
  have kernel {x} (hx : x ∉ S0) : x ≠ r ∧ ¬ G.Adj r x := by
    simpa only [S0, mem_insert, N, G.mem_neighborFinset, not_or] using hx
  refine ⟨F,par,z,fun h => h.2 rfl,(kernel hzS).1,(kernel hzS).2,?_,?_,?_⟩
  · intro x hx
    have he := (hprop _ (hpar hx.1).1).1 (hpar hx.1).2
    exact ⟨(kernel (hS.mpr (Or.inl hx))).1,(kernel (hS.mpr (Or.inl hx))).2,
      (G.mem_neighborFinset _ _).mp (hpar hx.1).1,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp he).1⟩
  · intro x y t hx hy ht hxy hxt nxy nxt
    by_contra nyt
    have he : ({x,y,t} : Finset V) ⊆ P (par x) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (hpar hx.1).2
      · exact hxy ▸ (hpar hy.1).2
      · exact hxt ▸ (hpar ht.1).2
    have hcard := card_le_card he
    rw [(hprop _ (hpar hx.1).1).2] at hcard
    simp [nxy,nxt,nyt] at hcard
  · intro x hx prev
    have hxS := hS.mpr hx
    by_contra! hn
    let M := G.neighborFinset x ∩ S0
    have hM : M.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      have split {u} (hu : u ∈ M) : G.Adj x u ∧ G.Adj r u := by
        have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1
        refine ⟨e,?_⟩
        rcases mem_insert.mp (mem_inter.mp hu).2 with rfl | h
        · exact False.elim ((kernel hxS).2 e.symm)
        · exact (G.mem_neighborFinset _ _).mp h
      have ha' := split ha
      have hb' := split hb
      by_contra hab
      exact hsq _ _ _ _ (kernel hxS).1 hab ha'.1 ha'.2 hb'.1 hb'.2
    have hsub : G.neighborFinset x ⊆ insert prev M := by
      intro y hy
      by_cases h : y ∈ S0
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hy,h⟩)
      · exact mem_insert.mpr (Or.inl (hn y (hS.mp h) ((G.mem_neighborFinset _ _).mp hy)))
    have hcount := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_neighborFinset_eq_degree] at hcount
    have := hmin x
    omega

open SimpleGraph

theorem octagon {V : Type*} {G : SimpleGraph V} {u0 u1 u2 u3 u4 u5 u6 u7 : V}
    (e01 : G.Adj u0 u1) (e12 : G.Adj u1 u2) (e23 : G.Adj u2 u3) (e34 : G.Adj u3 u4)
    (e45 : G.Adj u4 u5) (e56 : G.Adj u5 u6) (e67 : G.Adj u6 u7) (e70 : G.Adj u7 u0)
    (uniq : [u1,u2,u3,u4,u5,u6,u7,u0].Nodup) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  let c := SimpleGraph.Walk.cons e01 (.cons e12 (.cons e23 (.cons e34
    (.cons e45 (.cons e56 (.cons e67 (.cons e70 .nil)))))))
  exact ⟨u0, c, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨SimpleGraph.Walk.IsPath.mk' uniq, by change 3 ≤ 8; decide⟩, rfl⟩

theorem four_different_parents {V : Type*} {G : SimpleGraph V} {r : V}
    {F : V → Prop} {par : V → V}
    (layer : ∀ x, F x → x ≠ r ∧ ¬ G.Adj r x ∧ G.Adj r (par x) ∧ G.Adj (par x) x)
    {x0 x1 x2 x3 x4 : V}
    (f0 : F x0) (f1 : F x1) (f2 : F x2) (f3 : F x3) (f4 : F x4)
    (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 x4)
    (simple : [x0,x1,x2,x3,x4].Nodup) (different : par x0 ≠ par x4) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  have apart {x y : V} (hx : F x) (hy : F y) : x ≠ par y := by
    intro h
    exact (layer x hx).2.1 (h ▸ (layer y hy).2.2.1)
  have parent_ne_root {x : V} (hx : F x) : par x ≠ r := (layer x hx).2.2.1.ne.symm
  have root_ne {x : V} (hx : F x) : x ≠ r := (layer x hx).1
  apply octagon (layer x0 f0).2.2.1 (layer x0 f0).2.2.2 e01 e12 e23 e34
     (layer x4 f4).2.2.2.symm (layer x4 f4).2.2.1.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at simple ⊢
  grind

/-- Any simple path of eight edges among vertices in paired fibers forces an eight-cycle. -/
theorem eight_children_path {V : Type*} {G : SimpleGraph V} {r : V}
    {F : V → Prop} {par : V → V}
    (layer : ∀ x, F x → x ≠ r ∧ ¬ G.Adj r x ∧ G.Adj r (par x) ∧ G.Adj (par x) x)
    (paired : ∀ x y z, F x → F y → F z → par x = par y → par x = par z →
      x ≠ y → x ≠ z → y = z)
    (w : ℕ → V) (hw : ∀ i, i ≤ 8 → F (w i))
    (edge : ∀ i, i < 8 → G.Adj (w i) (w (i+1)))
    (inj : ∀ i j, i ≤ 8 → j ≤ 8 → i ≠ j → w i ≠ w j) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  by_contra h
  have shared (i : ℕ) (hi : i ≤ 4) : par (w i) = par (w (i+4)) := by
    by_contra diff
    apply h
    apply four_different_parents layer (hw i (by omega)) (hw (i+1) (by omega))
        (hw (i+2) (by omega)) (hw (i+3) (by omega)) (hw (i+4) (by omega))
        (edge i (by omega)) (edge (i+1) (by omega)) (edge (i+2) (by omega))
        (edge (i+3) (by omega)) _ diff
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true, not_false_eq_true]
    repeat' apply And.intro
    all_goals apply inj <;> omega
  exact inj 0 8 (by decide) (by decide) (by decide)
    (paired (w 4) (w 0) (w 8) (hw 4 (by decide)) (hw 0 (by decide)) (hw 8 (by decide))
      (shared 0 (by decide)).symm (shared 4 (by decide))
      (inj 4 0 (by decide) (by decide) (by decide))
      (inj 4 8 (by decide) (by decide) (by decide)))

/-- A bipartite residual cycle with at most one vertex outside the paired child layer
forces an eight-cycle in the original graph. Rotate the possible exceptional vertex to the start. -/
theorem residual_cycle {V : Type*} {G : SimpleGraph V} {r : V}
    {F : V → Prop} {par : V → V}
    (layer : ∀ x, F x → x ≠ r ∧ ¬ G.Adj r x ∧ G.Adj r (par x) ∧ G.Adj (par x) x)
    (paired : ∀ x y z, F x → F y → F z → par x = par y → par x = par z →
      x ≠ y → x ≠ z → y = z)
    (hsq : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) (he : Even c.length) (hv : ¬G.Adj r v)
    (hF : ∀ i : ℕ, 0 < i → i < c.length → F (c.getVert i)) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = 8 := by
  have distinct {i j : ℕ} (hi : i < c.length) (hj : j < c.length) (hne : i ≠ j) :
      c.getVert i ≠ c.getVert j :=
    fun q => hne (hc.getVert_injOn' (by change i ≤ c.length - 1; omega)
      (by change j ≤ c.length - 1; omega) q)
  obtain ⟨q, hq⟩ := he
  have hmin := hc.three_le_length
  by_cases big : 10 ≤ c.length
  · apply eight_children_path layer paired (fun i => c.getVert (i+1))
    · exact fun i hi => hF _ (by omega) (by omega)
    · exact fun i hi => c.adj_getVert_succ (by omega)
    · intro i j hi hj h
      exact distinct (by omega) (by omega) (by omega)
  have casesL : c.length = 4 ∨ c.length = 6 ∨ c.length = 8 := by omega
  rcases casesL with h4 | h6 | h8
  · have h40 : c.getVert 4 = c.getVert 0 := by simp [← h4]
    have last : G.Adj (c.getVert 0) (c.getVert 3) :=
      h40 ▸ (c.adj_getVert_succ (i := 3) (by omega)).symm
    exact False.elim <| hsq _ _ _ _ (distinct (by omega) (by omega) (by decide : 0 ≠ 2))
      (distinct (by omega) (by omega) (by decide : 1 ≠ 3))
      (c.adj_getVert_succ (i := 0) (by omega)) (c.adj_getVert_succ (i := 1) (by omega)).symm
      last (c.adj_getVert_succ (i := 2) (by omega))
  · have f (i : ℕ) (h : 0 < i ∧ i ≤ 5) := hF i h.1 (by omega)
    have h5 : [c.getVert 1, c.getVert 2, c.getVert 3, c.getVert 4, c.getVert 5].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      repeat' apply And.intro
      all_goals apply distinct <;> omega
    by_cases shared : par (c.getVert 1) = par (c.getVert 5)
    · have p1 := layer _ (f 1 (by decide))
      have p5 := layer _ (f 5 (by decide))
      have hPar : v ≠ par (c.getVert 1) := fun h => hv (h ▸ p1.2.2.1)
      have h01 : G.Adj (c.getVert 1) v := by simpa using (c.adj_getVert_succ (i := 0) (by omega)).symm
      have h50 : G.Adj (c.getVert 5) v := by
        have h := c.adj_getVert_succ (i := 5) (by omega)
        simpa [show 5+1 = c.length by omega] using h
      exact False.elim <| hsq _ _ _ _ (distinct (by omega) (by omega) (by decide : 1 ≠ 5))
        hPar h01 h50 p1.2.2.2.symm (shared.symm ▸ p5.2.2.2.symm)
    · exact four_different_parents layer (f 1 (by decide)) (f 2 (by decide)) (f 3 (by decide))
        (f 4 (by decide)) (f 5 (by decide)) (c.adj_getVert_succ (i:=1) (by omega))
        (c.adj_getVert_succ (i:=2) (by omega)) (c.adj_getVert_succ (i:=3) (by omega))
        (c.adj_getVert_succ (i:=4) (by omega)) h5 shared
  · exact ⟨v, c, hc, h8⟩

/-- A finite graph in which a walk may always extend without immediate reversal contains a cycle. -/
theorem residual_has_cycle {X : Type*} [Finite X] [Nonempty X] (H : SimpleGraph X)
    (step : ∀ x prev : X, ∃ y : X, H.Adj x y ∧ y ≠ prev) :
    ∃ (u : X) (c : H.Walk u u), c.IsCycle := by
  classical
  by_contra no
  have forest : H.IsAcyclic := fun {_} c hc => no ⟨_, c, hc⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  obtain ⟨y, hy, hne⟩ := step u p.snd
  apply hne
  apply forest.eq_snd_of_adj_start hp hy
  by_contra outside
  have hext := hmax y v (p.cons hy.symm) ((Walk.cons_isPath_iff ..).mpr ⟨hp, outside⟩)
  simp at hext

/-- In a two-colored punctured graph, at most one vertex outside the paired child layer
cannot prevent an eight-cycle. -/
theorem one_far_octagon {V : Type*} [Finite V] (G : SimpleGraph V)
    (r z : V) {F : V → Prop} {par : V → V}
    (hsq : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    (color : V → Bool) (hcol : ∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v)
    (hzr : z ≠ r) (hzNear : ¬G.Adj r z)
    (layer : ∀ x, F x → x ≠ r ∧ ¬G.Adj r x ∧ G.Adj r (par x) ∧ G.Adj (par x) x)
    (paired : ∀ x y z, F x → F y → F z → par x = par y → par x = par z →
      x ≠ y → x ≠ z → y = z)
    (rawNext : ∀ x, F x ∨ x = z → ∀ prev, ∃ y, (F y ∨ y = z) ∧ G.Adj x y ∧ y ≠ prev) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = 8 := by
  classical
  let S : Set V := {x | F x ∨ x = z}
  let H := G.induce S
  let zz : S := ⟨z, Or.inr rfl⟩
  let : Nonempty S := ⟨zz⟩
  have step (x prev : S) : ∃ y : S, H.Adj x y ∧ y ≠ prev := by
    obtain ⟨y, hy, hadj, hne⟩ := rawNext x x.property prev
    exact ⟨⟨y, hy⟩, hadj, fun h => hne (congrArg Subtype.val h)⟩
  have apart (x : S) : (x : V) ≠ r ∧ ¬G.Adj r x := by
    rcases x.property with hx | hx
    · exact ⟨(layer x hx).1, (layer x hx).2.1⟩
    · exact hx ▸ ⟨hzr, hzNear⟩
  let co : H.Coloring Bool := Coloring.mk (fun x => color x.val)
    (fun {x y} h => hcol _ _ (apart x).1 (apart y).1 h)
  let emb : H ↪g G := SimpleGraph.Embedding.induce S
  have close {u : S} (w : H.Walk u u) (hw : w.IsCycle)
      (good : ∀ i, 0 < i → i < w.length → F (w.getVert i).val) :
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
    apply residual_cycle layer paired hsq (w.map emb.toHom)
    · exact (Walk.isCycle_map_iff_of_injective emb.injective).mpr hw
    · simpa only [Walk.length_map] using (co.even_length_iff_congr w).mpr Iff.rfl
    · exact (apart u).2
    · simp only [Walk.getVert_map, Walk.length_map]
      exact good
  obtain ⟨u, w, hw⟩ := residual_has_cycle H step
  by_cases hz : zz ∈ w.support
  · let s := w.rotate zz hz
    have hs : s.IsCycle := hw.rotate hz
    apply close s hs
    intro i hi hlen
    rcases (s.getVert i).property with hF | heq
    · exact hF
    · have hEq : s.getVert i = s.getVert 0 := by
        simpa using (Subtype.ext heq : s.getVert i = zz)
      have := hs.getVert_injOn' (by change i ≤ s.length - 1; omega)
        (by change 0 ≤ s.length - 1; omega) hEq
      omega
  · apply close w hw
    intro i _ _
    rcases (w.getVert i).property with hF | heq
    · exact hF
    · exact False.elim (hz ((Subtype.ext heq : w.getVert i = zz) ▸ w.getVert_mem_support i))

/-- The two smallest possible orders already force an eight-cycle. -/
theorem small_order_octagon {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hsq : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    (color : V → Bool) (hcol : ∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v)
    (hind : ∀ u v, G.Adj r u → G.Adj r v → u ≠ v → ¬ G.Adj u v)
    (hsmall : Fintype.card V ≤ 2 + 3 * G.degree r) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = 8 := by
  obtain ⟨F,par,z,_,hzr,hzN,layer,paired,step⟩ := paired_residual_layer G r hmin hsq hind hsmall
  exact one_far_octagon G r z hsq color hcol hzr hzN layer paired step

/-- Every vertex in a square-free, octagon-free bipartite
graph obeys the strengthened order bound. -/
theorem bipartite_order_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hsq : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    (color : V → Bool) (hcol : ∀ u v, G.Adj u v → color u ≠ color v)
    (h8 : ¬ ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = 8)
    (r : V) : 3 + 3 * G.degree r ≤ Fintype.card V := by
  by_contra! small
  apply h8
  apply small_order_octagon G r hmin hsq color (fun u v _ _ => hcol u v) _ (by omega)
  intro u v hru hrv _ huv
  have same {a b t : Bool} (ha : t ≠ a) (hb : t ≠ b) : a = b := by
    cases a <;> cases b <;> cases t <;> simp_all
  exact hcol u v huv (same (hcol r u hru) (hcol r v hrv))

open SimpleGraph Finset

theorem induced_degree_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v.val)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨u.property, ((G.induce (S : Set V)).mem_neighborFinset v u).mp hu⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro y hy
    obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hy
    exact ⟨⟨y, hs⟩, ((G.induce (S : Set V)).mem_neighborFinset v _).mpr ha, rfl⟩

theorem cubic_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (minimal : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 2) (v : V) :
    ∃ x, G.Adj v x ∧ G.degree x = 3 := by
  classical
  have pos : 0 < (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; have := hmin v; omega
  obtain ⟨other, hother⟩ := Finset.card_pos.mp pos
  have hne : other ≠ v := ((G.mem_neighborFinset v other).mp hother).ne.symm
  have hn : (univ.erase v).Nonempty := ⟨other, by simp [hne]⟩
  have hp : univ.erase v ≠ univ := by
    intro heq
    have hv : v ∈ (univ.erase v) := by rw [heq]; exact Finset.mem_univ v
    exact Finset.notMem_erase v univ hv
  obtain ⟨x, _, hx⟩ := minimal (univ.erase v) hn hp
  have eqN : (univ.erase v).filter (G.Adj x) = (G.neighborFinset x).erase v := by ext; simp
  rw [eqN] at hx
  have hx3 := hmin x
  by_cases hv : v ∈ G.neighborFinset x
  · rw [Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree] at hx
    exact ⟨x, ((G.mem_neighborFinset x v).mp hv).symm, by omega⟩
  · rw [Finset.erase_eq_of_notMem hv, G.card_neighborFinset_eq_degree] at hx
    omega

/-- An induced vertex-minimal bipartite 3-core avoiding 4- and 8-cycles suffices. -/
theorem bipartite_from_vertex_minimal
    (restricted : ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj],
      (∀ x, 3 ≤ G.degree x) →
      (∃ color : V → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
      (∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 2) →
      (∀ v, ∃ u, G.Adj v u ∧ G.degree u = 3) →
      (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
      (¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 8) →
      ∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2^k)
    (V : Type) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hbip : ∃ color : V → Bool, ∀ u v, G.Adj u v → color u ≠ color v) :
    ∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2^k := by
  classical
  generalize hsize : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases done : ∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2^k
    · exact done
    have no8 : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 8 := by
      rintro ⟨v,p,hp,h8⟩
      exact done ⟨3,v,p,by decide,hp,h8⟩
    have no4 : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b →
        G.Adj a d → ¬G.Adj c d := by
      intro a b c d hac hbd ab cb ad cd
      let w : G.Walk a a := .cons ab (.cons cb.symm (.cons cd (.cons ad.symm .nil)))
      apply done
      refine ⟨2,a,w,by decide,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by change 3 ≤ 4; decide⟩,rfl⟩
      apply Walk.IsPath.mk'
      change [b,c,d,a].Nodup
      simp [ab.ne.symm, cb.ne.symm, ad.ne.symm, cd.ne, hac.symm, hbd]
    by_cases minimal : ∀ S : Finset V, S.Nonempty → S ≠ univ →
        ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 2
    · exact restricted V G hmin hbip minimal (cubic_neighbor G hmin minimal) no4 no8
    push Not at minimal
    obtain ⟨S, hne, hproper, high⟩ := minimal
    let : Nonempty S := hne.to_subtype
    let H := G.induce (S : Set V)
    have smaller : Fintype.card S < n := by
      rw [← hsize, Fintype.card_coe]
      simpa only [Finset.card_univ] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hproper)
    have hdeg (x : S) : 3 ≤ H.degree x := by
      rw [show H.degree x = _ from induced_degree_filter G S x]
      exact high x x.property
    obtain ⟨col, hc⟩ := hbip
    have hcol : ∃ color : S → Bool, ∀ u v, H.Adj u v → color u ≠ color v :=
      ⟨fun x => col x.val, fun x y h => hc x.val y.val h⟩
    obtain ⟨k, x, w, hk, hw, hlen⟩ := ih (Fintype.card S) smaller S H hdeg hcol rfl
    let e : H ↪g G := SimpleGraph.Embedding.induce (S : Set V)
    exact ⟨k,x.val,w.map e.toHom,hk,(Walk.isCycle_map_iff_of_injective e.injective).mpr hw,
      (w.length_map e.toHom).trans hlen⟩

/-- A vertex-minimal bipartite graph satisfying the uniform order bound. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj],
      (∀ x, 3 ≤ G.degree x) →
      (∃ color : V → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
      (∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 2) →
      (∀ v, ∃ u, G.Adj v u ∧ G.degree u = 3) →
      (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
      (¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 8) →
      (∀ r, 3 + 3 * G.degree r ≤ Fintype.card V) →
      ∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2^k

/-- The large nonbipartite case with a 2-degenerate root deletion. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    (∀ v, 3 ≤ G.degree v) → 4 ≤ G.degree r →
    (∀ u v, u ≠ r → v ≠ r → G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (G.degree r = 4 ∨ ∀ u, G.Adj r u → G.degree u = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool,
      (∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card) →
    (∀ u v, G.Adj r u → G.Adj r v → u ≠ v → ¬ G.Adj u v) →
    3 + 3 * G.degree r ≤ Fintype.card V →
    (¬ ∃ c : V → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∀ S : Finset V, S.Nonempty → r ∉ S → ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 2) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro hbi hrest V G _ _ r hmin hr htouch hor hsq hsplit hind _
  classical
  let : Nonempty V := ⟨r⟩
  obtain ⟨color,hcol,hfalse,htrue⟩ := hsplit
  have core : ∀ (X : Type) (B : SimpleGraph X) [Fintype X] [Nonempty X] [DecidableRel B.Adj],
      (∀ x, 3 ≤ B.degree x) → (∃ col : X → Bool, ∀ u v, B.Adj u v → col u ≠ col v) →
      ∃ (k : ℕ) (v : X) (w : B.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2^k := by
    apply bipartite_from_vertex_minimal
    intro X B _ _ _ hm hb hcrit hcubic sq no8
    obtain ⟨col,hcolB⟩ := hb
    exact hbi X B hm ⟨col,hcolB⟩ hcrit hcubic sq no8 (bipartite_order_bound B hm sq col hcolB no8)
  by_cases hsmall : Fintype.card V ≤ 2 + 3 * G.degree r
  · obtain ⟨v,w,hw,hl⟩ := small_order_octagon G r hmin hsq color hcol hind hsmall
    exact ⟨3,v,w,by decide,hw,hl⟩
  by_cases hg : ∃ c : V → Bool, ∀ u v, G.Adj u v → c u ≠ c v
  · exact core V G hmin hg
  by_contra hn
  apply hn
  apply hrest V G r hmin hr htouch hor hsq ⟨color,hcol,hfalse,htrue⟩ hind (by omega) hg
  intro S hne hrS
  by_contra! hbad
  let : Nonempty S := hne.to_subtype
  have hdeg (x : S) : 3 ≤ (G.induce (S : Set V)).degree x := by
    rw [induced_degree_filter G S x]
    exact hbad x x.property
  have hcolor : ∀ u v : S, (G.induce (S : Set V)).Adj u v → color u.val ≠ color v.val := by
    intro u v huv
    apply hcol u.val v.val _ _ huv
    · exact fun h => hrS (h ▸ u.property)
    · exact fun h => hrS (h ▸ v.property)
  obtain ⟨k,v,w,hk,hw,hl⟩ := core S (G.induce (S : Set V)) hdeg ⟨fun x => color x.val,hcolor⟩
  let emb : G.induce (S : Set V) ↪g G := SimpleGraph.Embedding.induce (S : Set V)
  exact hn ⟨k,v.val,w.map emb.toHom,hk,(Walk.isCycle_map_iff_of_injective emb.injective).mpr hw,
    (Walk.length_map emb.toHom w).trans hl⟩

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1
