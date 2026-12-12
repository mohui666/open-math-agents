import Mathlib

/-!
# Mixed differences and monochromatic cubes with prescribed minima

A necessary condition for MathOverflow 293622. We first prove a uniform
stabilization result for arbitrary finite-abelian-group colorings. This
yields an ordinal descent argument, then a finite obstruction to any
fixed sequence of degree bounds on the one-coordinate derivatives.

Problem: https://mathoverflow.net/questions/293622
Registration: https://lefttosolve.com/p/mo-293622
The existence question for unrestricted colorings remains separate.
-/

open Finset
namespace BlockColor

variable {α β G : Type} [AddCommGroup G]
/-- The difference between forcing a finite set on and forcing it off. -/
def delta (f : Finset ℕ → G) (p x : Finset ℕ) : G := f (p ∪ x) - f (x \ p)

/-- Vanishing iterated differences on the Boolean algebra of finite sets. -/
def Degree : ℕ → (Finset ℕ → G) → Prop
  | 0, f => ∀ x, f x = f ∅
  | d+1, f => ∀ p : Finset ℕ, Degree d (delta f p)

/-- Independent tail directions. The empty table entry is the origin. -/
def Acts (f : Finset ℕ → G) (n : ℕ) (B : α → Finset ℕ) (g : Finset α → G) : Prop :=
  Pairwise (fun i j => Disjoint (B i) (B j)) ∧
  (∀ i x, x ∈ B i → n ≤ x) ∧
  ∀ s : Finset α, ∀ p ⊆ range n, f (p ∪ s.biUnion B) = f p + (g s - g ∅)

def Replay (f : Finset ℕ → G) (g : Finset α → G) : Prop :=
  ∀ n : ℕ, ∃ B, Acts f n B g

variable {f : Finset ℕ → G} {n m : ℕ} {B : α → Finset ℕ} {g g' : Finset α → G}

lemma Acts.down (hb : Acts f m B g) (hn : n ≤ m) : Acts f n B g :=
  ⟨hb.1, fun i x hx => hn.trans (hb.2.1 i x hx),
    fun s p hp => hb.2.2 s p (hp.trans (range_mono hn))⟩

lemma Acts.table (hb : Acts f n B g) (s : Finset α) :
    f (s.biUnion B) = f ∅ + (g s - g ∅) := by
  simpa using hb.2.2 s ∅ (empty_subset _)

lemma upper [Fintype α] (B : α → Finset ℕ) (n : ℕ) :
    ∃ m ≥ n, ∀ i x, x ∈ B i → x < m := by
  classical
  let w := univ.biUnion B
  refine ⟨max n (w.sup id + 1), le_max_left _ _, ?_⟩
  intro i x hx
  have mx : x ∈ w := mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  have : x ≤ w.sup id := le_sup (f:=id) mx
  omega

lemma disjoint_after {C : β → Finset ℕ} {g' : Finset β → G}
    (hc : Acts f m C g') (hu : ∀ i x, x ∈ B i → x < m) (i : α) (j : β) :
    Disjoint (B i) (C j) :=
  disjoint_left.mpr fun x h k => (hu i x h).not_ge (hc.2.1 j x k)

lemma Acts.append {C : α → Finset ℕ}
    (hb : Acts f n B g) (hc : Acts f m C g') (hn : n ≤ m)
    (hu : ∀ i x, x ∈ B i → x < m) :
    Acts f n (fun i => B i ∪ C i) (g + g') := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hb.1 h, disjoint_after hc hu i j⟩,
       disjoint_union_right.mpr ⟨(disjoint_after hc hu j i).symm, hc.1 h⟩⟩
  · intro i x hx
    rcases mem_union.mp hx with h|h
    · exact hb.2.1 i x h
    · exact hn.trans (hc.2.1 i x h)
  · intro s p hp
    have sub : p ∪ s.biUnion B ⊆ range m := by
      apply union_subset (hp.trans (range_mono hn))
      intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_range.mpr (hu i x hi)
    rw [biUnion_union, ← union_assoc, hc.2.2 s _ sub, hb.2.2 s _ hp, Pi.add_apply, Pi.add_apply]
    abel

lemma replay_const (f : Finset ℕ → G) (a : G) : Replay (α:=α) f (fun _ => a) := by
  intro n
  refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
  · intro i j _; simp
  · simp
  · intro s p _
    have e : s.biUnion (fun _ => (∅ : Finset ℕ)) = ∅ := by ext; simp
    simp [e]

lemma Replay.add [Fintype α] (h : Replay f g) (h' : Replay f g') : Replay f (g + g') := by
  intro n
  obtain ⟨B,hb⟩ := h n
  obtain ⟨m,hm,hu⟩ := upper B n
  obtain ⟨C,hc⟩ := h' m
  exact ⟨_,hb.append hc hm hu⟩

lemma Replay.neg [Fintype α] [Finite G] (h : Replay f g) : Replay f (-g) := by
  classical
  have hn (a : ℕ) : Replay f (a • g) := by
    induction a with
    | zero =>
      rw [zero_smul]
      exact replay_const _ 0
    | succ a ih =>
      rw [succ_nsmul]
      exact ih.add h
  have e : (addOrderOf g - 1) • g = -g := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, Nat.sub_one_add_one (Nat.ne_of_gt (addOrderOf_pos g))]
    exact addOrderOf_nsmul_eq_zero _
  exact e ▸ hn (addOrderOf g - 1)

/-- For fixed arity only finitely many independent tables can disappear. -/
lemma stable [Finite G] (f : Finset ℕ → G) (k : ℕ) :
    ∃ n, ∀ (B : Fin k → Finset ℕ) (g : Finset (Fin k) → G), Acts f n B g → Replay f g := by
  classical
  let bad := {g : Finset (Fin k) → G | ¬ Replay f g}
  have cut (g : ↥bad) : ∃ n, ∀ B, ¬ Acts f n B g.val := by
    have h : ¬ ∀ n, ∃ B, Acts f n B g.val := g.property
    push Not at h
    exact h
  choose l hl using cut
  let _ := Fintype.ofFinite (↥bad)
  refine ⟨univ.sup l, ?_⟩
  intro B g hb
  by_contra hh
  let z : ↥bad := ⟨g, hh⟩
  exact hl z B (hb.down (le_sup (f:=l) (mem_univ z)))

lemma stable_all [Finite G] (f : Finset ℕ → G) (d : ℕ) :
    ∃ n, ∀ k ≤ d, ∀ (B : Fin k → Finset ℕ) (g : Finset (Fin k) → G),
      Acts f n B g → Replay f g := by
  classical
  choose l hl using stable f
  refine ⟨(range (d+1)).sup l, ?_⟩
  intro k hk B g hb
  exact hl k B g (hb.down (le_sup (f:=l) (mem_range.mpr (by omega : k < d+1))))

/-- If a small face survives the appropriate cut, it can be repeated at every cut. -/
lemma face_replay [DecidableEq α] (s : Finset α)
    (stableAt : ∀ (C : Fin s.card → Finset ℕ) (v : Finset (Fin s.card) → G),
      Acts f n C v → Replay f v)
    (hb : Acts f n B g) :
    Replay f (fun t => g (t ∩ s)) := by
  classical
  let e := s.equivFin
  let r : Fin s.card → α := fun i => (e.symm i).val
  have ir : Function.Injective r := fun _ _ h => e.symm.injective (Subtype.ext h)
  let C := B ∘ r
  let v : Finset (Fin s.card) → G := fun t => g (t.image r)
  have hc : Acts f n C v := by
    refine ⟨fun _ _ h => hb.1 (ir.ne h), fun i => hb.2.1 (r i), ?_⟩
    intro t p hp
    have eq : (t.image r).biUnion B = t.biUnion C := by
      ext x
      simp [mem_biUnion, C]
    simpa only [eq, image_empty, v] using hb.2.2 (t.image r) p hp
  intro m
  obtain ⟨D,hd⟩ := stableAt C v hc m
  let E (i : α) := if hi : i ∈ s then D (e ⟨i,hi⟩) else ∅
  refine ⟨E, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp only [E, dif_pos hi, dif_pos hj]
        exact hd.1 (e.injective.ne (fun h => hij (congrArg Subtype.val h)))
      · simp [E,hj]
    · simp [E,hi]
  · intro i x hx
    by_cases hi : i ∈ s
    · exact hd.2.1 (e ⟨i,hi⟩) x (by simpa [E,hi] using hx)
    · simp [E,hi] at hx
  · intro t p hp
    let u := univ.filter (fun j : Fin s.card => r j ∈ t)
    have eq : u.image r = t ∩ s := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact mem_inter.mpr ⟨(mem_filter.mp hj).2, (e.symm j).property⟩
      · intro hi
        obtain ⟨ht,hs⟩ := mem_inter.mp hi
        refine mem_image.mpr ⟨e ⟨i,hs⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa [r] using ht
        · simp [r]
    have eq' : t.biUnion E = u.biUnion D := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
        by_cases hs : i ∈ s
        · refine mem_biUnion.mpr ⟨e ⟨i,hs⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · simpa [r] using hi
          · simpa [E,hs] using hx
        · simp [E,hs] at hx
      · intro hx
        obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
        refine mem_biUnion.mpr ⟨r j,(mem_filter.mp hj).2,?_⟩
        simp only [E, r, dif_pos (e.symm j).property, Subtype.coe_eta, Equiv.apply_symm_apply]
        exact hx
    rw [eq']
    simpa only [v, eq, image_empty, empty_inter] using hd.2.2 u p hp

/-- A single monomial on a Boolean cube, with group-valued coefficient. -/
def pulse [DecidableEq α] (c : G) (s t : Finset α) : G := if s ⊆ t then c else 0

lemma Acts.restrict [DecidableEq α] (h : Acts f n B g) (s : Finset α) :
    ∃ C, Acts f n C (fun t => g (t ∩ s)) := by
  let C (i : α) := if i ∈ s then B i else ∅
  refine ⟨C,?_,?_,?_⟩
  · intro i j hij
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [C,hi,hj,h.1 hij]
  · intro i x hx
    by_cases hi : i ∈ s
    · exact h.2.1 i x (by simpa [C,hi] using hx)
    · simp [C,hi] at hx
  · intro t p hp
    have e : t.biUnion C = (t ∩ s).biUnion B := by
      ext x
      have hx (a : α) : x ∈ C a ↔ a ∈ s ∧ x ∈ B a := by
        by_cases hi : a ∈ s <;> simp [C,hi]
      simp [mem_biUnion,hx,and_assoc]
    simpa only [e,empty_inter] using h.2.2 (t ∩ s) p hp

lemma Acts.merge [Fintype α] [DecidableEq α] [DecidableEq β]
    {c : G} {s : Finset α} (h : Acts f n B (pulse c s)) (r : α → β) :
    ∃ C, Acts f n C (pulse c (s.image r)) := by
  let C (j : β) := (univ.filter (fun i => r i = j)).biUnion B
  refine ⟨C,?_,?_,?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,hy⟩ := mem_biUnion.mp hy
    have ne : a ≠ b := by
      rintro rfl
      exact hij ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    exact disjoint_left.mp (h.1 ne) hx hy
  · intro j x hx
    obtain ⟨a,_,hx⟩ := mem_biUnion.mp hx
    exact h.2.1 a x hx
  · let J (t : Finset β) := univ.filter (fun i => r i ∈ t)
    have he (t : Finset β) : t.biUnion C = (J t).biUnion B := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
        obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.symm ▸ hj⟩,hx⟩
      · intro hx
        obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨r a,(mem_filter.mp ha).2,
          mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩⟩
    have pulse_eq (t : Finset β) : pulse c (s.image r) t = pulse c s (J t) := by
      have e : s.image r ⊆ t ↔ s ⊆ J t := by
        simp [subset_iff,J]
      simp only [pulse,e]
    intro t p hp
    rw [he,h.2.2 _ p hp,pulse_eq,pulse_eq]
    simp [J]

lemma exists_folding [DecidableEq α] [DecidableEq β] {s : Finset α} {t : Finset β}
    (ht : t.Nonempty) (hs : t.card ≤ s.card) :
    ∃ r : α → β, s.image r = t := by
  obtain ⟨b,hb⟩ := ht
  let _ : Nonempty ↥t := ⟨⟨b,hb⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥t ≤ Fintype.card ↥s by simpa using hs)
  let r : α → β := fun i => if hi : i ∈ s then (Function.invFun e ⟨i,hi⟩).val else b
  refine ⟨r,Subset.antisymm (image_subset_iff.mpr ?_) ?_⟩
  · intro i hi
    simp only [r,dif_pos hi]
    exact Subtype.property _
  · intro j hj
    let u : ↥t := ⟨j,hj⟩
    refine mem_image.mpr ⟨(e u).val,(e u).property,?_⟩
    simp only [r,dif_pos (e u).property,Subtype.coe_eta,Function.leftInverse_invFun e.injective u]
    rfl

lemma stable_pulse (f : Finset ℕ → G) [Finite G] (c : G) :
    ∃ n, ∀ (α : Type) [Fintype α] [DecidableEq α] (s : Finset α) (B : α → Finset ℕ),
      Acts f n B (pulse c s) → Replay f (pulse c s) := by
  classical
  by_cases h : ∀ (β : Type) [Fintype β] [DecidableEq β] (t : Finset β),
      Replay f (pulse c t)
  · exact ⟨0,fun α _ _ s _ _ => h α s⟩
  push Not at h
  obtain ⟨β,fb,db,t,ht⟩ := h
  have ht' : t.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at ht
    have eq : pulse c (∅ : Finset β) = fun _ => c := by funext u; simp [pulse]
    rw [eq] at ht
    exact ht (replay_const _ _)
  obtain ⟨n,hs⟩ := stable_all f t.card
  have small (γ : Type) [Fintype γ] [DecidableEq γ] (s : Finset γ) (hh : s.card ≤ t.card)
      (C : γ → Finset ℕ) (hc : Acts f n C (pulse c s)) : Replay f (pulse c s) := by
    have p := face_replay s (hs _ hh) hc
    have e : (fun u => pulse c s (u ∩ s)) = pulse c s := by
      funext u
      simp [pulse,subset_inter_iff]
    rwa [e] at p
  refine ⟨n,?_⟩
  intro α _ _ s B hb
  rcases le_total s.card t.card with h|h
  · exact small _ s h B hb
  obtain ⟨r,hr⟩ := exists_folding ht' h
  obtain ⟨C,hc⟩ := hb.merge r
  rw [hr] at hc
  exact (ht (small _ t le_rfl C hc)).elim

lemma Acts.adjust [Fintype α] [Finite G] (h : Acts f n B g) (hr : Replay f g') :
    ∃ C, Acts f n C (g - g') := by
  obtain ⟨m,hm,hu⟩ := upper B n
  obtain ⟨C,hc⟩ := hr.neg m
  rw [sub_eq_add_neg]
  exact ⟨_,h.append hc hm hu⟩

lemma interpolate [Fintype α] [DecidableEq α] [Finite G]
    (hp : ∀ (c : G) (s : Finset α) (C : α → Finset ℕ),
      Acts f n C (pulse c s) → Replay f (pulse c s)) (hg : Acts f n B g) (d : ℕ) :
    ∃ r, Replay f r ∧ ∀ t : Finset α, t.card < d → r t = g t := by
  induction d with
  | zero => exact ⟨_,replay_const f 0,by simp⟩
  | succ d ih =>
    obtain ⟨r,hr,he⟩ := ih
    have lift (u : Finset (Finset α)) :
        ∃ r, Replay f r ∧ ∀ t : Finset α, t.card < d ∨ (t ∈ u ∧ t.card = d) → r t = g t := by
      induction u using Finset.induction_on with
      | empty =>
        exact ⟨r,hr,by simpa using he⟩
      | @insert s u _ ih =>
        obtain ⟨a,ha,he⟩ := ih
        by_cases h : s.card = d
        · obtain ⟨C,hc⟩ := hg.adjust ha
          obtain ⟨D,hd⟩ := hc.restrict s
          have e : (fun t => (g - a) (t ∩ s)) = pulse (g s - a s) s := by
            funext t
            by_cases hs : s ⊆ t
            · simp [pulse,hs,inter_eq_right.mpr hs]
            · have lt : (t ∩ s).card < d := by
                rw [← h]
                exact card_lt_card ⟨inter_subset_right, fun z => hs (z.trans inter_subset_left)⟩
              simp [pulse,hs,he _ (Or.inl lt)]
          rw [e] at hd
          refine ⟨_,ha.add (hp _ _ D hd),?_⟩
          intro t ht
          by_cases ht' : s ⊆ t
          · have eq := eq_of_subset_of_card_le ht' (by omega)
            subst t
            simp [pulse]
          · have ne : t ≠ s := by rintro rfl; exact ht' Subset.rfl
            have z : t.card < d ∨ (t ∈ u ∧ t.card = d) := by simpa [ne] using ht
            simp [pulse,ht',he _ z]
        · refine ⟨_,ha,?_⟩
          intro t ht
          apply he
          simp only [mem_insert] at ht
          grind
    obtain ⟨b,hb,ht⟩ := lift univ
    exact ⟨_,hb,fun t h => ht t (by simp; omega)⟩

/-- A common stabilization cut works simultaneously in *all* finite arities,
for every function, without a degree hypothesis. -/
theorem uniform_replay [Finite G] (f : Finset ℕ → G) :
    ∃ n, ∀ (α : Type) [Fintype α] (B : α → Finset ℕ) (g : Finset α → G),
      Acts f n B g → Replay f g := by
  classical
  let _ := Fintype.ofFinite G
  choose l hl using stable_pulse f
  refine ⟨univ.sup l,?_⟩
  intro α _ B g hb
  obtain ⟨r,hr,he⟩ := interpolate
    (fun c s C h => hl c α s C (h.down (le_sup (f:=l) (mem_univ c)))) hb
    (Fintype.card α + 1)
  have e : r = g := funext fun t => he t (Nat.lt_succ_of_le (card_le_univ t))
  exact e ▸ hr

/-- Direction i starts at i, and different directions do not meet. -/
def Anchored (a : Finset ℕ) (B : ↥a → Finset ℕ) : Prop :=
  Pairwise (fun i j => Disjoint (B i) (B j)) ∧
  ∀ i, i.val ∈ B i ∧ ∀ x ∈ B i, i.val ≤ x

lemma Anchored.inter {a : Finset ℕ} {B : ↥a → Finset ℕ}
    (h : Anchored a B) (i : ↥a) : B i ∩ a = {i.val} := by
  ext x
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hx,ha⟩
    by_contra ne
    let j : ↥a := ⟨x,ha⟩
    have hij : i ≠ j := fun e => ne (congrArg Subtype.val e.symm)
    exact disjoint_left.mp (h.1 hij) hx (h.2 j).1
  · rintro rfl
    exact ⟨(h.2 i).1,i.property⟩

lemma cancel_table [Finite G] {a : Finset ℕ} {B : ↥a → Finset ℕ}
    (ha : Anchored a B) (h : Replay f (fun t => f (t.biUnion B))) :
    ∃ C : ↥a → Finset ℕ, Anchored a C ∧ ∀ s : Finset ↥a, f (s.biUnion C) = f ∅ := by
  obtain ⟨m,_,hu⟩ := upper B 0
  obtain ⟨D,hd⟩ := h.neg m
  refine ⟨fun i => B i ∪ D i, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨ha.1 hij, disjoint_after hd hu i j⟩,
       disjoint_union_right.mpr ⟨(disjoint_after hd hu j i).symm, hd.1 hij⟩⟩
  · intro i
    refine ⟨mem_union_left _ (ha.2 i).1,?_⟩
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (ha.2 i).2 x h
    · exact (hu i _ (ha.2 i).1).le.trans (hd.2.1 i _ h)
  · intro s
    have hp : s.biUnion B ⊆ range m := by
      intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_range.mpr (hu i _ hi)
    rw [biUnion_union, hd.2.2 s _ hp, Pi.neg_apply, Pi.neg_apply, biUnion_empty]
    abel

lemma independent {a : Finset ℕ} {B : ↥a → Finset ℕ} (hb : Anchored a B)
    (ha : ∀ x ∈ a, n ≤ x)
    (h : ∀ s : Finset ↥a, ∀ p ⊆ range n,
      delta f p (s.biUnion B) = delta f p ∅) :
    Acts f n B (fun t => f (t.biUnion B)) := by
  have hi (i : ↥a) (x : ℕ) (hx : x ∈ B i) : n ≤ x :=
    (ha _ i.property).trans ((hb.2 i).2 x hx)
  refine ⟨hb.1, hi, ?_⟩
  intro s p hp
  have hd : Disjoint (s.biUnion B) p := by
    apply disjoint_left.mpr
    intro x hx hxp
    obtain ⟨i,_,hi'⟩ := mem_biUnion.mp hx
    exact (mem_range.mp (hp hxp)).not_ge (hi i _ hi')
  have z := h s p hp
  simp only [delta, sdiff_eq_self_of_disjoint hd, empty_sdiff, union_empty] at z
  simp only [biUnion_empty]
  rw [sub_eq_iff_eq_add.mp z]
  abel

lemma step_zero [Finite G] (f : Finset ℕ → G) (A : ℕ → Finset ℕ) (cut : ℕ)
    (h : ∀ n, ∃ k, (∀ x ∈ A k, max n cut ≤ x) ∧
      ∃ B : ↥(A k) → Finset ℕ, Anchored (A k) B ∧
        ∀ s : Finset ↥(A k), ∀ p ⊆ range n, delta f p (s.biUnion B) = delta f p ∅) :
    ∃ k, (∀ x ∈ A k, cut ≤ x) ∧ ∃ B : ↥(A k) → Finset ℕ, Anchored (A k) B ∧
      ∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅ := by
  obtain ⟨n,hr⟩ := uniform_replay f
  obtain ⟨k,hk,B,hb,he⟩ := h n
  refine ⟨k, fun x hx => (le_max_right _ _).trans (hk x hx), ?_⟩
  have hz := independent hb (fun x hx => (le_max_left _ _).trans (hk x hx)) he
  exact cancel_table hb (hr _ B _ hz)

/-- One well-founded scale of differences can control any finite family
simultaneously. The ranks of different first differences need not admit
a common finite bound. -/
theorem ranked_zero [Finite G] {ρ : Type*} [LinearOrder ρ] [WellFoundedLT ρ]
    (A : ℕ → Finset ℕ) (far : ∀ n : ℕ, ∃ k, ∀ x ∈ A k, n ≤ x)
    (R : ρ → (Finset ℕ → G) → Prop)
    (lower : ∀ r g, R r g → (∀ x, g x = g ∅) ∨ ∀ p, ∃ s < r, R s (delta g p))
    (r : ρ) {ι : Type} [Fintype ι] (f : Finset ℕ → ι → G)
    (h : ∀ i, (∀ x, f x i = f ∅ i) ∨ ∃ s ≤ r, R s (fun x => f x i))
    (cut : ℕ) :
    ∃ k, (∀ x ∈ A k, cut ≤ x) ∧ ∃ B : ↥(A k) → Finset ℕ, Anchored (A k) B ∧
      ∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅ := by
  classical
  induction r using WellFoundedLT.induction generalizing ι cut with
  | ind r ih =>
    by_cases hc : ∀ i x, f x i = f ∅ i
    · obtain ⟨k,hk⟩ := far cut
      exact ⟨k,hk,fun i => {i.val},⟨fun i j hij =>
        by simpa using (show i.val ≠ j.val from fun e => hij (Subtype.ext e)),
        by simp⟩,fun s => funext fun i => hc i _⟩
    have low (i : ι) (ne : ¬∀ x, f x i = f ∅ i) (p : Finset ℕ) :
        ∃ s < r, R s (delta (fun x => f x i) p) := by
      obtain ⟨e,he,hr⟩ := (h i).resolve_left ne
      obtain ⟨s,hs,hh⟩ := (lower e _ hr).resolve_left ne p
      exact ⟨s,hs.trans_le he,hh⟩
    obtain ⟨j,hj⟩ := not_forall.mp hc
    obtain ⟨r₀,hr₀,_⟩ := low j hj ∅
    apply step_zero
    intro n
    let V := ↥((range n).powerset) × ι
    let F : Finset ℕ → V → G := fun x i => delta f i.1.val x i.2
    have small (i : V) : ∃ s < r, (∀ x, F x i = F ∅ i) ∨ R s (fun x => F x i) := by
      by_cases hb : ∀ x, f x i.2 = f ∅ i.2
      · refine ⟨r₀,hr₀,Or.inl fun x => ?_⟩
        simp only [F,delta,Pi.sub_apply,hb]
      obtain ⟨s,hs,ht⟩ := low i.2 hb i.1.val
      exact ⟨s,hs,Or.inr ht⟩
    choose l hl hh using small
    have hv : V := (⟨∅,mem_powerset.mpr (empty_subset _)⟩,j)
    obtain ⟨v,_,hm⟩ := univ.exists_max_image l ⟨hv,mem_univ _⟩
    obtain ⟨k,hk,B,hb,mono⟩ := ih (l v) (hl v) F
      (fun i => (hh i).imp_right fun hi => ⟨_,hm i (mem_univ _),hi⟩) (max n cut)
    refine ⟨k,hk,B,hb,fun s p hp => ?_⟩
    exact funext fun i => congrFun (mono s) (⟨p,mem_powerset.mpr hp⟩,i)

theorem single_zero [Finite G] {ρ : Type*} [LinearOrder ρ] [WellFoundedLT ρ]
    (A : ℕ → Finset ℕ) (far : ∀ n : ℕ, ∃ k, ∀ x ∈ A k, n ≤ x)
    (R : ρ → (Finset ℕ → G) → Prop)
    (lower : ∀ r g, R r g → (∀ x, g x = g ∅) ∨ ∀ p, ∃ s < r, R s (delta g p))
    {r : ρ} (h : R r f) (cut : ℕ) :
    ∃ k, (∀ x ∈ A k, cut ≤ x) ∧ ∃ B : ↥(A k) → Finset ℕ, Anchored (A k) B ∧
      ∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅ := by
  obtain ⟨k,hk,B,hb,mono⟩ := ranked_zero A far R lower r (fun x (_ : Unit) => f x)
    (fun _ => Or.inr ⟨_,le_rfl,h⟩) cut
  exact ⟨k,hk,B,hb,fun s => congrFun (mono s) ()⟩

def Down (g f : Finset ℕ → G) : Prop :=
  (¬∀ x, f x = f ∅) ∧ ∃ p, g = delta f p

/-- Any obstruction, even at just the empty base, has an infinite branch
of nonconstant mixed differences. -/
theorem branch [Finite G] (A : ℕ → Finset ℕ)
    (far : ∀ n : ℕ, ∃ k, ∀ x ∈ A k, n ≤ x) (cut : ℕ)
    (bad : ∀ k, (∀ x ∈ A k, cut ≤ x) → ∀ B : ↥(A k) → Finset ℕ,
      Anchored (A k) B → ¬∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅) :
    ∃ F : ℕ → Finset ℕ → G, F 0 = f ∧ ∀ i, Down (F (i+1)) (F i) := by
  apply not_acc_iff_exists_descending_chain.mp
  intro ha
  let R (r : Ordinal) (g : Finset ℕ → G) := ∃ h : Acc Down g, h.rank = r
  have lower (r : Ordinal) (g : Finset ℕ → G) (h : R r g) :
      (∀ x, g x = g ∅) ∨ ∀ p, ∃ s < r, R s (delta g p) := by
    obtain ⟨a,rfl⟩ := h
    by_cases hc : ∀ x, g x = g ∅
    · exact Or.inl hc
    right
    intro p
    have hd : Down (delta g p) g := ⟨hc,p,rfl⟩
    exact ⟨_,a.rank_lt_of_rel hd,a.inv hd,rfl⟩
  obtain ⟨k,hk,B,hb,h⟩ := single_zero A far R lower (f:=f) (r:=ha.rank) ⟨ha,rfl⟩ cut
  exact bad k hk B hb h

/-- The special case of finite degree. -/
theorem anchored_zero (A : ℕ → Finset ℕ)
    (far : ∀ n : ℕ, ∃ k, ∀ x ∈ A k, n ≤ x) {d : ℕ} [Finite G] (hf : Degree d f)
    (cut : ℕ) :
    ∃ k, (∀ x ∈ A k, cut ≤ x) ∧ ∃ B : ↥(A k) → Finset ℕ, Anchored (A k) B ∧
      ∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅ := by
  apply single_zero A far Degree _ hf cut
  rintro (_|e) g h
  · exact Or.inl h
  exact Or.inr fun p => ⟨e,Nat.lt_succ_self _, h p⟩

open Filter

/-- Taking one Boolean partial difference. -/
def Point (g f : Finset ℕ → G) : Prop :=
  (¬∀ x, f x = f ∅) ∧ ∃ i : ℕ, g = delta f {i}

lemma down_const (hc : ∀ x, f x = f ∅) : Acc Down f :=
  Acc.intro f fun _ h => (h.1 hc).elim

lemma down_delta (h : Acc Down f) (p : Finset ℕ) : Acc Down (delta f p) := by
  by_cases hc : ∀ x, f x = f ∅
  · apply down_const
    intro x
    simp only [delta,hc]
  exact h.inv ⟨hc,p,rfl⟩

lemma down_add {g : Finset ℕ → G} (h : Acc Down f) (k : Acc Down g) :
    Acc Down (f + g) := by
  induction h generalizing g with
  | intro f _ ih =>
    constructor
    rintro _ ⟨_,p,rfl⟩
    have e : delta (f + g) p = delta f p + delta g p := by
      funext x
      simp only [delta,Pi.add_apply]
      abel
    rw [e]
    by_cases hc : ∀ x, f x = f ∅
    · have z : delta f p = 0 := by
        funext x
        simp only [Pi.zero_apply,delta,hc,sub_self]
      rw [z,zero_add]
      exact down_delta k p
    exact ih _ ⟨hc,p,rfl⟩ (down_delta k p)

lemma down_freeze (h : Acc Down f) (a b : Finset ℕ) :
    Acc Down (fun x => f (a ∪ (x \ b))) := by
  induction h with
  | intro f _ ih =>
    constructor
    rintro _ ⟨hn,p,rfl⟩
    have ne : ¬∀ x, f x = f ∅ := fun hc => hn fun x => (hc _).trans (hc _).symm
    have e : delta (fun x => f (a ∪ (x \ b))) p =
        (fun x => delta f (p \ (a ∪ b)) (a ∪ (x \ b))) := by
      funext x
      simp only [delta]
      congr 2 <;> ext <;> simp <;> grind
    rw [e]
    exact ih _ ⟨ne,_,rfl⟩

lemma point_down (h : Acc Point f) : Acc Down f := by
  induction h with
  | intro f _ ih =>
    constructor
    rintro _ ⟨hn,p,rfl⟩
    induction p using Finset.induction_on with
    | empty =>
      apply down_const
      intro x
      simp [delta]
    | @insert i s hi hs =>
      have h1 := down_freeze (ih (delta f {i}) ⟨hn,i,rfl⟩) s ∅
      have h2 := down_freeze hs ∅ {i}
      have e : delta f (insert i s) =
          (fun x => delta f {i} (s ∪ (x \ ∅))) + (fun x => delta f s (∅ ∪ (x \ {i}))) := by
        funext x
        have e1 : {i} ∪ (s ∪ x) = insert i s ∪ x := by ext; simp
        have e2 : (s ∪ x) \ {i} = s ∪ (x \ {i}) := by ext; simp; grind
        have e3 : (x \ {i}) \ s = x \ insert i s := by ext; simp; grind
        simp only [delta,Pi.add_apply,sdiff_empty,empty_union,e1,e2,e3,sub_add_sub_cancel]
      rw [e]
      exact down_add h1 h2

/-- A necessary condition stated with ordinary one-coordinate differences.
In particular this excludes all locally finite-degree polynomial systems. -/
theorem point_branch [Finite G] (A : ℕ → Finset ℕ)
    (far : ∀ n : ℕ, ∃ k, ∀ x ∈ A k, n ≤ x) (cut : ℕ)
    (bad : ∀ k, (∀ x ∈ A k, cut ≤ x) → ∀ B : ↥(A k) → Finset ℕ,
      Anchored (A k) B → ¬∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅) :
    ∃ F : ℕ → Finset ℕ → G, F 0 = f ∧ ∀ i, Point (F (i+1)) (F i) := by
  apply not_acc_iff_exists_descending_chain.mp
  intro h
  exact not_acc_iff_exists_descending_chain.mpr (branch A far cut bad) (point_down h)

lemma degree_down {d : ℕ} (h : Degree d f) : Acc Down f := by
  induction d generalizing f with
  | zero => exact down_const h
  | succ d ih =>
    constructor
    rintro _ ⟨_,p,rfl⟩
    exact ih (h p)

lemma down_point (h : Acc Down f) : Acc Point f := by
  induction h with
  | intro f _ ih =>
    constructor
    rintro _ ⟨ne,i,rfl⟩
    exact ih _ ⟨ne,_,rfl⟩

/-- Here the separate finite bounds on the partial derivatives may
tend to infinity with the coordinate. -/
theorem local_zero [Finite G] (A : ℕ → Finset ℕ)
    (far : ∀ n : ℕ, ∃ k, ∀ x ∈ A k, n ≤ x)
    (hf : ∀ i : ℕ, ∃ d : ℕ, Degree d (delta f {i})) (cut : ℕ) :
    ∃ k, (∀ x ∈ A k, cut ≤ x) ∧ ∃ B : ↥(A k) → Finset ℕ, Anchored (A k) B ∧
      ∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅ := by
  by_contra hn
  have h : Acc Point f := by
    constructor
    rintro _ ⟨_,i,rfl⟩
    obtain ⟨d,hd⟩ := hf i
    exact down_point (degree_down hd)
  apply not_acc_iff_exists_descending_chain.mpr _ h
  exact point_branch A far cut (fun k hk B hb H => hn ⟨k,hk,B,hb,H⟩)

def Free (f : Finset ℕ → G) (i : ℕ) : Prop := ∀ x, f (insert i x) = f x

lemma free_self (f : Finset ℕ → G) (i : ℕ) : Free (delta f {i}) i := by
  intro x
  simp only [delta]
  congr 2 <;> ext <;> simp
  grind

lemma Free.keep {i : ℕ} (h : Free f i) (j : ℕ) : Free (delta f {j}) i := by
  by_cases e : i = j
  · subst j
    exact free_self f i
  intro x
  have e1 : {j} ∪ insert i x = insert i ({j} ∪ x) := by ext; simp
  have e2 : (insert i x) \ {j} = insert i (x \ {j}) := by ext; simp; grind
  rw [delta,delta,e1,e2,h _,h _]

lemma Free.zero {i : ℕ} (h : Free f i) : delta f {i} = 0 := by
  funext x
  have e : {i} ∪ x = insert i (x \ {i}) := by ext; simp; grind
  simp only [delta,e,h _,sub_self,Pi.zero_apply]

theorem distinct_branch [Finite G] (A : ℕ → Finset ℕ)
    (far : ∀ n : ℕ, ∃ k, ∀ x ∈ A k, n ≤ x) (cut : ℕ)
    (bad : ∀ k, (∀ x ∈ A k, cut ≤ x) → ∀ B : ↥(A k) → Finset ℕ,
      Anchored (A k) B → ¬∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅) :
    ∃ (d : ℕ → ℕ) (F : ℕ → Finset ℕ → G), Function.Injective d ∧ F 0 = f ∧
      ∀ i, (¬∀ x, F i x = F i ∅) ∧ F (i+1) = delta (F i) {d i} := by
  obtain ⟨F,h0,hF⟩ := point_branch A far cut bad
  choose d hd using fun i => (hF i).2
  have split (i j : ℕ) (h : i < j) : d i ≠ d j := by
    have free : Free (F j) (d i) := by
      induction j, h using Nat.le_induction with
      | base => rw [hd]; exact free_self _ _
      | succ j _ ih => rw [hd]; exact ih.keep _
    intro e
    have z : F (j+1) = 0 := by rw [hd,← e,free.zero]
    exact (hF (j+1)).1 fun x => by rw [z]; rfl
  refine ⟨d,F,?_,h0,fun i => ⟨(hF i).1,hd i⟩⟩
  intro i j h
  exact le_antisymm (not_lt.mp fun e => split j i e h.symm) (not_lt.mp fun e => split i j e h)

lemma degree_eventual {d : ℕ} (u : Ultrafilter ℕ) (F : ℕ → Finset ℕ → G)
    (h : ∀ᶠ m in u, Degree d (F m)) (agree : ∀ x, ∀ᶠ m in u, F m x = f x) :
    Degree d f := by
  induction d generalizing f F with
  | zero =>
    intro x
    obtain ⟨m,hh,hx,he⟩ := (h.and ((agree x).and (agree ∅))).exists
    exact hx.symm.trans ((hh x).trans he)
  | succ d ih =>
    intro p
    apply ih (fun m => delta (F m) p) (h.mono fun _ hm => hm p)
    intro x
    filter_upwards [agree (p ∪ x), agree (x \ p)] with m h1 h2
    exact congrArg₂ (· - ·) h1 h2

/-- Any prescribed sequence of coordinatewise degree bounds admits a
uniform finite obstruction. Only the first M bounds are imposed at M. -/
theorem finite_local_bound (G : Type) [AddCommGroup G] [Finite G]
    (A : ℕ → Finset ℕ) (far : ∀ n : ℕ, ∃ k, ∀ x ∈ A k, n ≤ x)
    (d : ℕ → ℕ) (cut : ℕ) :
    ∃ M : ℕ, ∀ f : Finset ℕ → G, (∀ i < M, Degree (d i) (delta f {i})) →
      ∃ k < M, (∀ x ∈ A k, cut ≤ x) ∧
        ∃ B : ↥(A k) → Finset ℕ, Anchored (A k) B ∧
          (∀ i, B i ⊆ range M) ∧
          ∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅ := by
  classical
  by_contra! no
  choose F hf hbad using no
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have point (x : Finset ℕ) : ∃ v : G, ∀ᶠ m in u, F m x = v :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun m => ⟨F m x,rfl⟩)
  choose f agree using point
  have hd (i : ℕ) : ∃ e, Degree e (delta f {i}) := by
    refine ⟨d i,degree_eventual u (fun m => delta (F m) {i}) ?_ ?_⟩
    · exact ((eventually_gt_atTop i).filter_mono hu).mono fun m hm => hf m i hm
    · intro x
      filter_upwards [agree ({i} ∪ x), agree (x \ {i})] with m h1 h2
      exact congrArg₂ (· - ·) h1 h2
  obtain ⟨k,hk,B,hb,hc⟩ := local_zero A far hd cut
  obtain ⟨l,_,hl⟩ := upper B 0
  have all : ∀ᶠ m in u, ∀ s : Finset ↥(A k), F m (s.biUnion B) = f (s.biUnion B) :=
    eventually_all.mpr fun s => agree _
  have ok : ∀ᶠ m : ℕ in u, l ≤ m ∧ k < m :=
    ((eventually_ge_atTop l).and (eventually_gt_atTop k)).filter_mono hu
  obtain ⟨m,⟨hlm,hkm⟩,h1,h2⟩ := (ok.and (all.and (agree ∅))).exists
  obtain ⟨s,hs⟩ := hbad m k hkm hk B hb
    (fun i x hx => mem_range.mpr ((hl i x hx).trans_le hlm))
  exact hs ((h1 s).trans ((hc s).trans h2.symm))

/-! From the finite integer formulation to an infinite binary coloring. -/

def start (a : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, a j

def block (a : ℕ → ℕ) (i : ℕ) : Finset ℕ := Ico (start a i) (start a (i+1))

lemma start_strict {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) : StrictMono (start a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold start
  rw [sum_range_succ]
  exact Nat.lt_add_of_pos_right (ha i)

lemma block_card (a : ℕ → ℕ) (i : ℕ) : (block a i).card = a i := by
  simp [block,start,sum_range_succ]

lemma block_far {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) :
    ∀ n, ∃ k, ∀ x ∈ block a k, n ≤ x :=
  fun n => ⟨n,fun _ h => ((start_strict ha).id_le n).trans (mem_Ico.mp h).1⟩

lemma block_cover {a : ℕ → ℕ} (m : ℕ) {x : ℕ} (hx : x < start a m) :
    ∃ i < m, x ∈ block a i := by
  have main (k : ℕ) (h : x < start a k) : ∃ i < k, x ∈ block a i := by
    induction k with
    | zero => simp [start] at h
    | succ k ih =>
      rcases lt_or_ge x (start a k) with ht|ht
      · obtain ⟨i,hi,hm⟩ := ih ht
        exact ⟨_,hi.trans (Nat.lt_succ_self _),hm⟩
      · exact ⟨k,Nat.lt_succ_self _,mem_Ico.mpr ⟨ht,h⟩⟩
  exact main m hx

def toInt (x : ℕ) : ℤ := x
lemma toInt_inj : Function.Injective toInt := by
  intro i j h
  exact Int.ofNat_inj.mp h

def back (a : Finset ℕ) (x : ↥(a.image toInt)) : ↥a :=
  ⟨x.val.toNat, by
    obtain ⟨n,hn,he⟩ := mem_image.mp x.property
    rw [← he]
    simpa [toInt] using hn⟩

lemma back_val {a : Finset ℕ} (x : ↥(a.image toInt)) : toInt (back a x).val = x.val := by
  obtain ⟨n,_,he⟩ := mem_image.mp x.property
  change toInt x.val.toNat = _
  rw [← he]
  simp [toInt]

lemma back_inj (a : Finset ℕ) : Function.Injective (back a) :=
  fun x y h => Subtype.ext (by rw [← back_val x, ← back_val y, h])

lemma cast_anchor {a : Finset ℕ} {B : ↥a → Finset ℕ} (hb : Anchored a B)
    (x : ↥(a.image toInt)) :
    (B (back a x)).image toInt ∩ a.image toInt = {x.val} ∧
    IsLeast (↑((B (back a x)).image toInt) : Set ℤ) x.val := by
  constructor
  · rw [← image_inter _ _ toInt_inj, hb.inter _,image_singleton,back_val x]
  · refine ⟨mem_image.mpr ⟨_,(hb.2 (back a x)).1,back_val x⟩,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have e := (hb.2 (back a x)).2 z hz
    rw [← back_val x]
    exact Int.ofNat_le.mpr e

def encode (b : Bool) : ZMod 2 := if b then 1 else 0

lemma encode_inj : Function.Injective encode := by
  intro a b
  cases a <;> cases b <;> simp [encode]

/-- The finite predicate, with the quantifiers and the private definition
from the registered statement reproduced here for standalone use. -/
def hasColoring {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∀ A : Fin n → Finset ℤ,
    (∀ i, (A i).card = a i) →
    (∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) →
    let U := Finset.univ.biUnion A
    ∃ color : Finset ℤ → Bool,
      ∀ (k : Fin n) (base : Finset ℤ) (B : {x : ℤ // x ∈ A k} → Finset ℤ),
        base ⊆ U → (∀ x, B x ⊆ U) →
        (∀ x, Disjoint base (B x)) → Pairwise (fun x y => Disjoint (B x) (B y)) →
        (∀ x, B x ∩ A k = {x.val} ∧ IsLeast (↑(B x) : Set ℤ) x.val) →
        ∃ I J : Finset {x : ℤ // x ∈ A k},
          color (base ∪ I.biUnion B) ≠ color (base ∪ J.biUnion B)

def positive : Prop :=
  ∃ a : ℕ → ℕ, (∀ i, 0 < a i) ∧ ∀ m : ℕ, hasColoring (fun i : Fin (m+1) => a i.val)

def Avoids (A : ℕ → Finset ℕ) (m : ℕ) (f : Finset ℕ → G) : Prop :=
  ∀ k < m, ∀ (b : Finset ℕ) (B : ↥(A k) → Finset ℕ), b ⊆ range m →
    (∀ i, B i ⊆ range m) → (∀ i, Disjoint b (B i)) → Anchored (A k) B →
    ¬∀ s : Finset ↥(A k), f (b ∪ s.biUnion B) = f b

def OnPrefix (a : ℕ → ℕ) (m : ℕ) (f : Finset ℕ → Bool) : Prop :=
  ∀ k < m, ∀ (b : Finset ℕ) (B : ↥(block a k) → Finset ℕ), b ⊆ range (start a m) →
    (∀ i, B i ⊆ range (start a m)) → (∀ i, Disjoint b (B i)) → Anchored (block a k) B →
    ¬∀ s : Finset ↥(block a k), f (b ∪ s.biUnion B) = f b

lemma prefix_witness {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (m : ℕ)
    (h : hasColoring (fun i : Fin (m+1) => a i.val)) :
    ∃ f : Finset ℕ → Bool, OnPrefix a (m+1) f := by
  let A (i : Fin (m+1)) := (block a i.val).image toInt
  have hc (i : Fin (m+1)) : (A i).card = a i.val := by
    unfold A
    rw [card_image_of_injective _ toInt_inj,block_card]
  have ho (i j : Fin (m+1)) (hij : i < j) (x : ℤ) (hx : x ∈ A i) (y : ℤ) (hy : y ∈ A j) :
      x < y := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact Int.ofNat_lt.mpr ((mem_Ico.mp hp).2.trans_le
      (((start_strict ha).monotone (show i.val+1 ≤ j.val from hij)).trans (mem_Ico.mp hq).1))
  obtain ⟨c,ht⟩ := h A hc ho
  have supp (t : Finset ℕ) (hs : t ⊆ range (start a (m+1))) :
      t.image toInt ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,h⟩ := block_cover _ (mem_range.mp (hs hp))
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,mem_image_of_mem _ h⟩
  refine ⟨fun t => c (t.image toInt),?_⟩
  intro k hk b B h1 h2 h3 hb hall
  let e := back (block a k)
  let C (x : ↥(A ⟨k,hk⟩)) := (B (e x)).image toInt
  obtain ⟨I,J,hne⟩ := ht ⟨k,hk⟩ _ C (supp b h1) (fun x => supp _ (h2 (e x)))
    (fun x => (disjoint_image toInt_inj).mpr (h3 _))
    (fun _ _ h => (disjoint_image toInt_inj).mpr (hb.1 ((back_inj _).ne h)))
    (cast_anchor hb)
  have eq (s : Finset ↥(A ⟨k,hk⟩)) : c (b.image toInt ∪ s.biUnion C) = c (b.image toInt) := by
    have h' := hall (s.image e)
    simp only [image_union,image_biUnion,biUnion_image] at h'
    exact h'
  exact hne ((eq I).trans (eq J).symm)

lemma cast_witness {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (m : ℕ)
    (h : hasColoring (fun i : Fin (m+1) => a i.val)) :
    ∃ f : Finset ℕ → ZMod 2, Avoids (block a) (m+1) f := by
  obtain ⟨f,hf⟩ := prefix_witness ha m h
  refine ⟨fun t => encode (f t),?_⟩
  intro k hk b B h1 h2 h3 hb hall
  have sub := range_mono ((start_strict ha).id_le (m+1))
  exact hf k hk b B (h1.trans sub) (fun i => (h2 i).trans sub) h3 hb
    (fun s => encode_inj (hall s))

/-- One infinite binary coloring whose restrictions avoid every anchored
cube if all prefixes admit finite witnesses. -/
theorem compact_witness {a : ℕ → ℕ} (ha : ∀ i, 0 < a i)
    (hh : ∀ m : ℕ, hasColoring (fun i : Fin (m+1) => a i.val)) :
    ∃ f : Finset ℕ → ZMod 2, ∀ m, Avoids (block a) m f := by
  classical
  choose F H using fun m => cast_witness ha m (hh m)
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have point (x : Finset ℕ) : ∃ v : ZMod 2, ∀ᶠ m in u, F m x = v :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun m => ⟨F m x,rfl⟩)
  choose f agree using point
  refine ⟨f,?_⟩
  intro m k hk b B h1 h2 h3 hb hall
  have all : ∀ᶠ t in u, ∀ s : Finset ↥(block a k), F t (b ∪ s.biUnion B) = f (b ∪ s.biUnion B) :=
    eventually_all.mpr fun s => agree _
  have ok : ∀ᶠ t : ℕ in u, m ≤ t := (eventually_ge_atTop m).filter_mono hu
  obtain ⟨t,hmt,ht,he⟩ := (ok.and (all.and (agree b))).exists
  have hs := range_mono (show m ≤ t+1 by omega)
  exact H t k (by omega) b B (h1.trans hs) (fun i => (h2 i).trans hs) h3 hb
    (fun s => (ht s).trans ((hall s).trans he.symm))

omit [AddCommGroup G] in
lemma no_zero {A : ℕ → Finset ℕ} (hh : ∀ m, Avoids A m f) (k : ℕ)
    (B : ↥(A k) → Finset ℕ) (hb : Anchored (A k) B) :
    ¬∀ s : Finset ↥(A k), f (s.biUnion B) = f ∅ := by
  obtain ⟨m,hm,hb'⟩ := upper B (k+1)
  intro H
  exact hh m k hm ∅ B (empty_subset _) (fun i _ h => mem_range.mpr (hb' i _ h))
    (by simp) hb (by simpa using H)

/-- Consequence of the exact finite-prefix existence statement. The same
coloring both avoids all cubes and supports one infinite derivative branch. -/
theorem positive_requires_branch (h : positive) :
    ∃ (a : ℕ → ℕ) (f : Finset ℕ → ZMod 2), (∀ i, 0 < a i) ∧
      (∀ m, Avoids (block a) m f) ∧
      ∃ (d : ℕ → ℕ) (F : ℕ → Finset ℕ → ZMod 2), Function.Injective d ∧ F 0 = f ∧
        ∀ i, (¬∀ x, F i x = F i ∅) ∧ F (i+1) = delta (F i) {d i} := by
  obtain ⟨a,ha,hh⟩ := h
  obtain ⟨f,hf⟩ := compact_witness ha hh
  exact ⟨a,f,ha,hf,distinct_branch _ (block_far ha) 0 (fun k _ => no_zero hf k)⟩

/-- A finite obstruction to an arbitrary budget for the partial derivatives.
No compatibility across lengths is needed. -/
theorem no_budgets {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (d : ℕ → ℕ) :
    ∃ M, ∀ m ≥ M, ∀ f : Finset ℕ → ZMod 2, Avoids (block a) m f →
      ∃ i < M, ¬Degree (d i) (delta f {i}) := by
  obtain ⟨M,H⟩ := finite_local_bound (ZMod 2) (block a) (block_far ha) d 0
  refine ⟨M,?_⟩
  intro m hm f hf
  by_contra! h
  obtain ⟨k,hk,_,B,hb,hs,he⟩ := H f h
  exact hf k (hk.trans_le hm) ∅ B (empty_subset _) (fun i => (hs i).trans (range_mono hm))
    (by simp) hb (by simpa using he)

/-! Polynomial interpretation. A pulse is the monomial indexed by its support. -/

lemma degree_const (d : ℕ) (a : G) : Degree d (fun _ => a) := by
  induction d generalizing a with
  | zero => exact fun _ => rfl
  | succ d ih => exact fun _ => ih (a - a)

lemma degree_add {d : ℕ} {g : Finset ℕ → G} (hf : Degree d f) (hg : Degree d g) :
    Degree d (f + g) := by
  induction d generalizing f g with
  | zero =>
    intro x
    exact congrArg₂ (· + ·) (hf x) (hg x)
  | succ d ih =>
    intro p
    have e : delta (f + g) p = delta f p + delta g p := by
      funext x
      simp only [delta,Pi.add_apply]
      abel
    rw [e]
    exact ih (hf p) (hg p)

lemma delta_pulse (c : G) (s p : Finset ℕ) :
    delta (pulse c s) p = if Disjoint s p then 0 else pulse c (s \ p) := by
  funext x
  by_cases h : Disjoint s p
  · have ha : s ⊆ p ∪ x ↔ s ⊆ x := by
      constructor
      · intro e i hi
        exact (mem_union.mp (e hi)).resolve_left (disjoint_left.mp h hi)
      exact fun e => e.trans subset_union_right
    have hb : s ⊆ x \ p ↔ s ⊆ x := by
      constructor
      · exact fun e => e.trans sdiff_subset
      · exact fun e _ hi => mem_sdiff.mpr ⟨e hi,disjoint_left.mp h hi⟩
    simp [delta,pulse,h,ha,hb]
  · have ha : s ⊆ p ∪ x ↔ s \ p ⊆ x := by
      constructor
      · intro e i hi
        exact (mem_union.mp (e (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
      · intro e i hi
        by_cases hi' : i ∈ p
        · exact mem_union_left _ hi'
        exact mem_union_right _ (e (mem_sdiff.mpr ⟨hi,hi'⟩))
    have hb : ¬ s ⊆ x \ p := fun e =>
      h (disjoint_left.mpr fun _ hi => (mem_sdiff.mp (e hi)).2)
    rw [if_neg h,delta,pulse,pulse,pulse,if_neg hb,sub_zero]
    simp only [ha]

lemma pulse_degree (c : G) {s : Finset ℕ} {d : ℕ} (hs : s.card ≤ d) :
    Degree d (pulse c s) := by
  induction d generalizing s with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    intro x
    simp [pulse,e]
  | succ d ih =>
    intro p
    rw [delta_pulse]
    split
    · exact degree_const _ 0
    next h =>
      have lt : (s \ p).card < s.card :=
        card_lt_card ⟨sdiff_subset,fun e =>
          h (disjoint_left.mpr fun _ hi => (mem_sdiff.mp (e hi)).2)⟩
      exact ih (by omega)

lemma partial_expansion (c : Finset ℕ → G) (U : Finset (Finset ℕ)) (i d : ℕ)
    (h : ∀ s ∈ U, i ∈ s → s.card ≤ d + 1) :
    Degree d (delta (∑ s ∈ U, pulse (c s) s) {i}) := by
  induction U using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact degree_const d (0 - 0)
  | @insert s u hs ih =>
    rw [sum_insert hs]
    have e (v w : Finset ℕ → G) : delta (v + w) {i} = delta v {i} + delta w {i} := by
      funext x
      simp only [delta,Pi.add_apply]
      abel
    rw [e]
    refine degree_add ?_ (ih fun t ht => h t (mem_insert_of_mem ht))
    rw [delta_pulse]
    split
    · exact degree_const _ 0
    next hh =>
      have hi : i ∈ s := by simpa using hh
      have hl := h s (mem_insert_self _ _) hi
      apply pulse_degree
      rw [sdiff_singleton_eq_erase,card_erase_of_mem hi]
      omega

/-- Mixed terms may involve arbitrarily many different blocks. Under
a separate cap at each coordinate there are no witnesses past M. -/
theorem polynomial_obstruction {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (d : ℕ → ℕ) :
    ∃ M, ∀ m ≥ M, ∀ (U : Finset (Finset ℕ)) (c : Finset ℕ → ZMod 2),
      (∀ s ∈ U, ∀ i ∈ s, s.card ≤ d i + 1) →
      ¬Avoids (block a) m (∑ s ∈ U, pulse (c s) s) := by
  obtain ⟨M,hM⟩ := no_budgets ha d
  refine ⟨M,?_⟩
  intro m hm U c h ha'
  obtain ⟨i,_,bad⟩ := hM m hm _ ha'
  exact bad (partial_expansion c U i _ fun s hs => h s hs i)

namespace Incidence

open Finset Filter

/-- Finite face selection on the canonical labelled blocks. The caps,
not the finite shapes, have to work at every length. -/
def H1 : Prop :=
  ∃ cap : ℕ → ℕ, ∀ n : ℕ, ∃ a : Fin (n+1) → ℕ,
    (∀ k, 0 < a k ∧ a k ≤ cap k.val) ∧
    let V := Σ k : Fin (n+1), Fin (a k)
    ∃ R : Finset (Finset V → ZMod 2),
      (∀ L ⊆ R, (∑ v ∈ L, v) = 0 → (L.card : ZMod 2) = 0) ∧
      ∀ (k : Fin (n+1)) (b : Finset V) (B : Fin (a k) → Finset V),
        (∀ i, Disjoint b (B i)) →
        Pairwise (fun i j => Disjoint (B i) (B j)) →
        (∀ i, (⟨k,i⟩ : V) ∈ B i) → (∀ i, ∀ z ∈ B i, k ≤ z.1) →
        ∃ S : Finset (Fin (a k)), S.Nonempty ∧
          (fun E : Finset V =>
            if E ⊆ b ∪ S.biUnion B ∧ ∀ i ∈ S, ¬Disjoint E (B i)
            then (1 : ZMod 2) else 0) ∈ R

/-- The finite row-consistency lemma over the binary field. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X] (R : Finset (X → ZMod 2)),
    (∀ L ⊆ R, (∑ v ∈ L, v) = 0 → (L.card : ZMod 2) = 0) →
    ∃ c : X → ZMod 2, ∀ v ∈ R, ∑ E, v E * c E = 1

variable {V I : Type} [DecidableEq V] [DecidableEq I]

lemma cancel (z : ZMod 2) : z + z = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

lemma sum_off (S : Finset I) (i : I) (hi : i ∈ S)
    (g : Finset I → ZMod 2) (invariant : ∀ t, g (insert i t) = g t) :
    ∑ t ∈ S.powerset, g t = 0 := by
  conv_lhs => rw [← insert_erase hi,sum_powerset_insert (notMem_erase i S)]
  simp only [invariant,cancel]

lemma face_sum (b E : Finset V) (B : I → Finset V)
    (base : ∀ i, Disjoint b (B i)) (pairs : Pairwise (fun i j => Disjoint (B i) (B j)))
    (S : Finset I) :
    (∑ t ∈ S.powerset, if E ⊆ b ∪ t.biUnion B then (1 : ZMod 2) else 0) =
      if E ⊆ b ∪ S.biUnion B ∧ ∀ i ∈ S, ¬Disjoint E (B i) then 1 else 0 := by
  classical
  by_cases hit : ∀ i ∈ S, ¬Disjoint E (B i)
  · rw [if_congr (and_iff_left hit) rfl rfl]
    apply sum_eq_single S
    · intro t ht hne
      have hsub := mem_powerset.mp ht
      obtain ⟨i,hi,hni⟩ := (ssubset_iff_of_subset hsub).mp (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
      have hd : Disjoint (b ∪ t.biUnion B) (B i) := by
        refine disjoint_union_left.mpr ⟨base i,(disjoint_biUnion_left _ _ _).mpr ?_⟩
        intro j hj
        exact pairs (fun e => hni (e ▸ hj))
      exact if_neg fun he => hit i hi (hd.mono_left he)
    · exact fun h => (h (mem_powerset.mpr Subset.rfl)).elim
  · rw [if_neg fun h => hit h.2]
    push Not at hit
    obtain ⟨i,hi,hd⟩ := hit
    apply sum_off S i hi
    intro t
    rw [biUnion_insert]
    have e : E ⊆ b ∪ (B i ∪ t.biUnion B) ↔ E ⊆ b ∪ t.biUnion B := by
      constructor
      · intro h x hx
        rcases mem_union.mp (h hx) with hb|hu
        · exact mem_union_left _ hb
        exact mem_union_right _ ((mem_union.mp hu).resolve_left (disjoint_left.mp hd hx))
      · intro h x hx
        rcases mem_union.mp (h hx) with hb|hu
        · exact mem_union_left _ hb
        exact mem_union_right _ (mem_union_right _ hu)
    simp only [e]

lemma distinguish [Fintype V] (c : Finset V → ZMod 2) (b : Finset V)
    (B : I → Finset V) (base : ∀ i, Disjoint b (B i))
    (pairs : Pairwise (fun i j => Disjoint (B i) (B j)))
    (S : Finset I) (hS : S.Nonempty)
    (odd : (∑ E : Finset V,
      (if E ⊆ b ∪ S.biUnion B ∧ ∀ i ∈ S, ¬Disjoint E (B i)
        then (1 : ZMod 2) else 0) * c E) = 1) :
    let p := fun x : Finset V => ∑ E : Finset V, (if E ⊆ x then (1 : ZMod 2) else 0) * c E
    ∃ t : Finset I, decide (p (b ∪ t.biUnion B) = 0) ≠ decide (p b = 0) := by
  classical
  intro p
  have total : ∑ t ∈ S.powerset, p (b ∪ t.biUnion B) = 1 := by
    unfold p
    rw [sum_comm]
    simp only [← sum_mul,face_sum b _ B base pairs]
    exact odd
  have inj : ∀ a d : ZMod 2, decide (a = 0) = decide (d = 0) → a = d := by decide
  by_contra! mono
  have he (t : Finset I) : p (b ∪ t.biUnion B) = p b := inj _ _ (mono t)
  obtain ⟨i,hi⟩ := hS
  have z := sum_off S i hi (fun _ => p b) (fun _ => rfl)
  simp only [he] at total
  exact one_ne_zero (total.symm.trans z)

/-- A common bounded subsequence of shapes. For every desired length the
corresponding prefix occurs on a row of at least that length. -/
lemma freeze (cap : ℕ → ℕ) (a : ∀ n : ℕ, Fin (n+1) → ℕ)
    (h : ∀ n i, 0 < a n i ∧ a n i ≤ cap i.val) :
    ∃ b : ℕ → ℕ, (∀ i, 0 < b i) ∧
      ∀ m : ℕ, ∃ n : ℕ, ∃ e : Fin (m+1) → Fin (n+1),
        StrictMono e ∧ ∀ i, a n (e i) = b i.val := by
  classical
  let d (n i : ℕ) : Fin (cap i+1) :=
    if hi : i < n+1 then ⟨a n ⟨i,hi⟩,Nat.lt_succ_of_le (h n ⟨i,hi⟩).2⟩ else 0
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have point (i : ℕ) : ∃ v : Fin (cap i+1), ∀ᶠ n in u, d n i = v :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨d n i,rfl⟩)
  choose b hb using point
  refine ⟨fun i => (b i).val,?_,?_⟩
  · intro i
    obtain ⟨n,hn,he⟩ := (((eventually_ge_atTop i).filter_mono hu).and (hb i)).exists
    change 0 < (b i).val
    rw [← he]
    simpa only [d,dif_pos (show i < n+1 by omega)] using (h n ⟨i,by omega⟩).1
  · intro m
    have all : ∀ᶠ n in u, ∀ i : Fin (m+1), d n i.val = b i.val :=
      eventually_all.mpr fun i => hb _
    obtain ⟨n,hn,he⟩ := (((eventually_ge_atTop m).filter_mono hu).and all).exists
    refine ⟨n,fun i => ⟨i.val,by omega⟩,fun _ _ h => h,?_⟩
    intro i
    have hi := congrArg Fin.val (he i)
    simpa only [d,dif_pos (show i.val < n+1 by omega)] using hi

lemma label {m n : ℕ} (A : Fin (m+1) → Finset ℤ) (a : Fin (n+1) → ℕ)
    (ha : ∀ k, 0 < a k) {e : Fin (m+1) → Fin (n+1)} (he : StrictMono e)
    (hc : ∀ i, (A i).card = a (e i))
    (ord : ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) :
    ∃ (p : ℤ → Σ k, Fin (a k)) (r : ∀ i, ↥(A i) ≃ Fin (a (e i))),
      (∀ i (x : ↥(A i)), p x.val = ⟨e i,r i x⟩) ∧
      Set.InjOn p (↑(univ.biUnion A) : Set ℤ) ∧
      ∀ i (x : ↥(A i)) y, y ∈ univ.biUnion A → x.val ≤ y → e i ≤ (p y).1 := by
  classical
  let r (i) := Finset.equivFinOfCardEq (hc i)
  let p (x : ℤ) : Σ k, Fin (a k) :=
    if h : ∃ i, x ∈ A i then ⟨e h.choose,r _ ⟨x,h.choose_spec⟩⟩ else ⟨0,⟨0,ha 0⟩⟩
  have val (i) (x : ↥(A i)) : p x.val = ⟨e i,r i x⟩ := by
    have h : ∃ j, x.val ∈ A j := ⟨i,x.property⟩
    have eq : h.choose = i := by
      rcases lt_trichotomy h.choose i with hlt|heq|hgt
      · exact (lt_irrefl _ (ord _ _ hlt _ h.choose_spec _ x.property)).elim
      · exact heq
      · exact (lt_irrefl _ (ord _ _ hgt _ x.property _ h.choose_spec)).elim
    simp only [p,dif_pos h]
    exact (show ∀ j (hj : x.val ∈ A j), j = i →
      (⟨e j,r j ⟨x.val,hj⟩⟩ : Σ k, Fin (a k)) = ⟨e i,r i x⟩ from
        fun j _ hh => by subst j; rfl) _ _ eq
  refine ⟨p,r,val,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    rw [val i ⟨x,hi⟩,val j ⟨y,hj⟩] at hxy
    have eq : i = j := he.injective (congrArg Sigma.fst hxy)
    subst j
    exact congrArg Subtype.val ((r i).injective (eq_of_heq (Sigma.mk.inj hxy).2))
  · intro i x y hy hxy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    rw [val j ⟨y,hj⟩]
    exact he.monotone (not_lt.mp fun h => (ord _ _ h _ hj _ x.property).not_ge hxy)

lemma separate {U s t : Finset ℤ} {p : ℤ → V} (hp : Set.InjOn p (↑U : Set ℤ))
    (hs : s ⊆ U) (ht : t ⊆ U) (h : Disjoint s t) :
    Disjoint (s.image p) (t.image p) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,he⟩ := mem_image.mp hy
  exact disjoint_left.mp h hy' (hp (ht hz) (hs hy') he ▸ hz)

theorem sufficient : H1 → H2 → positive := by
  classical
  rintro ⟨cap,finite⟩ solve
  choose a ha good using finite
  obtain ⟨b,hb,matchRow⟩ := freeze cap a ha
  refine ⟨b,hb,?_⟩
  intro m A hA ord
  obtain ⟨n,e,he,hm⟩ := matchRow m
  obtain ⟨p,r,hp,hinj,horder⟩ := label A (a n) (fun i => (ha n i).1) he
    (fun i => (hA i).trans (hm i).symm) ord
  let V := Σ k, Fin (a n k)
  obtain ⟨R,even,faces⟩ := good n
  obtain ⟨c,hc⟩ := solve (Finset V) R even
  let poly (x : Finset V) := ∑ E : Finset V, (if E ⊆ x then (1 : ZMod 2) else 0) * c E
  refine ⟨fun t => decide (poly (t.image p) = 0),?_⟩
  intro k base B hb' hB hd hpair anchors
  let C : Fin (a n (e k)) → Finset V := fun j => (B ((r k).symm j)).image p
  have hd' (i) : Disjoint (base.image p) (C i) :=
    separate hinj hb' (hB _) (hd _)
  have hpair' : Pairwise (fun i j => Disjoint (C i) (C j)) :=
    fun _ _ h => separate hinj (hB _) (hB _) (hpair ((r k).symm.injective.ne h))
  have head (i) : (⟨e k,i⟩ : V) ∈ C i := by
    let x := (r k).symm i
    refine mem_image.mpr ⟨x.val,(anchors x).2.1,?_⟩
    rw [hp]
    simp [x]
  have above (i) (z : V) (hz : z ∈ C i) : e k ≤ z.1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact horder _ _ _ (hB _ hy) ((anchors _).2.2 hy)
  obtain ⟨S,hS,row⟩ := faces (e k) _ C hd' hpair' head above
  have odd := hc _ row
  obtain ⟨t,ht⟩ := distinguish c _ C hd' hpair' S hS (by
    refine Eq.trans ?_ odd
    refine sum_congr rfl fun E _ => ?_
    by_cases h : E ⊆ base.image p ∪ S.biUnion C ∧ ∀ i ∈ S, ¬Disjoint E (C i)
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h])
  refine ⟨t.image (r k).symm,∅,?_⟩
  simp only [image_union,image_biUnion,biUnion_image,biUnion_empty,union_empty]
  exact ht

/-- Separate the all-ones column from the column space. Over the binary
field the linear functional that separates them is an odd row dependency. -/
theorem binary_alternative : H2 := by
  classical
  intro X _ R parity
  let A : (X → ZMod 2) →ₗ[ZMod 2] (↥R → ZMod 2) :=
    { toFun := fun c v => ∑ x : X, v.val x * c x
      map_add' := by
        intro v w
        ext i
        simp only [Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro c v
        ext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  let t : ↥R → ZMod 2 := fun _ => 1
  by_cases h : t ∈ LinearMap.range A
  · obtain ⟨c,hc⟩ := h
    exact ⟨c,fun v hv => congrFun hc ⟨v,hv⟩⟩
  obtain ⟨l,hl,hr⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  let W : Finset ↥R := univ.filter (fun v => l (Pi.single v 1) = 1)
  have apply_l (y : ↥R → ZMod 2) : l y = ∑ v ∈ W, y v := by
    conv_lhs => rw [pi_eq_sum_univ' y]
    unfold W
    rw [map_sum,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [map_smul,smul_eq_mul]
    split
    · next h1 => rw [h1,mul_one]
    next h1 =>
      have e : ∀ v : ZMod 2, v ≠ 1 → v = 0 := by decide
      rw [e _ h1,mul_zero]
  have odd : (W.card : ZMod 2) ≠ 0 := by
    rw [apply_l] at hl
    simpa [t] using hl
  have zero (x : X) : ∑ v ∈ W, v.val x = 0 := by
    have mem : l (A (Pi.single x 1)) ∈ (LinearMap.range A).map l :=
      ⟨_,⟨_,rfl⟩,rfl⟩
    rw [hr,Submodule.mem_bot,apply_l] at mem
    simpa [A,Pi.single_apply] using mem
  let L := W.image Subtype.val
  have sub : L ⊆ R := image_subset_iff.mpr fun v _ => v.property
  have eq : ∑ v ∈ L, v = 0 := by
    unfold L
    rw [sum_image (Subtype.val_injective.injOn)]
    exact funext fun x => (Finset.sum_apply _ _ _).trans (zero x)
  have card : L.card = W.card := card_image_of_injective _ Subtype.val_injective
  have hc := parity L sub eq
  rw [card] at hc
  exact (odd hc).elim

omit [DecidableEq V] in
lemma zeta_injective : Function.Injective
    (fun c : Finset V → ZMod 2 => fun s : Finset V => ∑ E ∈ s.powerset, c E) := by
  classical
  intro c d h
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he : ∑ E ∈ s.powerset, c E = ∑ E ∈ s.powerset, d E := congrFun h s
    have hm : s ∈ s.powerset := mem_powerset.mpr Subset.rfl
    rw [← add_sum_erase _ _ hm,← add_sum_erase _ d hm] at he
    have small : ∑ E ∈ s.powerset.erase s, c E = ∑ E ∈ s.powerset.erase s, d E := by
      refine sum_congr rfl fun E hE => ih _ ?_
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_erase.mp hE).2,(mem_erase.mp hE).1⟩
    rw [small] at he
    exact add_right_cancel he

lemma represent [Fintype V] (p : Finset V → ZMod 2) :
    ∃ c : Finset V → ZMod 2, ∀ x : Finset V,
      (∑ E : Finset V, (if E ⊆ x then (1 : ZMod 2) else 0) * c E) = p x := by
  have onto := Finite.injective_iff_surjective.mp (zeta_injective (V:=V))
  obtain ⟨c,hc⟩ := onto p
  refine ⟨c,fun x => ?_⟩
  have e : univ.filter (fun E : Finset V => E ⊆ x) = x.powerset := by ext; simp
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,e]
  exact congrFun hc x

lemma some_face (g : Finset I → ZMod 2) (ne : ∃ t, g t ≠ g ∅) :
    ∃ s : Finset I, s.Nonempty ∧ ∑ t ∈ s.powerset, g t = 1 := by
  classical
  by_contra! no
  have e : g = (fun _ => g ∅) := by
    apply zeta_injective
    funext s
    by_cases h : s.Nonempty
    · have z : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
      have eq := z _ (no s h)
      obtain ⟨i,hi⟩ := h
      exact eq.trans (sum_off s i hi (fun _ => g ∅) (fun _ => rfl)).symm
    rw [not_nonempty_iff_eq_empty.mp h]
    simp
  obtain ⟨t,ht⟩ := ne
  exact ht (congrFun e t)

omit [DecidableEq V] in
lemma parity_rows [Fintype V] (c : V → ZMod 2)
    (L : Finset (V → ZMod 2)) (h : ∀ v ∈ L, ∑ E, v E * c E = 1)
    (zero : (∑ v ∈ L, v) = 0) : (L.card : ZMod 2) = 0 := by
  calc
    _ = ∑ _ ∈ L, (1 : ZMod 2) := by simp
    _ = ∑ v ∈ L, ∑ E, v E * c E := sum_congr rfl fun v hv => (h v hv).symm
    _ = ∑ E, (∑ v ∈ L, v) E * c E := by rw [sum_comm]; simp only [Finset.sum_apply,sum_mul]
    _ = 0 := by rw [zero]; simp

lemma avoid_all {a : ℕ → ℕ} {f : Finset ℕ → ZMod 2} (H : ∀ m, Avoids (block a) m f)
    (k : ℕ) (b : Finset ℕ) (B : ↥(block a k) → Finset ℕ)
    (hd : ∀ i, Disjoint b (B i)) (hb : Anchored (block a k) B) :
    ∃ t : Finset ↥(block a k), f (b ∪ t.biUnion B) ≠ f b := by
  obtain ⟨m,hm,hb'⟩ := upper B (max (k+1) (b.sup id+1))
  have h1 : b ⊆ range m := by
    intro x hx
    have he : x ≤ b.sup id := le_sup (f:=id) hx
    exact mem_range.mpr (by omega)
  exact not_forall.mp (H m k (by omega) b B h1
    (fun i _ h => mem_range.mpr (hb' i _ h)) hd hb)

lemma lift_row {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ)
    {f : Finset ℕ → ZMod 2} (hf : ∀ m, Avoids (block a) m f) :
    let V := Σ k : Fin (n+1), Fin (a k.val)
    ∃ p : Finset V → ZMod 2,
      ∀ (k : Fin (n+1)) (b : Finset V) (B : Fin (a k.val) → Finset V),
        (∀ i, Disjoint b (B i)) →
        Pairwise (fun i j => Disjoint (B i) (B j)) →
        (∀ i, (⟨k,i⟩ : V) ∈ B i) → (∀ i, ∀ z ∈ B i, k ≤ z.1) →
        ∃ t : Finset (Fin (a k.val)), p (b ∪ t.biUnion B) ≠ p b := by
  classical
  intro V
  let g : V → ℕ := fun z => start a z.1.val + z.2.val
  have gm (z : V) : g z ∈ block a z.1.val := by
    have lt := z.2.isLt
    simp only [g,block,start,mem_Ico,sum_range_succ]
    omega
  have go (x y : V) (h : x.1 < y.1) : g x < g y :=
    (mem_Ico.mp (gm x)).2.trans_le (((start_strict ha).monotone
      (show x.1.val+1 ≤ y.1.val from h)).trans (mem_Ico.mp (gm y)).1)
  have inj : Function.Injective g := by
    rintro ⟨k,i⟩ ⟨l,j⟩ he
    rcases lt_trichotomy k l with hl|hl|hl
    · exact ((go ⟨k,i⟩ ⟨l,j⟩ hl).ne he).elim
    · subst l
      have eq : i = j := Fin.ext (Nat.add_left_cancel he)
      rw [eq]
    · exact ((go ⟨l,j⟩ ⟨k,i⟩ hl).ne he.symm).elim
  refine ⟨fun t => f (t.image g),?_⟩
  intro k b B hd hp startAt after
  let r (i : Fin (a k.val)) : ↥(block a k.val) := ⟨g ⟨k,i⟩,gm ⟨k,i⟩⟩
  have ri : Function.Injective r := by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj (inj (congrArg Subtype.val h))).2
  let e := Equiv.ofBijective r (Fintype.bijective_iff_injective_and_card r |>.mpr
    ⟨ri,by simp [block_card]⟩)
  let C (x : ↥(block a k.val)) := (B (e.symm x)).image g
  have hc : Anchored (block a k.val) C := by
    refine ⟨fun _ _ h => (disjoint_image inj).mpr (hp (e.symm.injective.ne h)),?_⟩
    intro x
    have eq : g ⟨k,e.symm x⟩ = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    refine ⟨mem_image.mpr ⟨_,startAt _,eq⟩,?_⟩
    intro y hy
    obtain ⟨⟨l,j⟩,hj,rfl⟩ := mem_image.mp hy
    rw [← eq]
    rcases (after _ _ hj).eq_or_lt with he|he
    · change k = l at he
      subst l
      by_cases h : e.symm x = j
      · rw [h]
      exact (disjoint_left.mp (hp h) hj (startAt j)).elim
    · exact (go _ _ he).le
  obtain ⟨t,ht⟩ := avoid_all hf k.val _ C (fun _ => (disjoint_image inj).mpr (hd _)) hc
  refine ⟨t.image e.symm,?_⟩
  simp only [image_union,image_biUnion,biUnion_image]
  exact ht

/-- Necessity of the finite face-selection criterion. -/
theorem necessary (h : positive) : H1 := by
  classical
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨f,hf⟩ := compact_witness ha h
  refine ⟨a,fun n => ⟨fun k => a k.val,fun k => ⟨ha _,le_rfl⟩,?_⟩⟩
  let V := Σ k : Fin (n+1), Fin (a k.val)
  obtain ⟨p,hp⟩ := lift_row ha n hf
  obtain ⟨c,hc⟩ := represent p
  let R := univ.filter (fun v : Finset V → ZMod 2 => ∑ E, v E * c E = 1)
  refine ⟨R,fun L hL => parity_rows c L fun v hv => (mem_filter.mp (hL hv)).2,?_⟩
  intro k b B hd pairs front later
  have diff := hp k b B hd pairs front later
  obtain ⟨S,hS,hs⟩ := some_face (fun t => p (b ∪ t.biUnion B)) (by simpa using diff)
  refine ⟨S,hS,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have eq (E : Finset V) := face_sum b E B hd pairs S
  simp_rw [← hc] at hs
  rw [sum_comm] at hs
  simp only [← sum_mul,eq] at hs
  refine Eq.trans ?_ hs
  refine sum_congr rfl fun E _ => ?_
  dsimp only
  by_cases h : E ⊆ b ∪ S.biUnion B ∧ ∀ i ∈ S, ¬Disjoint E (B i)
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

theorem incidence_iff : positive ↔ H1 :=
  ⟨necessary,fun h => sufficient h binary_alternative⟩

end Incidence

end BlockColor

/-! A checked seven-bit rigidity certificate for the (2,2,2,n) starter. -/
namespace BlockColor.Starter

open Finset

/-- Three disjoint masks on seven positions. The two directions start at
the consecutive positions 2k and 2k+1, without covering each other. -/
def legal (k b u v : ℕ) : Bool :=
  decide (k < 3) && (b &&& u == 0) && (b &&& v == 0) && (u &&& v == 0) &&
  (u &&& (2^(2*k+2)-1) == 2^(2*k)) && (v &&& (2^(2*k+2)-1) == 2^(2*k+1)) &&
  (u &&& 127 == u) && (v &&& 127 == v)

def Good (p : ℕ → Bool) : Prop :=
  ∀ (k b u v : ℕ), legal k b u v = true → ∀ c,
    p b = c → p (b ||| u) = c → p (b ||| v) = c → p (b ||| u ||| v) = c → False

lemma Good.neg {p : ℕ → Bool} (h : Good p) : Good (fun i => !p i) := by
  intro k b u v hk c e f g j
  have r (x : Bool) (he : (!x) = c) : x = !c := by rw [← he,Bool.not_not]
  exact h k b u v hk (!c) (r _ e) (r _ f) (r _ g) (r _ j)

/-- A clause is encoded by masks of its positive and negative literals. -/
def Sat (p : ℕ → Bool) (a b : ℕ) : Prop :=
  ∃ i, (a.testBit i = true ∧ p i = true) ∨ (b.testBit i = true ∧ p i = false)

def del (a i : ℕ) : ℕ := (a ||| 2^i) ^^^ 2^i

lemma kept {a i j : ℕ} (h : a.testBit j = true) (hne : i ≠ j) :
    (del a i).testBit j = true := by
  simp [del,Nat.testBit_or,Nat.testBit_xor,hne,h]

variable {p : ℕ → Bool} {a b c d : ℕ}

lemma res (i : ℕ) (ha : Sat p a b) (hc : Sat p c d) :
    Sat p (del a i ||| c) (b ||| del d i) := by
  cases hi : p i with
  | false =>
    obtain ⟨j,hj⟩ := ha
    refine ⟨j,?_⟩
    rcases hj with ⟨h,hp⟩|⟨h,hp⟩
    · have ne : i ≠ j := by rintro rfl; simp [hi] at hp
      exact Or.inl ⟨by simp [Nat.testBit_or,kept h ne],hp⟩
    · exact Or.inr ⟨by simp [Nat.testBit_or,h],hp⟩
  | true =>
    obtain ⟨j,hj⟩ := hc
    refine ⟨j,?_⟩
    rcases hj with ⟨h,hp⟩|⟨h,hp⟩
    · exact Or.inl ⟨by simp [Nat.testBit_or,h],hp⟩
    · have ne : i ≠ j := by rintro rfl; simp [hi] at hp
      exact Or.inr ⟨by simp [Nat.testBit_or,kept h ne],hp⟩

lemma weaken {e f : ℕ} (h : Sat p a b)
    (ok : ((a ||| e == e) && (b ||| f == f)) = true) : Sat p e f := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
  have x' := congrArg (fun n : ℕ => n.testBit i) (eq_of_beq x)
  have y' := congrArg (fun n : ℕ => n.testBit i) (eq_of_beq y)
  refine ⟨i,?_⟩
  simp only [Nat.testBit_or] at x' y'
  grind

def four (x y z w : ℕ) : ℕ := 2^x ||| 2^y ||| 2^z ||| 2^w

lemma pos (h : Good p) (k b u v : ℕ) (l : legal k b u v = true) :
    Sat p (four b (b ||| u) (b ||| v) (b ||| u ||| v)) 0 := by
  by_contra hn
  apply h k b u v l false <;> apply Bool.eq_false_iff.mpr <;>
    intro hx <;> exact hn ⟨_,Or.inl ⟨by simp [four,Nat.testBit_or,Nat.testBit_two_pow],hx⟩⟩

lemma neg (h : Good p) (k b u v : ℕ) (l : legal k b u v = true) :
    Sat p 0 (four b (b ||| u) (b ||| v) (b ||| u ||| v)) := by
  obtain ⟨i,hi⟩ := pos h.neg k b u v l
  exact ⟨i,by simpa using hi⟩

lemma impossible (h : Sat p 0 0) : False := by
  simp [Sat] at h

lemma ends (h : ¬(p 0 = true ∧ p 64 = true)) : Sat p 0 (2^0 ||| 2^64) := by
  by_cases e : p 0 = true
  · exact ⟨64,Or.inr ⟨by decide, Bool.eq_false_iff.mpr fun hh => h ⟨e,hh⟩⟩⟩
  exact ⟨0,Or.inr ⟨by decide, Bool.eq_false_iff.mpr e⟩⟩
/- The binary coloring of a seven-bit word has no monochromatic squares at
any of the three prescribed pairs of minima. If the seventh bit changes the
color at the full six-bit input from one to zero, both colors at the empty
six-bit input are forced to be one. Each line below is a resolution inference
checked by reduction of natural-number masks in the Lean kernel. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
theorem endpoint (h : Good p) (ha : p 63 = true) (hb : p 127 = false) :
    p 0 = true ∧ p 64 = true := by
  by_contra hn
  have topbit : Sat p (2^63) 0 := ⟨63,Or.inl ⟨by decide,ha⟩⟩
  have endbit : Sat p 0 (2^127) := ⟨127,Or.inr ⟨by decide,hb⟩⟩
  have s2693 := weaken (e:=0x40004000000010000000000000000) (f:=0x20002000000000000000000000000000)
    (res 127 (res 77 (pos h 0 64 13 50 rfl) (res 93 (pos h 0 64 29 34 rfl) (neg h 2 77 16 32 rfl))) endbit) rfl
  have s2694 := weaken (e:=0x60000000000000000000000000000) (f:=0x6a482c00000000000000000000000000)
    (res 98 (res 64 s2693 (res 66 (res 65 (res 81 (res 82 (pos h 2 66 16 32 rfl) (res 97 (pos h 2 65 16 32 rfl) (neg h 0 64 33 18 rfl))) (neg h 0 64 17 42 rfl)) (neg h 0 64 1 42 rfl)) (neg h 0 64 57 2 rfl))) (neg h 1 98 20 8 rfl)) rfl
  have s2695 := weaken (e:=0x40004000000000000000000000000) (f:=0x20002000000000000000000000000000)
    (res 127 (res 64 s2693 (res 0 (res 13 (pos h 0 0 13 114 rfl) (res 29 (pos h 0 0 29 98 rfl) (neg h 2 13 16 96 rfl))) (ends hn))) endbit) rfl
  have s2696 := weaken (e:=0) (f:=0x44008804000000010000000000000000)
    (res 127 (res 73 (res 77 (res 0 (res 54 (pos h 0 0 73 54 rfl) (res 50 (pos h 0 0 77 50 rfl) (neg h 1 50 4 72 rfl))) (ends hn)) (neg h 0 64 13 34 rfl)) (neg h 0 64 9 34 rfl)) endbit) rfl
  have s2697 := weaken (e:=0x60400000200400000000000000001) (f:=0xc0000000000000000000)
    (res 127 (res 63 topbit (res 13 (pos h 0 0 13 114 rfl) (res 14 (pos h 0 0 113 14 rfl) (res 21 (pos h 0 0 21 106 rfl) (res 46 (pos h 0 0 81 46 rfl) (res 57 (pos h 0 0 57 70 rfl) (res 12 (res 8 (res 4 (pos h 1 0 4 8 rfl) (neg h 0 4 17 42 rfl)) (neg h 0 8 49 6 rfl)) (neg h 0 12 1 66 rfl)))))))) endbit) rfl
  have s2698 := weaken (e:=0) (f:=0x6ee8a800000000000000000000000000)
    (res 127 (res 114 (res 98 s2695 (res 102 (res 113 (res 106 (res 64 (res 77 (pos h 0 64 13 50 rfl) (res 78 (pos h 0 64 49 14 rfl) (res 89 (pos h 0 64 25 38 rfl) (res 93 (res 81 (res 68 (pos h 0 68 25 34 rfl) (res 72 (pos h 0 72 21 34 rfl) (res 70 (res 69 (res 74 (res 79 (pos h 0 64 5 10 rfl) (res 0 s2697 (res 1 (res 33 (pos h 2 1 80 32 rfl) (neg h 0 0 33 78 rfl)) (neg h 0 0 1 122 rfl)))) (neg h 0 72 49 2 rfl)) (neg h 0 68 1 50 rfl)) (neg h 0 68 49 2 rfl)))) (neg h 1 81 36 8 rfl)) (neg h 2 77 16 32 rfl))))) s2696) s2694) (neg h 1 113 4 8 rfl)) (neg h 1 98 4 24 rfl))) (neg h 1 114 4 8 rfl)) endbit) rfl
  have s2699 := weaken (e:=0x60e40000000010000000000000000) (f:=0x6c208000000000000000000000000000)
    (res 127 (res 78 (pos h 0 64 49 14 rfl) (res 89 (pos h 0 64 25 38 rfl) (res 65 (pos h 0 64 1 42 rfl) (res 66 (pos h 0 64 41 2 rfl) (res 81 (res 73 (res 70 (res 79 (pos h 0 64 9 6 rfl) (res 0 s2697 (res 1 (res 33 (pos h 2 1 80 32 rfl) (neg h 0 0 33 78 rfl)) (neg h 0 0 1 122 rfl)))) (neg h 1 66 4 56 rfl)) (neg h 1 65 52 8 rfl)) (neg h 1 81 36 8 rfl)))))) endbit) rfl
  have s2700 := weaken (e:=0) (f:=0x6ee8a000000000000000000000000000)
    (res 127 (res 113 (res 114 (res 98 s2695 (res 102 (res 96 (res 107 (res 106 (res 97 (pos h 0 96 1 10 rfl) (res 105 (res 64 s2699 (res 66 (res 0 (res 41 (pos h 0 0 41 66 rfl) (res 61 (pos h 0 0 61 66 rfl) (res 21 (pos h 0 0 21 106 rfl) (res 1 (pos h 0 0 1 106 rfl) (neg h 1 1 20 40 rfl))))) (ends hn)) (neg h 0 64 57 2 rfl))) (neg h 1 97 20 8 rfl))) (neg h 1 98 20 8 rfl)) s2698) (neg h 0 96 21 2 rfl)) (neg h 1 98 4 24 rfl))) (neg h 1 114 4 8 rfl)) (neg h 1 113 4 8 rfl)) endbit) rfl
  have s2701 := weaken (e:=0x20002000000000000000000000001) (f:=0x40004000000000000000000000000000)
    (res 127 (res 14 (pos h 0 0 113 14 rfl) (res 30 (pos h 0 0 97 30 rfl) (neg h 2 14 16 96 rfl))) endbit) rfl
  have s2702 := weaken (e:=0x20002000000000000000000000000) (f:=0x40004000000000000000000000000000)
    (res 127 (res 0 s2701 (res 64 (res 78 (pos h 0 64 49 14 rfl) (res 94 (pos h 0 64 33 30 rfl) (neg h 2 78 16 32 rfl))) (ends hn))) endbit) rfl
  have s2703 := weaken (e:=0x22000000000010000000000000000) (f:=0x44408000000000000000000000000000)
    (res 127 (res 78 (pos h 0 64 49 14 rfl) (res 82 (pos h 0 64 45 18 rfl) (res 90 (res 86 (res 101 (pos h 0 64 37 26 rfl) (res 68 (pos h 0 68 41 18 rfl) (neg h 0 68 33 10 rfl))) (neg h 1 82 4 40 rfl)) (neg h 1 82 36 8 rfl)))) endbit) rfl
  have s2704 := weaken (e:=0) (f:=0x6ee88000000000000000000000000000)
    (res 127 (res 113 (res 114 (res 109 (res 96 (pos h 0 96 13 18 rfl) (res 98 (res 97 (res 64 s2703 (res 66 (res 82 (pos h 2 66 16 32 rfl) (res 105 (res 101 (pos h 1 97 4 8 rfl) (neg h 0 64 37 18 rfl)) (neg h 0 64 41 18 rfl))) (neg h 0 64 57 2 rfl))) (neg h 0 96 1 26 rfl)) (neg h 0 96 25 2 rfl))) s2700) (neg h 1 114 4 8 rfl)) (neg h 1 113 4 8 rfl)) endbit) rfl
  have s2705 := weaken (e:=0x8000000000000000000000000000) (f:=0x6ee00000000000010000000000000000)
    (res 127 (res 113 (res 114 (res 66 (res 65 (res 0 (res 45 (pos h 0 0 45 66 rfl) (res 61 (pos h 0 0 61 66 rfl) (res 46 (pos h 0 0 65 46 rfl) (res 62 (pos h 0 0 65 62 rfl) (res 13 (pos h 0 0 13 114 rfl) (res 14 (pos h 0 0 113 14 rfl) (res 29 (res 30 (res 98 (pos h 0 0 29 98 rfl) (res 97 (pos h 0 0 97 30 rfl) (res 106 (res 96 (res 101 (pos h 0 96 5 10 rfl) (neg h 1 97 4 24 rfl)) (neg h 0 96 21 2 rfl)) (neg h 1 98 20 8 rfl)))) (neg h 2 14 16 32 rfl)) (neg h 2 13 16 32 rfl)))))))) (ends hn)) (neg h 0 64 1 58 rfl)) (neg h 0 64 57 2 rfl)) (neg h 1 114 4 8 rfl)) (neg h 1 113 4 8 rfl)) endbit) rfl
  have s2706 := weaken (e:=0x8020000000010000000000000000) (f:=0x6e400000000000000000000000000000)
    (res 127 (res 114 (res 77 (pos h 0 64 13 50 rfl) (res 74 (pos h 0 64 37 10 rfl) (res 90 (pos h 0 64 37 26 rfl) (res 72 (res 66 (res 106 (res 109 (pos h 0 64 45 2 rfl) (res 93 (pos h 0 72 21 34 rfl) (neg h 2 77 16 32 rfl))) (neg h 2 74 16 32 rfl)) (neg h 1 66 52 8 rfl)) (neg h 0 72 49 2 rfl))))) (neg h 1 114 4 8 rfl)) endbit) rfl
  have s2707 := weaken (e:=0x48004000002400000000000000001) (f:=0x20000000200000000000000000000000)
    (res 127 (res 63 topbit (res 13 (pos h 0 0 13 114 rfl) (res 29 (pos h 0 0 29 98 rfl) (res 38 (pos h 0 0 73 38 rfl) (res 45 (res 4 (pos h 0 4 41 66 rfl) (neg h 0 4 25 34 rfl)) (neg h 2 13 80 32 rfl)))))) endbit) rfl
  have s2708 := weaken (e:=0x8000000000000000000000000000) (f:=0x6ee00000000000000000000000000000)
    (res 127 (res 113 (res 114 (res 64 (res 101 s2706 (res 97 (res 110 (res 96 (pos h 0 96 17 14 rfl) (res 65 (pos h 0 64 1 46 rfl) (res 98 (res 73 (res 69 (res 93 (pos h 0 64 29 34 rfl) (res 102 (pos h 0 64 9 38 rfl) (res 68 (pos h 0 68 1 42 rfl) (res 70 (res 0 s2707 (res 1 (res 17 (pos h 2 1 16 96 rfl) (neg h 0 0 17 102 rfl)) (neg h 0 0 1 122 rfl))) (neg h 0 68 49 2 rfl))))) (neg h 1 65 4 56 rfl)) (neg h 1 65 52 8 rfl)) (neg h 0 96 25 2 rfl)))) s2702) (neg h 1 97 4 24 rfl))) s2705) (neg h 1 114 4 8 rfl)) (neg h 1 113 4 8 rfl)) endbit) rfl
  have s2709 := weaken (e:=0x10000000000000000) (f:=0x6ee00000000000000000000000000000)
    (res 127 (res 111 s2708 (res 115 (res 113 (res 114 (res 65 (pos h 0 64 1 50 rfl) (res 77 (pos h 0 64 13 50 rfl) (res 66 (pos h 0 64 49 2 rfl) (res 78 (pos h 0 64 49 14 rfl) (res 109 s2703 (res 73 (res 69 (res 74 (res 70 (res 98 s2695 (res 93 (res 79 (pos h 0 64 5 10 rfl) (res 106 (res 102 (res 96 (res 80 (pos h 0 80 13 34 rfl) (res 85 (pos h 0 64 21 42 rfl) (res 97 (pos h 0 96 1 18 rfl) (res 82 (res 81 (res 105 (res 91 (pos h 0 64 9 18 rfl) (res 0 s2697 (res 107 s2699 (res 26 (res 58 (res 10 (res 42 (pos h 2 10 16 32 rfl) (neg h 0 0 65 42 rfl)) (neg h 0 0 97 10 rfl)) (neg h 0 0 65 58 rfl)) (neg h 0 0 65 26 rfl))))) (neg h 1 65 20 40 rfl)) (neg h 0 80 1 42 rfl)) (neg h 0 80 41 2 rfl))))) (neg h 0 96 21 2 rfl)) (neg h 1 98 4 24 rfl)) (neg h 1 98 20 8 rfl))) (neg h 2 77 16 32 rfl))) (neg h 1 66 4 56 rfl)) (neg h 1 66 52 8 rfl)) (neg h 1 65 4 56 rfl)) (neg h 1 65 52 8 rfl))))))) (neg h 1 114 4 8 rfl)) (neg h 1 113 4 8 rfl)) s2704)) endbit) rfl
  have s2710 := weaken (e:=0) (f:=0x6ee00000000000000000000000000000)
    (res 127 (res 113 (res 111 s2708 (res 115 (res 64 s2709 (res 66 (res 0 (res 49 (pos h 0 0 49 66 rfl) (res 2 (pos h 0 0 113 2 rfl) (res 57 (res 53 (res 70 (pos h 0 0 57 70 rfl) (res 74 (pos h 0 0 53 74 rfl) (res 68 (res 101 (res 94 (pos h 0 68 33 26 rfl) (res 26 (pos h 0 0 101 26 rfl) (neg h 1 2 68 24 rfl))) (neg h 0 64 37 10 rfl)) (neg h 0 68 49 2 rfl)))) (neg h 1 49 4 72 rfl)) (neg h 1 49 68 8 rfl)))) (ends hn)) (neg h 0 64 57 2 rfl))) s2704)) (neg h 1 113 4 8 rfl)) endbit) rfl
  have s2711 := weaken (e:=0x1000000000000000000000000000105) (f:=0xc008000000000880000000000002010)
    (res 127 (res 102 (res 107 (res 25 (pos h 0 0 25 102 rfl) (res 105 (pos h 0 0 105 2 rfl) (res 24 (res 104 (pos h 2 8 16 96 rfl) (neg h 0 104 1 18 rfl)) (neg h 0 24 1 98 rfl)))) (neg h 1 67 4 40 rfl)) (neg h 0 4 9 98 rfl)) endbit) rfl
  have s2712 := weaken (e:=0x200000000000000000000000000000) (f:=0x6e400000000000010000000000000000)
    (res 127 (res 63 topbit (res 114 (res 120 (res 66 (res 65 (res 0 (res 62 (pos h 0 0 65 62 rfl) (res 13 (pos h 0 0 13 114 rfl) (res 61 (pos h 0 0 61 66 rfl) (res 10 (pos h 0 0 117 10 rfl) (res 12 (res 2 (res 8 (res 67 (pos h 0 0 65 2 rfl) (res 4 (pos h 1 0 4 8 rfl) (res 6 (res 5 (res 71 (pos h 0 0 65 6 rfl) (res 111 (res 109 (pos h 0 0 109 2 rfl) (res 106 (pos h 0 0 5 106 rfl) (res 98 s2695 (neg h 1 98 20 8 rfl)))) s2711)) (neg h 0 4 1 58 rfl)) (neg h 0 4 57 2 rfl)))) (neg h 0 8 113 2 rfl)) (neg h 1 2 116 8 rfl)) (neg h 0 12 1 50 rfl)))))) (ends hn)) (neg h 0 64 1 58 rfl)) (neg h 0 64 57 2 rfl)) (neg h 0 120 1 2 rfl)) (neg h 1 114 4 8 rfl))) endbit) rfl
  have s2713 := weaken (e:=0x40000000001000000000000000000) (f:=0x60402000000020000000000000000000)
    (res 127 (res 98 s2695 (res 93 (res 106 (pos h 0 72 21 34 rfl) (neg h 1 98 20 8 rfl)) (neg h 2 77 16 32 rfl))) endbit) rfl
  have s2714 := weaken (e:=0) (f:=0x6ec00000000000000000000000000000)
    (res 127 (res 114 (res 117 (res 64 (res 77 (pos h 0 64 13 50 rfl) (res 74 (pos h 0 64 53 10 rfl) (res 72 (res 109 (res 82 (pos h 0 64 45 18 rfl) (res 90 (pos h 0 72 37 18 rfl) (neg h 1 82 36 8 rfl))) s2713) (neg h 0 72 49 2 rfl)))) s2712) s2710) (neg h 1 114 4 8 rfl)) endbit) rfl
  have s2715 := weaken (e:=0x2000000001010000000000000000) (f:=0x4e000000000000000000000000000000)
    (res 127 (res 120 (res 82 (pos h 0 64 45 18 rfl) (res 90 (pos h 0 72 37 18 rfl) (res 86 (res 88 (res 105 (pos h 0 64 41 22 rfl) (res 104 (pos h 2 72 16 32 rfl) (neg h 0 104 1 18 rfl))) (neg h 0 88 33 2 rfl)) (neg h 1 82 4 40 rfl)))) (neg h 0 120 1 2 rfl)) endbit) rfl
  have s2716 := weaken (e:=0x400000000000010000000000000000) (f:=0x4e000004000000000000000000000000)
    (res 127 (res 73 (pos h 0 64 9 54 rfl) (res 102 (res 96 (res 89 (pos h 0 64 25 38 rfl) (res 105 (pos h 0 96 9 22 rfl) (neg h 2 73 16 32 rfl))) (neg h 0 96 25 2 rfl)) (neg h 1 98 4 24 rfl))) endbit) rfl
  have s2717 := weaken (e:=0x20001010000000000000000) (f:=0xa000000000000000000000000000)
    (res 127 (res 110 (pos h 0 72 17 38 rfl) (res 102 (pos h 0 64 25 38 rfl) (res 108 (res 100 (pos h 1 64 36 8 rfl) (neg h 0 100 9 2 rfl)) (neg h 0 108 1 2 rfl)))) endbit) rfl
  have s2718 := weaken (e:=0x400000000000010000000000000000) (f:=0x6e000000000000000000000000000000)
    (res 127 (res 120 (res 73 (pos h 0 64 9 54 rfl) (res 72 (res 109 s2715 (res 98 (res 93 (pos h 0 64 29 34 rfl) (res 77 (res 111 (pos h 0 64 13 34 rfl) (res 89 s2717 (res 88 (res 105 (res 104 (pos h 2 72 16 32 rfl) (res 86 (pos h 0 64 41 22 rfl) (res 94 (pos h 0 72 33 22 rfl) (res 106 (res 82 (res 85 (pos h 0 64 21 42 rfl) (res 95 (pos h 0 64 13 18 rfl) (res 84 (res 92 (pos h 1 64 20 8 rfl) (neg h 0 92 1 2 rfl)) (neg h 0 84 1 10 rfl)))) (neg h 1 82 4 40 rfl)) (neg h 0 104 17 2 rfl))))) (neg h 2 73 16 32 rfl)) (neg h 0 88 1 34 rfl)))) (neg h 2 77 16 32 rfl))) s2716)) (neg h 0 72 1 50 rfl))) (neg h 0 120 1 2 rfl)) endbit) rfl
  have s2719 := weaken (e:=0x440000000000000000000000000040) (f:=0x64002000000000002000000000002000)
    (res 127 (res 63 topbit (res 98 s2695 (res 29 (res 102 (res 20 (pos h 0 20 9 98 rfl) (res 22 (pos h 2 6 16 96 rfl) (neg h 0 20 41 2 rfl))) (neg h 1 98 4 24 rfl)) (neg h 2 13 16 96 rfl)))) endbit) rfl
  have s2720 := weaken (e:=0x400000000000000000000000000000) (f:=0x6e000000000000000000000000000000)
    (res 63 topbit (res 127 (res 64 s2718 (res 66 (res 65 (res 0 (res 62 (pos h 0 0 65 62 rfl) (res 9 (pos h 0 0 9 118 rfl) (res 61 (pos h 0 0 61 66 rfl) (res 8 (res 60 (res 52 (pos h 1 0 52 8 rfl) (res 54 (res 73 (pos h 0 0 73 54 rfl) (res 114 (res 13 (pos h 0 0 13 114 rfl) (res 12 (res 4 (pos h 1 0 4 8 rfl) (res 6 (res 109 (res 18 (pos h 0 0 109 18 rfl) (res 36 (pos h 0 36 73 18 rfl) (res 22 (res 38 (pos h 2 6 16 32 rfl) (neg h 0 36 25 2 rfl)) (neg h 1 18 4 104 rfl)))) s2719) (neg h 0 4 57 2 rfl))) (neg h 0 12 1 50 rfl))) (neg h 0 64 9 50 rfl))) (neg h 0 52 9 2 rfl))) (neg h 0 60 1 2 rfl)) (neg h 0 8 1 54 rfl))))) (ends hn)) (neg h 0 64 1 58 rfl)) (neg h 0 64 57 2 rfl))) endbit)) rfl
  have s2721 := weaken (e:=0x2000000000000000000000000011) (f:=0x44000000000000000000000000000000)
    (res 127 (res 18 (pos h 0 0 109 18 rfl) (res 22 (pos h 0 4 105 18 rfl) (neg h 1 18 4 104 rfl))) endbit) rfl
  have s2722 := weaken (e:=0) (f:=0x6e000000000000010000000000000000)
    (res 63 topbit (res 127 (res 118 s2720 (res 119 (res 114 (res 65 (res 0 (res 54 (pos h 0 0 65 54 rfl) (res 13 (pos h 0 0 13 114 rfl) (res 4 (res 109 s2721 (res 98 s2695 (res 29 (res 102 (pos h 0 4 25 98 rfl) (neg h 1 98 4 24 rfl)) (neg h 2 13 16 96 rfl)))) (neg h 0 4 9 50 rfl)))) (ends hn)) (neg h 0 64 1 58 rfl)) (neg h 1 114 4 8 rfl)) s2714)) endbit)) rfl
  have s2723 := weaken (e:=0) (f:=0x6e002000000000000000000000000000)
    (res 127 (res 118 s2720 (res 114 (res 64 (res 77 (pos h 0 64 13 50 rfl) (res 119 (res 98 s2695 (res 93 (res 102 (res 80 (pos h 0 80 13 34 rfl) (res 81 (pos h 0 64 17 38 rfl) (neg h 0 80 1 42 rfl))) (neg h 1 98 4 24 rfl)) (neg h 2 77 16 32 rfl))) s2714)) s2722) (neg h 1 114 4 8 rfl))) endbit) rfl
  have s2724 := weaken (e:=0) (f:=0x6e000000000000000000000000000000)
    (res 127 (res 118 s2720 (res 114 (res 119 (res 64 (res 109 (res 96 (pos h 0 96 13 18 rfl) (res 82 (pos h 0 64 45 18 rfl) (res 97 (res 86 (pos h 0 64 33 22 rfl) (neg h 1 82 4 40 rfl)) (neg h 0 96 1 26 rfl)))) s2723) s2722) s2714) (neg h 1 114 4 8 rfl))) endbit) rfl
  have s2725 := weaken (e:=0x42000000000010000000000000000) (f:=0x6c000000000000000000000000000000)
    (res 127 (res 121 (res 82 (pos h 0 64 45 18 rfl) (res 86 (res 105 (pos h 0 64 41 22 rfl) (res 104 (res 110 (pos h 0 104 17 6 rfl) (res 68 (pos h 0 68 41 18 rfl) (res 80 (pos h 0 80 41 6 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 66 (res 111 (pos h 0 64 45 2 rfl) (res 77 (pos h 0 64 13 50 rfl) (res 96 (pos h 0 96 13 18 rfl) (res 102 (res 79 (res 76 (res 97 (res 89 (pos h 0 64 25 38 rfl) (res 94 (pos h 0 76 33 18 rfl) (res 113 s2702 (res 78 (res 90 (res 65 (pos h 0 64 1 14 rfl) (res 101 (pos h 0 64 37 26 rfl) (neg h 1 65 36 24 rfl))) (neg h 0 80 33 10 rfl)) (neg h 2 78 16 32 rfl))))) (neg h 0 96 1 26 rfl)) (neg h 0 76 1 34 rfl)) (neg h 0 68 9 2 rfl)) (neg h 0 68 9 34 rfl))))) (neg h 1 66 4 56 rfl)))))) (neg h 0 104 1 18 rfl))) (neg h 1 82 4 40 rfl))) s2724) endbit) rfl
  have s2726 := weaken (e:=0x2000000000010000000000000000) (f:=0x6c000000000000000000000000000000)
    (res 127 (res 121 (res 70 (pos h 0 64 57 6 rfl) (res 66 (res 82 (pos h 0 64 45 18 rfl) (res 86 (res 105 (pos h 0 64 41 22 rfl) (res 104 (res 110 (pos h 0 104 17 6 rfl) (res 114 s2725 (res 118 (res 96 (res 112 (pos h 0 112 9 6 rfl) (res 73 (pos h 0 64 9 54 rfl) (res 113 (res 72 (res 78 (pos h 0 64 49 14 rfl) (res 97 s2702 (res 90 (pos h 0 72 37 18 rfl) (res 94 (res 117 (res 74 (pos h 1 66 20 8 rfl) (res 106 (pos h 0 96 21 10 rfl) (neg h 2 74 16 32 rfl))) (neg h 1 97 20 8 rfl)) (neg h 2 78 16 32 rfl))))) (neg h 0 72 1 50 rfl)) (neg h 0 112 1 10 rfl)))) (neg h 0 96 9 18 rfl)) (neg h 1 114 4 8 rfl)))) (neg h 0 104 1 18 rfl))) (neg h 1 82 4 40 rfl))) (neg h 1 66 4 56 rfl))) s2724) endbit) rfl
  have s2727 := weaken (e:=0x2420001000000010000000000000000) (f:=0x64002000000000000000000000000000)
    (res 127 (res 78 (pos h 0 64 49 14 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 102 (pos h 0 96 25 6 rfl) (res 105 (pos h 0 96 9 22 rfl) (res 110 (pos h 0 96 17 14 rfl) (res 98 (res 97 s2702 (res 94 (res 93 (pos h 0 64 29 34 rfl) (res 101 (res 68 (pos h 0 68 33 26 rfl) (res 77 (res 111 (pos h 0 64 13 34 rfl) (neg h 0 68 41 2 rfl)) (neg h 2 77 16 32 rfl))) (neg h 1 97 4 8 rfl))) (neg h 2 78 16 32 rfl))) (neg h 1 98 4 24 rfl))))))) endbit) rfl
  have s2728 := weaken (e:=0x10000000000000000) (f:=0x6c040000000000000000000000000000)
    (res 127 (res 109 s2726 (res 121 (res 70 (pos h 0 64 57 6 rfl) (res 66 (res 118 (res 112 (pos h 0 112 9 6 rfl) (res 73 (pos h 0 64 9 54 rfl) (res 113 (res 72 (res 115 (pos h 0 64 49 2 rfl) (res 96 s2727 (res 97 (res 110 (res 81 (pos h 0 64 17 46 rfl) (res 89 (pos h 0 72 17 38 rfl) (res 80 (res 117 (res 74 (pos h 0 64 53 10 rfl) (res 90 (pos h 0 80 37 10 rfl) (res 106 (res 85 (pos h 0 64 21 42 rfl) (res 93 (pos h 0 72 21 34 rfl) (neg h 1 81 4 8 rfl))) (neg h 2 74 16 32 rfl)))) (neg h 1 81 36 8 rfl)) (neg h 0 80 1 34 rfl)))) s2702) (neg h 0 96 1 26 rfl)))) (neg h 0 72 1 50 rfl)) (neg h 0 112 1 10 rfl)))) (neg h 1 114 4 8 rfl)) (neg h 1 66 4 56 rfl))) s2724)) endbit) rfl
  have s2729 := weaken (e:=0x10000000000000000) (f:=0x6c000000000000000000000000000000)
    (res 127 (res 121 (res 70 (pos h 0 64 57 6 rfl) (res 109 s2726 (res 114 (res 77 (pos h 0 64 13 50 rfl) (res 98 s2695 (res 93 (res 102 (res 80 (pos h 0 80 13 34 rfl) (res 68 (pos h 0 68 25 34 rfl) (res 96 (pos h 0 96 25 6 rfl) (res 81 (res 111 (res 97 (res 110 (pos h 0 64 17 46 rfl) (res 78 (pos h 0 64 33 14 rfl) (res 94 (pos h 0 64 33 30 rfl) (neg h 2 78 16 32 rfl)))) (neg h 0 96 1 26 rfl)) (neg h 0 68 41 2 rfl)) (neg h 0 80 1 42 rfl))))) (neg h 1 98 4 24 rfl)) (neg h 2 77 16 32 rfl)))) s2728))) s2724) endbit) rfl
  have s2730 := weaken (e:=0x40000000000000000000000000000) (f:=0x6c002000000000000000000000000000)
    (res 127 (res 121 (res 64 s2729 (res 0 (res 6 (pos h 0 0 121 6 rfl) (res 2 (res 98 s2695 (res 13 (pos h 0 0 13 114 rfl) (res 102 (res 89 (res 29 (res 25 (pos h 0 0 25 102 rfl) (res 91 (pos h 0 0 89 2 rfl) (res 38 (pos h 0 0 89 38 rfl) (res 16 (pos h 0 16 13 98 rfl) (res 34 (res 82 (pos h 2 2 80 32 rfl) (neg h 0 16 9 66 rfl)) (neg h 1 34 4 88 rfl)))))) (neg h 2 13 16 96 rfl)) (neg h 0 64 25 34 rfl)) (neg h 1 98 4 24 rfl)))) (neg h 1 2 4 120 rfl))) (ends hn))) s2724) endbit) rfl
  have s2731 := weaken (e:=0) (f:=0x6c002000000000000000000000000000)
    (res 63 topbit (res 127 (res 64 s2729 (res 65 (res 0 (res 62 (pos h 0 0 65 62 rfl) (res 114 s2730 (res 118 (res 73 (res 9 (pos h 0 0 9 118 rfl) (res 54 (pos h 0 0 73 54 rfl) (res 8 (res 50 (res 77 (pos h 0 0 77 50 rfl) (res 93 (res 34 (pos h 0 0 93 34 rfl) (res 42 (pos h 0 8 85 34 rfl) (neg h 1 34 20 8 rfl))) (neg h 2 77 16 32 rfl))) (neg h 1 50 4 72 rfl)) (neg h 0 8 1 54 rfl)))) (neg h 0 64 9 50 rfl)) (neg h 1 114 4 8 rfl)))) (ends hn)) (neg h 0 64 1 58 rfl))) endbit)) rfl
  have s2732 := weaken (e:=0x2000000000000000000000000000) (f:=0x4c04c000000000010000000000000000)
    (res 127 (res 65 (res 118 (res 73 (res 100 (pos h 0 100 9 18 rfl) (res 101 (pos h 1 65 36 8 rfl) (neg h 0 100 1 10 rfl))) (neg h 0 64 9 50 rfl)) (neg h 1 114 4 8 rfl)) (neg h 0 64 1 58 rfl)) endbit) rfl
  have s2733 := weaken (e:=0) (f:=0x6c000000000000000000000000000000)
    (res 63 topbit (res 127 (res 121 (res 64 s2729 (res 65 (res 0 (res 6 (pos h 0 0 121 6 rfl) (res 62 (pos h 0 0 65 62 rfl) (res 2 (res 109 (res 18 (pos h 0 0 109 18 rfl) (res 4 s2721 (res 111 (pos h 0 0 109 2 rfl) (res 22 (res 5 (res 16 (pos h 0 16 105 6 rfl) (res 87 (pos h 0 0 65 22 rfl) (res 17 (res 85 (res 110 (pos h 0 0 17 110 rfl) (res 114 (res 96 (pos h 0 96 13 18 rfl) (res 119 (pos h 0 0 5 114 rfl) (res 97 (res 117 (res 30 (pos h 0 0 97 30 rfl) (res 37 (pos h 2 5 80 32 rfl) (neg h 0 4 33 26 rfl))) (neg h 0 4 113 2 rfl)) (neg h 0 96 1 26 rfl)))) s2732)) (neg h 0 16 69 2 rfl)) (neg h 0 16 1 46 rfl)))) (neg h 0 4 1 58 rfl)) (neg h 1 18 4 104 rfl))))) s2731) (neg h 1 2 4 120 rfl)))) (ends hn)) (neg h 0 64 1 58 rfl))) s2724) endbit)) rfl
  have s2734 := weaken (e:=0x102000001000000000000000000000) (f:=0xc101000000010000000000000000)
    (res 65 (res 105 (res 97 (res 101 (pos h 1 97 4 8 rfl) (res 69 (pos h 1 65 4 40 rfl) (res 100 (res 68 (pos h 2 68 16 32 rfl) (neg h 0 68 1 42 rfl)) (neg h 0 100 1 10 rfl)))) (neg h 0 96 1 14 rfl)) (neg h 0 104 1 6 rfl)) (neg h 0 64 1 46 rfl)) rfl
  have s2735 := weaken (e:=0x4006000000000020000000000000001) (f:=0x20008000000000000000000000002000)
    (res 127 (res 63 topbit (res 17 (pos h 0 0 17 110 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 5 (pos h 0 0 5 122 rfl) (res 62 (pos h 0 0 65 62 rfl) (res 4 (res 12 (res 22 (pos h 0 4 105 18 rfl) (res 21 (pos h 0 4 17 106 rfl) (res 30 (pos h 0 12 97 18 rfl) (res 8 (pos h 1 0 4 8 rfl) (res 26 (res 121 (res 41 (res 9 (res 106 (res 10 (pos h 2 10 16 96 rfl) (res 91 (pos h 0 0 65 26 rfl) (res 89 (pos h 2 9 80 32 rfl) (neg h 0 8 81 2 rfl)))) (neg h 0 8 5 98 rfl)) (neg h 0 8 1 54 rfl)) (neg h 0 8 33 22 rfl)) (neg h 1 17 4 104 rfl)) (neg h 1 18 4 8 rfl)))))) (neg h 0 12 1 50 rfl)) (neg h 0 4 1 58 rfl))))))) endbit) rfl
  have s2736 := weaken (e:=0x6000000000000000000000000001) (f:=0x20000000000000024000000000002020)
    (res 63 topbit (res 127 (res 17 (pos h 0 0 17 110 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 4 (res 12 (res 22 (pos h 0 4 105 18 rfl) (res 21 (pos h 0 4 17 106 rfl) (res 30 (pos h 0 12 97 18 rfl) (res 8 (pos h 1 0 4 8 rfl) (res 26 (res 121 (res 41 (res 9 (res 101 (pos h 0 0 101 26 rfl) (res 89 (pos h 2 9 80 32 rfl) (neg h 1 65 36 24 rfl))) (neg h 0 8 1 54 rfl)) (neg h 0 8 33 22 rfl)) (neg h 1 17 4 104 rfl)) (neg h 1 18 4 8 rfl)))))) (neg h 0 12 1 50 rfl)) (neg h 0 4 1 58 rfl)))) endbit)) rfl
  have s2737 := weaken (e:=0x4002400001000000000000004000010) (f:=0x8000000000010000000000200000)
    (res 63 topbit (res 127 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 10 (pos h 2 10 16 96 rfl) (res 101 (pos h 0 0 101 26 rfl) (res 8 (pos h 0 8 101 18 rfl) (res 61 (res 74 (res 117 (res 66 (pos h 0 0 61 66 rfl) (res 70 (pos h 0 4 57 66 rfl) (res 90 (pos h 2 74 16 32 rfl) (res 94 (pos h 0 84 33 10 rfl) (neg h 1 66 4 24 rfl))))) (neg h 2 5 16 96 rfl)) (neg h 0 64 37 10 rfl)) (neg h 0 8 53 2 rfl)))))) (ends hn)) endbit)) rfl
  have s2738 := weaken (e:=0x6006000001000004000000000000010) (f:=0x40008001000000010000000000000000)
    (res 127 (res 0 (res 17 (pos h 0 0 17 110 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 69 (pos h 0 4 65 58 rfl) (res 21 (pos h 0 4 17 106 rfl) (res 106 (res 26 s2737 (res 118 (res 112 (pos h 0 112 9 6 rfl) (res 93 (pos h 0 84 9 34 rfl) (res 80 (res 89 (pos h 0 80 9 38 rfl) (neg h 1 17 4 72 rfl)) (neg h 2 64 16 32 rfl)))) (neg h 1 18 100 8 rfl))) (neg h 0 64 5 42 rfl)))))) (ends hn)) endbit) rfl
  have s2739 := weaken (e:=0x6042000000000000000000000000000) (f:=0x70008000000000010000000000000000)
    (res 127 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 13 (pos h 0 0 13 114 rfl) (res 104 (pos h 0 104 5 18 rfl) (res 84 (res 96 (pos h 0 96 13 18 rfl) (res 116 (res 110 (res 65 s2735 (res 62 (res 17 (pos h 0 0 17 110 rfl) (res 56 (pos h 0 56 65 6 rfl) (res 4 s2738 (res 102 (res 25 (pos h 0 0 25 102 rfl) (res 117 (res 112 (pos h 0 112 5 10 rfl) (res 100 (pos h 0 100 17 10 rfl) (res 80 (res 32 (res 93 (pos h 0 80 13 34 rfl) (res 45 (pos h 0 32 13 82 rfl) (neg h 2 13 80 32 rfl))) (neg h 1 32 68 24 rfl)) (neg h 2 64 16 32 rfl)))) (neg h 1 17 100 8 rfl))) (neg h 0 4 9 98 rfl))))) s2736)) s2734) (neg h 1 96 20 8 rfl))) (neg h 1 64 20 40 rfl))))) (ends hn)) endbit) rfl
  have s2740 := weaken (e:=0x42000000000000000000000000000) (f:=0x78008000000000010000000000000000)
    (res 127 (res 122 (res 104 (pos h 0 104 5 18 rfl) (res 96 (pos h 0 96 13 18 rfl) (res 116 (res 84 (res 0 (res 110 (res 17 (pos h 0 0 17 110 rfl) (res 121 s2739 (res 106 (res 21 (pos h 0 0 21 106 rfl) (neg h 1 17 4 104 rfl)) (neg h 0 104 17 2 rfl)))) s2734) (ends hn)) (neg h 1 64 20 40 rfl)) (neg h 1 96 20 8 rfl)))) s2733) endbit) rfl
  have s2741 := weaken (e:=0x100000001000000000000000000000) (f:=0x1101000000010000000000000000)
    (res 68 (res 100 (pos h 2 68 16 32 rfl) (neg h 1 96 4 8 rfl)) (neg h 1 64 4 40 rfl)) rfl
  have s2742 := weaken (e:=0x4103010001000000000000000000001) (f:=0x40000000000000000000000000002004)
    (res 63 topbit (res 127 (res 18 (pos h 0 0 109 18 rfl) (res 5 (pos h 0 0 5 122 rfl) (res 118 (pos h 0 100 9 18 rfl) (res 8 (pos h 1 0 100 8 rfl) (res 68 (pos h 2 68 16 32 rfl) (res 26 (res 10 (res 58 (res 101 (pos h 0 0 101 26 rfl) (res 117 (pos h 0 0 117 10 rfl) (res 106 (pos h 2 10 16 96 rfl) (res 69 (pos h 0 0 69 58 rfl) (res 21 (res 98 (res 119 (pos h 0 0 21 98 rfl) (neg h 0 68 1 50 rfl)) (neg h 1 98 20 8 rfl)) (neg h 2 5 16 96 rfl)))))) (neg h 0 8 5 50 rfl)) (neg h 1 2 116 8 rfl)) (neg h 1 18 100 8 rfl))))))) endbit)) rfl
  have s2743 := weaken (e:=0x42000000000000000000000000000) (f:=0x78000000000000010000000000000000)
    (res 127 (res 63 topbit (res 122 (res 104 (pos h 0 104 5 18 rfl) (res 84 (res 0 (res 96 (pos h 0 96 13 18 rfl) (res 13 (pos h 0 0 13 114 rfl) (res 116 (res 111 (res 2 (pos h 0 0 109 2 rfl) (res 108 (res 110 (pos h 0 108 1 2 rfl) (res 100 s2742 (res 88 (res 93 (pos h 0 88 5 34 rfl) (res 45 (res 66 (pos h 0 0 45 66 rfl) (res 32 (pos h 0 32 13 82 rfl) (res 121 (res 56 (res 94 (pos h 0 88 33 6 rfl) (res 62 (pos h 0 56 65 6 rfl) (res 78 (res 33 (pos h 0 0 33 78 rfl) (neg h 0 32 1 30 rfl)) (neg h 2 78 16 32 rfl)))) (neg h 1 32 68 24 rfl)) (neg h 0 64 57 2 rfl)))) (neg h 2 13 80 32 rfl))) (neg h 1 64 36 24 rfl)))) s2741)) s2740) (neg h 1 96 20 8 rfl)))) (ends hn)) (neg h 1 64 20 40 rfl))) s2733)) endbit) rfl
  have s2744 := weaken (e:=0x400a000000000000000000000000001) (f:=0x48040000000000000040000000000000)
    (res 127 (res 18 (pos h 0 0 109 18 rfl) (res 90 (res 2 (pos h 0 0 109 2 rfl) (res 98 (res 74 (res 96 (pos h 0 96 13 2 rfl) (res 106 (pos h 2 74 16 32 rfl) (res 105 (res 22 (pos h 0 0 105 22 rfl) (neg h 1 2 20 104 rfl)) (neg h 0 96 9 18 rfl)))) (neg h 1 2 52 72 rfl)) (neg h 2 2 16 96 rfl))) (neg h 1 18 36 72 rfl))) endbit) rfl
  have s2745 := weaken (e:=0x4000000040000000000000000000000) (f:=0x40000000000000000040000000400004)
    (res 74 (res 106 (pos h 2 74 16 32 rfl) (neg h 1 2 20 104 rfl)) (neg h 1 2 52 72 rfl)) rfl
  have s2746 := weaken (e:=0x200040002000000000000000001) (f:=0x68000000000000000000000000000000)
    (res 127 (res 37 (pos h 0 0 37 90 rfl) (res 54 (pos h 0 0 73 54 rfl) (res 122 (res 22 (pos h 0 0 105 22 rfl) (res 2 (res 75 (pos h 0 0 73 2 rfl) (res 107 (pos h 0 0 105 2 rfl) (res 91 (res 89 (pos h 0 0 89 2 rfl) (res 1 (pos h 0 0 1 90 rfl) (neg h 1 1 36 88 rfl))) (neg h 2 75 16 32 rfl)))) s2745)) s2733))) endbit) rfl
  have s2747 := weaken (e:=0x2000000000000000000000000000) (f:=0x78000000000000010000000000000000)
    (res 127 (res 0 (res 122 (res 104 (pos h 0 104 5 18 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 114 s2743 (res 73 (res 54 (pos h 0 0 73 54 rfl) (res 90 (res 72 (pos h 0 72 37 18 rfl) (res 111 s2744 (res 105 s2746 (res 110 (res 82 (res 70 (res 96 (res 78 (res 57 (pos h 0 0 57 70 rfl) (res 101 (pos h 0 96 5 26 rfl) (res 113 (pos h 0 96 17 14 rfl) (res 49 (pos h 0 0 49 78 rfl) (res 33 (res 117 (res 115 (pos h 0 0 33 82 rfl) (res 112 (pos h 0 112 5 10 rfl) (neg h 0 112 1 2 rfl))) (neg h 1 49 68 8 rfl)) (neg h 1 33 68 24 rfl)))))) (neg h 0 72 33 6 rfl)) (neg h 0 96 9 18 rfl)) (neg h 0 64 41 6 rfl)) (neg h 0 64 41 18 rfl)) (neg h 0 104 1 6 rfl))))) (neg h 1 18 36 72 rfl))) (neg h 0 64 9 50 rfl))))) s2733) (ends hn)) endbit) rfl
  have s2748 := weaken (e:=0x200000007) (f:=0x80000000800000000000000000000)
    (res 35 (pos h 0 0 33 2 rfl) (res 3 (pos h 0 0 1 2 rfl) (neg h 2 3 80 32 rfl))) rfl
  have s2749 := weaken (e:=0x4000000000200000003) (f:=0x8000000080000000000000000000000)
    (res 75 (pos h 0 0 1 74 rfl) (res 107 (pos h 0 0 33 74 rfl) (neg h 2 75 16 32 rfl))) rfl
  have s2750 := weaken (e:=0x40000000000000000000000) (f:=0x8002200000000010000000000000020)
    (res 127 (res 0 (res 37 (pos h 0 0 37 90 rfl) (res 1 (res 33 (res 91 (pos h 0 0 1 90 rfl) (res 74 s2749 (res 113 (res 81 (pos h 2 1 80 32 rfl) (neg h 0 64 17 10 rfl)) (neg h 0 64 49 10 rfl)))) (neg h 1 33 4 72 rfl)) (neg h 1 1 4 104 rfl))) (ends hn)) endbit) rfl
  have s2751 := weaken (e:=0x40000000000000000000000) (f:=0x68002000000000010000000000000000)
    (res 127 (res 122 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 105 (res 22 (pos h 0 0 105 22 rfl) (res 73 s2746 (res 114 (res 1 (res 98 s2695 (res 107 (res 2 (pos h 0 0 105 2 rfl) (res 106 (pos h 0 0 1 106 rfl) (neg h 1 2 20 104 rfl))) (neg h 0 64 9 34 rfl))) (neg h 1 1 36 72 rfl)) (neg h 0 64 9 50 rfl)))) s2750))) (ends hn)) s2733) endbit) rfl
  have s2752 := weaken (e:=0x40000000000000) (f:=0x68002000000000010000000000000000)
    (res 127 (res 63 topbit (res 0 (res 90 s2751 (res 97 (res 30 (pos h 0 0 97 30 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 73 (pos h 0 0 73 54 rfl) (res 114 (res 98 s2695 (res 13 (pos h 0 0 13 114 rfl) (res 89 (res 107 (res 29 (res 38 (pos h 0 0 89 38 rfl) (res 16 (pos h 0 16 73 38 rfl) (res 24 (pos h 0 24 5 98 rfl) (res 2 (res 49 (res 57 (res 105 (pos h 0 0 105 2 rfl) (res 51 (pos h 0 0 49 2 rfl) (res 59 (pos h 0 0 57 2 rfl) (res 1 (res 55 (pos h 0 0 1 54 rfl) (neg h 1 51 4 8 rfl)) (neg h 1 1 4 104 rfl))))) (neg h 0 24 33 6 rfl)) (neg h 0 16 33 14 rfl)) (neg h 1 2 36 88 rfl))))) (neg h 2 13 16 96 rfl)) (neg h 0 64 9 34 rfl)) (neg h 0 64 25 34 rfl)))) (neg h 0 64 9 50 rfl)))) s2733)) (neg h 0 64 33 26 rfl))) (ends hn))) endbit) rfl
  have s2753 := weaken (e:=0x4000000000001000000000000000001) (f:=0x60002000000000000040000000000000)
    (res 127 (res 77 (pos h 0 72 5 50 rfl) (res 93 (res 34 (pos h 0 0 93 34 rfl) (res 106 (pos h 0 72 21 34 rfl) (neg h 1 34 20 72 rfl))) (neg h 2 77 16 32 rfl))) endbit) rfl
  have s2754 := weaken (e:=0x200000000000000000000000001) (f:=0x48000400000001000000000000000000)
    (res 127 (res 22 (pos h 0 0 105 22 rfl) (res 2 (res 89 (res 107 (pos h 0 0 105 2 rfl) (res 91 (pos h 0 0 89 2 rfl) (res 75 (res 73 (pos h 0 0 73 2 rfl) (neg h 0 72 1 34 rfl)) (neg h 2 75 16 32 rfl)))) (neg h 0 72 17 34 rfl)) (neg h 1 2 20 104 rfl))) endbit) rfl
  have s2755 := weaken (e:=0x2000000000000040005) (f:=0x8000800000000000000000000000000)
    (res 91 (pos h 0 0 73 18 rfl) (res 75 (pos h 0 0 73 2 rfl) (neg h 2 75 16 32 rfl))) rfl
  have s2756 := weaken (e:=0x200000000000000000000040004) (f:=0x28002000000000010000000000000000)
    (res 0 (res 107 (pos h 0 0 105 2 rfl) (res 73 s2755 (res 114 (res 98 s2695 (neg h 0 64 9 34 rfl)) (neg h 0 64 9 50 rfl)))) (ends hn)) rfl
  have s2757 := weaken (e:=0) (f:=0x78000000000000010000000000000000)
    (res 127 (res 122 (res 0 (res 109 s2747 (res 90 s2751 (res 97 (res 30 (pos h 0 0 97 30 rfl) (res 54 s2752 (res 18 (res 72 s2753 (res 105 (res 22 (pos h 0 0 105 22 rfl) (res 106 (res 2 s2756 (res 10 (res 38 (res 117 (pos h 0 0 117 10 rfl) (res 26 (pos h 2 10 16 96 rfl) (res 89 (pos h 0 0 89 38 rfl) (res 6 (res 102 (res 98 (res 121 (pos h 0 0 121 6 rfl) (res 110 (pos h 1 98 4 8 rfl) (res 113 s2702 (neg h 1 113 4 8 rfl)))) (neg h 0 64 25 34 rfl)) (neg h 1 2 100 24 rfl)) (neg h 1 2 4 24 rfl))))) (neg h 1 2 36 88 rfl)) (neg h 1 2 20 8 rfl))) s2754)) (neg h 0 72 33 18 rfl))) (neg h 1 18 36 72 rfl)))) (neg h 0 64 33 26 rfl)))) (ends hn)) s2733) endbit) rfl
  have s2758 := weaken (e:=0x10000000000000001) (f:=0x60000000040000000040000000200024)
    (res 127 (res 63 topbit (res 38 (res 74 (res 89 (pos h 0 0 89 38 rfl) (res 117 (pos h 0 64 53 10 rfl) (res 53 (pos h 0 0 53 74 rfl) (res 17 (res 101 (res 81 (res 110 (pos h 0 0 17 110 rfl) (res 55 (pos h 0 0 17 38 rfl) (res 111 (pos h 0 64 37 10 rfl) (res 46 (pos h 0 0 81 46 rfl) (res 4 (res 52 (res 20 (res 36 (pos h 2 4 16 32 rfl) (neg h 0 36 17 10 rfl)) (neg h 0 20 1 34 rfl)) (neg h 0 52 1 2 rfl)) (neg h 0 4 1 106 rfl)))))) (neg h 1 81 36 8 rfl)) (neg h 2 5 16 96 rfl)) (neg h 1 17 36 72 rfl))))) (neg h 1 2 52 72 rfl)) (neg h 1 2 36 88 rfl))) endbit) rfl
  have s2759 := weaken (e:=0x40005) (f:=0x20200000022000000800000100000020)
    (res 127 (res 63 topbit (res 81 (res 37 (res 46 (pos h 0 0 81 46 rfl) (res 55 (pos h 0 0 37 18 rfl) (res 49 (res 51 (pos h 0 0 49 2 rfl) (neg h 1 51 4 8 rfl)) (neg h 0 32 17 14 rfl)))) (neg h 2 5 80 32 rfl)) (neg h 1 81 36 8 rfl))) endbit) rfl
  have s2760 := weaken (e:=0x8200000000000000004000040005) (f:=0x20000000022000200040000000000020)
    (res 63 topbit (res 127 (res 109 (pos h 0 0 109 18 rfl) (res 32 (pos h 0 32 73 6 rfl) (res 41 (res 59 (pos h 0 0 41 18 rfl) (res 117 (res 119 (pos h 0 0 117 2 rfl) (res 4 (res 93 (pos h 0 4 89 34 rfl) (res 77 (pos h 0 4 73 34 rfl) (neg h 2 77 16 32 rfl))) (neg h 0 4 65 50 rfl))) s2759)) (neg h 0 32 9 22 rfl)))) endbit)) rfl
  have s2761 := weaken (e:=0x200000000000000004000040005) (f:=0x20000000022003200040000000000020)
    (res 127 (res 109 (pos h 0 0 109 18 rfl) (res 111 s2760 (res 74 (res 110 (pos h 1 2 36 72 rfl) (neg h 0 72 1 38 rfl)) (neg h 0 72 37 2 rfl)))) endbit) rfl
  have s2762 := weaken (e:=0x200000000010000000000000001) (f:=0x68000000040000000040000000000000)
    (res 127 (res 22 (pos h 0 0 105 22 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 18 (res 109 (pos h 0 0 109 18 rfl) (res 72 s2753 (res 106 (res 85 (pos h 0 64 21 42 rfl) (res 21 (pos h 0 0 21 106 rfl) (res 2 (res 107 (pos h 0 0 105 2 rfl) (res 73 s2755 (res 91 (res 89 (pos h 0 0 89 2 rfl) (res 38 s2761 (res 6 (res 111 (pos h 0 0 105 6 rfl) (res 110 (pos h 1 2 4 104 rfl) (neg h 0 72 1 38 rfl))) (neg h 2 6 16 32 rfl)))) (neg h 0 72 1 18 rfl)))) s2758))) s2754))) (neg h 1 18 36 72 rfl)))) s2733)) endbit) rfl
  have s2763 := weaken (e:=0x4000000000000010000000000040005) (f:=0x20008000022000000800000100000000)
    (res 127 (res 5 (pos h 0 0 5 122 rfl) (res 109 (pos h 0 0 109 18 rfl) (res 117 (res 34 (res 74 (pos h 0 64 53 10 rfl) (res 93 (pos h 0 0 93 34 rfl) (res 72 (res 77 (pos h 0 72 5 50 rfl) (neg h 2 77 16 32 rfl)) (neg h 0 72 37 2 rfl)))) (neg h 0 32 77 2 rfl)) s2759))) endbit) rfl
  have s2764 := weaken (e:=0x400000010000000000000005) (f:=0x20000000020000000000004100000000)
    (res 63 topbit (res 127 (res 97 (pos h 0 64 33 30 rfl) (res 33 (pos h 0 0 33 94 rfl) (res 103 (res 62 (res 101 (pos h 0 0 101 2 rfl) (res 65 (pos h 0 0 65 62 rfl) (neg h 1 65 36 24 rfl))) (neg h 0 32 1 30 rfl)) (neg h 0 32 65 6 rfl)))) endbit)) rfl
  have s2765 := weaken (e:=0x4000000000000010000000000000005) (f:=0x20000000062000000000004100400000)
    (res 127 (res 63 topbit (res 57 (res 59 (pos h 0 0 57 2 rfl) (res 70 (pos h 0 0 57 70 rfl) (res 94 s2764 (res 18 (res 66 (res 111 (res 61 (pos h 0 0 61 66 rfl) (res 45 (pos h 0 0 45 66 rfl) (res 34 (res 50 (pos h 2 2 16 32 rfl) (neg h 0 32 13 18 rfl)) (neg h 0 32 29 2 rfl)))) s2763) (neg h 1 66 4 24 rfl)) (neg h 1 18 4 72 rfl))))) (neg h 0 32 25 6 rfl))) endbit) rfl
  have s2766 := weaken (e:=0x40004000000010) (f:=0x20002000000000000000000000000000)
    (res 127 (res 77 (pos h 0 4 73 50 rfl) (res 93 (pos h 0 4 89 34 rfl) (neg h 2 77 16 32 rfl))) endbit) rfl
  have s2767 := weaken (e:=0x40004000000001) (f:=0x20002000020000200000000000000020)
    (res 63 topbit (res 127 (res 73 (pos h 0 0 73 54 rfl) (res 4 s2766 (res 62 (res 65 (pos h 0 0 65 62 rfl) (res 101 (res 117 (res 93 (res 36 (pos h 0 36 65 26 rfl) (res 52 (pos h 0 52 65 10 rfl) (res 20 (pos h 0 20 73 34 rfl) (neg h 2 4 16 32 rfl)))) (neg h 1 65 4 24 rfl)) (neg h 1 65 52 8 rfl)) (neg h 1 65 36 8 rfl))) (neg h 0 4 1 58 rfl)))) endbit)) rfl
  have s2768 := weaken (e:=0x600000000000000000000000005) (f:=0x78000000060000000000000000000000)
    (res 127 (res 63 topbit (res 64 (res 85 (pos h 0 64 21 42 rfl) (res 54 (res 32 (pos h 0 32 73 22 rfl) (res 22 (pos h 0 0 105 22 rfl) (res 86 (pos h 0 64 41 22 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 38 (res 109 (res 104 (pos h 0 104 5 18 rfl) (res 82 (pos h 0 64 45 18 rfl) (res 111 (pos h 0 0 109 2 rfl) (res 52 (res 118 (res 94 (res 61 (pos h 0 52 9 66 rfl) (res 96 (pos h 0 96 9 22 rfl) (res 97 (pos h 0 64 33 30 rfl) (res 34 (res 110 (pos h 1 34 4 72 rfl) (neg h 0 96 1 14 rfl)) (neg h 0 32 29 2 rfl))))) (neg h 1 82 4 8 rfl)) (neg h 1 82 36 8 rfl)) (neg h 1 32 20 72 rfl))))) s2767) s2765))) s2733)))) s2762)) s2757)) endbit) rfl
  have s2769 := weaken (e:=0x200020000000040000000000005) (f:=0x48000000040000000000000000000000)
    (res 127 (res 73 (pos h 0 0 73 54 rfl) (res 16 (pos h 0 16 73 38 rfl) (res 91 (pos h 0 0 89 2 rfl) (res 49 (res 17 (res 72 (res 78 (pos h 0 0 49 78 rfl) (res 110 (pos h 0 0 17 110 rfl) (res 94 (pos h 0 72 33 22 rfl) (neg h 2 78 16 32 rfl)))) (neg h 0 72 1 18 rfl)) (neg h 0 16 1 74 rfl)) (neg h 0 16 33 74 rfl))))) endbit) rfl
  have s2770 := weaken (e:=0x200000000000000000000000005) (f:=0x78000000040000000000000000000000)
    (res 127 (res 64 (res 54 (res 32 (pos h 0 32 73 22 rfl) (res 73 (pos h 0 0 73 54 rfl) (res 86 (pos h 0 64 41 22 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 107 (pos h 0 0 105 2 rfl) (res 89 s2769 (res 106 s2768 (res 72 (res 66 (res 33 (res 49 (res 77 (pos h 0 72 5 50 rfl) (res 94 (pos h 0 72 33 22 rfl) (res 115 (pos h 0 0 49 66 rfl) (res 1 (res 82 (res 83 (pos h 0 0 1 82 rfl) s2748) (neg h 1 82 4 8 rfl)) (neg h 1 1 4 72 rfl))))) (neg h 0 32 17 74 rfl)) (neg h 0 32 1 74 rfl)) (neg h 1 66 20 40 rfl)) (neg h 0 72 17 34 rfl)))))) s2733)))) s2762) s2757) endbit) rfl
  have s2771 := weaken (e:=0x200000000000000000000000001) (f:=0x78000000040000000000000000000000)
    (res 127 (res 63 topbit (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 86 (pos h 0 64 41 22 rfl) (res 54 (res 32 (pos h 0 32 73 22 rfl) (res 2 s2770 (res 38 (res 89 (pos h 0 0 89 38 rfl) (res 109 (res 104 (pos h 0 104 5 18 rfl) (res 82 (pos h 0 64 45 18 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 52 (res 118 (res 94 (res 58 (res 61 (pos h 0 52 9 66 rfl) (res 33 (pos h 0 0 33 94 rfl) (res 34 (res 62 (pos h 1 34 4 24 rfl) (neg h 0 32 1 30 rfl)) (neg h 0 32 29 2 rfl)))) (neg h 1 18 68 40 rfl)) (neg h 1 82 4 8 rfl)) (neg h 1 82 36 8 rfl)) (neg h 1 32 20 72 rfl))))) s2767)) (neg h 1 2 36 88 rfl)))) s2762))) s2757)) s2733)) endbit) rfl
  have s2772 := weaken (e:=0x40004000000001) (f:=0x20000200040000204000000000000020)
    (res 63 topbit (res 127 (res 4 (res 73 (pos h 0 0 73 54 rfl) (res 89 (pos h 0 0 89 38 rfl) (res 109 (res 121 (res 18 (pos h 0 0 109 18 rfl) (res 22 (pos h 0 4 105 18 rfl) (res 32 (pos h 0 32 89 6 rfl) (res 94 (res 33 (pos h 0 0 33 94 rfl) (neg h 0 32 1 30 rfl)) (neg h 1 18 4 72 rfl))))) (neg h 2 73 16 32 rfl)) s2767))) (neg h 0 4 1 58 rfl)) endbit)) rfl
  have s2773 := weaken (e:=0x4000000000000000040000000000001) (f:=0x60000200040020200000000000000000)
    (res 127 (res 63 topbit (res 5 (pos h 0 0 5 122 rfl) (res 73 (pos h 0 0 73 54 rfl) (res 1 (res 65 (res 55 (pos h 0 0 1 54 rfl) (res 62 (pos h 0 0 65 62 rfl) (res 4 (res 38 s2772 (res 2 (res 3 (pos h 0 0 1 2 rfl) (res 11 (res 9 (pos h 0 0 9 2 rfl) (res 8 (res 13 (pos h 0 8 5 114 rfl) (res 12 (pos h 1 0 4 8 rfl) (neg h 0 12 1 50 rfl))) (neg h 0 8 1 54 rfl))) (neg h 1 3 52 8 rfl))) (neg h 1 2 36 88 rfl))) (neg h 0 4 1 58 rfl)))) (neg h 1 65 4 8 rfl)) (neg h 1 1 4 72 rfl))))) endbit) rfl
  have s2774 := weaken (e:=1) (f:=0x78000000040000000000000000000000)
    (res 127 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 105 s2771 (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 54 s2773 (res 18 (res 109 (pos h 0 0 109 18 rfl) s2753) (neg h 1 18 36 72 rfl)))) (neg h 0 72 33 18 rfl)))) s2757) s2733) endbit) rfl
  have s2775 := weaken (e:=0x4000000040001000000000000000001) (f:=0x60000000000000000040000000000000)
    (res 127 (res 109 (pos h 0 72 37 18 rfl) s2753) endbit) rfl
  have s2776 := weaken (e:=0x40000010000000000000001) (f:=0x48002200000001000000000000000020)
    (res 127 (res 37 (pos h 0 0 37 90 rfl) (res 101 (pos h 0 64 37 26 rfl) (res 97 (res 1 (res 33 (res 94 (pos h 0 64 33 30 rfl) (res 91 (pos h 0 0 1 90 rfl) (res 74 s2749 (res 111 (res 78 (pos h 0 0 33 78 rfl) (res 110 (pos h 0 0 1 110 rfl) (neg h 2 78 16 32 rfl))) (neg h 0 72 37 2 rfl))))) (neg h 1 33 4 72 rfl)) (neg h 1 1 4 104 rfl)) (neg h 1 97 4 8 rfl)))) endbit) rfl
  have s2777 := weaken (e:=0x2000000000000000000200000003) (f:=0x48000300080001000040000000000000)
    (res 127 (res 74 s2749 (res 2 (res 121 (res 89 (res 111 (pos h 0 0 109 2 rfl) (res 6 (pos h 0 0 121 6 rfl) (res 38 (pos h 0 0 89 38 rfl) (res 110 (res 22 (res 17 (pos h 0 0 17 110 rfl) (res 55 (pos h 0 0 33 22 rfl) (res 16 (pos h 0 16 105 6 rfl) (neg h 0 16 1 38 rfl)))) (neg h 2 6 16 32 rfl)) (neg h 0 104 1 6 rfl))))) (neg h 0 72 17 2 rfl)) (neg h 0 72 49 2 rfl)) (neg h 1 2 52 72 rfl))) endbit) rfl
  have s2778 := weaken (e:=0x4000000040000000000000000000001) (f:=0x60000220000000000040000200040000)
    (res 127 (res 63 topbit (res 53 (res 57 (res 48 (pos h 0 48 5 74 rfl) (res 74 (pos h 0 0 53 74 rfl) (res 16 (pos h 0 16 37 74 rfl) (res 2 (res 61 (res 55 (pos h 0 0 53 2 rfl) (res 49 (pos h 1 49 4 8 rfl) (neg h 0 48 1 6 rfl))) (neg h 0 16 45 2 rfl)) (neg h 1 2 52 72 rfl))))) (neg h 1 33 68 24 rfl)) (neg h 1 33 20 72 rfl))) endbit) rfl
  have s2779 := weaken (e:=0x2000040000000000000200000003) (f:=0x48000300000001000040000000000000)
    (res 91 (pos h 0 0 1 90 rfl) s2777) rfl
  have s2780 := weaken (e:=0x40000010000000000000001) (f:=0x68000200000000000040000000000000)
    (res 127 (res 122 (res 72 s2775 (res 37 (pos h 0 0 37 90 rfl) (res 101 (pos h 0 64 37 26 rfl) (res 5 (pos h 0 0 5 122 rfl) (res 109 (res 104 (pos h 0 104 5 18 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 33 (res 1 s2779 (res 121 (res 89 (res 6 (pos h 0 0 121 6 rfl) (res 38 (pos h 0 0 89 38 rfl) (res 22 (res 4 (pos h 0 4 105 18 rfl) (res 55 (pos h 0 0 33 22 rfl) (neg h 0 4 1 50 rfl))) (neg h 2 6 16 32 rfl)))) (neg h 1 1 36 88 rfl)) (neg h 1 1 4 120 rfl))) s2778))) s2776))))) s2733) endbit) rfl
  have s2781 := weaken (e:=0x40000010000000000000001) (f:=0x68000000000000000040000000000000)
    (res 127 (res 37 (pos h 0 0 37 90 rfl) (res 101 (pos h 0 64 37 26 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 72 s2775 (res 105 (res 106 (res 86 (pos h 0 64 41 22 rfl) (res 22 (pos h 0 0 105 22 rfl) (res 85 (pos h 0 64 21 42 rfl) (res 21 (pos h 0 0 21 106 rfl) (res 2 (res 117 (res 53 (res 55 (pos h 0 0 53 2 rfl) (res 80 (pos h 0 80 37 10 rfl) (res 119 (pos h 0 0 117 2 rfl) (res 32 (pos h 0 32 21 74 rfl) (res 36 (res 113 (res 97 (res 110 (pos h 0 36 17 74 rfl) s2702) (neg h 0 32 65 22 rfl)) (neg h 0 80 33 6 rfl)) (neg h 0 36 1 18 rfl)))))) (neg h 2 5 16 32 rfl)) (neg h 2 69 16 32 rfl)) s2745))))) s2754) s2780)))) s2733))) endbit) rfl
  have s2782 := weaken (e:=0x40000000000001) (f:=0x80002100410020)
    (res 127 (res 63 topbit (res 58 (res 73 (pos h 0 0 73 54 rfl) (res 50 (res 49 (res 77 (pos h 0 0 77 50 rfl) (res 62 (pos h 1 50 4 8 rfl) (res 1 (res 17 (res 33 (pos h 2 1 16 32 rfl) (neg h 0 32 1 30 rfl)) (neg h 0 16 1 46 rfl)) (neg h 1 1 4 72 rfl)))) (neg h 0 16 33 6 rfl)) (neg h 0 32 5 18 rfl))) (neg h 0 32 5 26 rfl))) endbit) rfl
  have s2783 := weaken (e:=0x4000200040000000040000000000001) (f:=0x58000000000001000000000000000000)
    (res 127 (res 73 (pos h 0 0 73 54 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 5 (pos h 0 0 5 122 rfl) (res 22 (pos h 0 0 105 22 rfl) (res 32 (pos h 0 32 73 22 rfl) (res 106 (res 21 (pos h 0 0 21 106 rfl) (res 53 (res 16 (pos h 0 16 37 74 rfl) (res 55 (res 1 (pos h 0 0 1 54 rfl) (res 52 (pos h 0 52 1 2 rfl) (res 109 (res 104 (pos h 0 104 5 18 rfl) (neg h 1 32 20 72 rfl)) (neg h 1 1 36 72 rfl)))) s2782)) (neg h 2 5 16 32 rfl))) s2754)))))) endbit) rfl
  have s2784 := weaken (e:=1) (f:=0x78000000000001000000000000000000)
    (res 63 topbit (res 127 (res 64 (res 90 (res 54 (res 73 (pos h 0 0 73 54 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 105 s2783 (res 109 (res 36 (pos h 0 36 73 18 rfl) (res 62 (res 65 (pos h 0 0 65 62 rfl) (res 117 (res 85 (res 77 (res 52 (pos h 0 52 65 10 rfl) (res 20 (pos h 0 20 65 42 rfl) (res 4 (pos h 0 4 73 50 rfl) (neg h 2 4 16 32 rfl)))) (neg h 1 65 4 8 rfl)) (neg h 1 65 20 40 rfl)) (neg h 1 65 52 8 rfl))) (neg h 0 36 1 26 rfl))) s2776)))) s2733))) s2781) s2774) s2757) endbit)) rfl
  have s2785 := weaken (e:=1) (f:=0x78000000000000000000000000000000)
    (res 63 topbit (res 127 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 5 (pos h 0 0 5 122 rfl) (res 90 (res 54 (res 73 (pos h 0 0 73 54 rfl) (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 109 (pos h 0 72 37 18 rfl) (res 65 (res 93 (res 62 (pos h 0 0 65 62 rfl) (res 34 (pos h 0 0 93 34 rfl) (res 20 (pos h 0 20 73 34 rfl) (res 106 (pos h 0 72 21 34 rfl) (res 4 (res 21 (res 110 (pos h 0 4 17 106 rfl) (res 38 s2766 (neg h 1 34 4 72 rfl))) (neg h 0 20 1 42 rfl)) (neg h 0 4 1 58 rfl)))))) (neg h 2 77 16 32 rfl)) (neg h 1 65 4 8 rfl)))) s2784)) s2781) s2774))) s2757) s2733) endbit)) rfl
  have s2786 := weaken (e:=0x40001030040000000000010) (f:=0x20000000000002000000000000000021)
    (res 127 (res 77 (pos h 0 4 73 50 rfl) (res 109 (pos h 0 72 37 18 rfl) (res 93 (res 38 s2766 (res 98 (pos h 0 64 29 34 rfl) (res 106 (pos h 0 72 21 34 rfl) (res 111 (res 103 (res 110 (pos h 0 64 1 46 rfl) (res 102 (pos h 0 64 1 38 rfl) (neg h 1 98 4 8 rfl))) (neg h 0 0 5 98 rfl)) (neg h 0 0 73 38 rfl))))) (neg h 2 77 16 32 rfl)))) endbit) rfl
  have s2787 := weaken (e:=0x4000000040000010044000000000000) (f:=0x20002000000002000000000000000021)
    (res 127 (res 63 topbit (res 58 (res 62 (pos h 1 50 4 8 rfl) (res 4 (res 69 (pos h 0 64 5 58 rfl) (res 77 (pos h 0 4 73 50 rfl) (res 65 (res 72 s2786 (res 91 (pos h 0 64 1 26 rfl) (res 93 (res 38 s2766 (res 98 (pos h 0 64 29 34 rfl) (res 20 (pos h 0 20 73 34 rfl) (res 16 (pos h 0 16 77 34 rfl) (res 111 (res 103 (res 21 (res 17 (res 110 (pos h 0 64 1 46 rfl) (res 102 (pos h 0 64 1 38 rfl) (res 89 (pos h 1 17 4 72 rfl) (res 106 (res 74 (pos h 2 74 16 32 rfl) (neg h 0 72 17 2 rfl)) (neg h 1 98 4 8 rfl))))) (neg h 0 16 1 46 rfl)) (neg h 0 20 1 42 rfl)) (neg h 0 0 5 98 rfl)) (neg h 0 0 73 38 rfl)))))) (neg h 2 77 16 32 rfl)))) (neg h 1 65 4 8 rfl)))) (neg h 0 4 1 58 rfl))) (neg h 0 0 5 58 rfl))) endbit) rfl
  have s2788 := weaken (e:=0x4000000040000010040000000000000) (f:=0x38000000000002000000000000000021)
    (res 127 (res 63 topbit (res 58 (res 69 (pos h 0 64 5 58 rfl) (res 50 (res 62 (pos h 1 50 4 8 rfl) (res 1 (res 4 (res 77 (pos h 0 4 73 50 rfl) (res 65 (res 91 (pos h 0 64 1 26 rfl) (res 109 (res 104 (pos h 0 104 5 18 rfl) (res 82 (pos h 0 64 45 18 rfl) (res 36 (pos h 0 36 73 18 rfl) (res 40 (pos h 0 40 69 18 rfl) (res 32 (pos h 0 32 77 18 rfl) (res 22 (pos h 0 4 105 18 rfl) (res 20 (res 9 (res 37 (res 116 (res 33 (res 95 (res 93 (pos h 0 20 73 34 rfl) (res 45 (pos h 1 1 36 8 rfl) (res 100 (pos h 2 4 16 96 rfl) (res 105 (pos h 1 33 4 72 rfl) (res 13 (res 56 (res 24 (res 8 (pos h 0 8 5 82 rfl) (res 61 (pos h 0 56 5 66 rfl) (res 29 (pos h 0 24 5 98 rfl) (res 26 (res 42 (res 10 (pos h 2 10 16 32 rfl) (neg h 0 8 53 2 rfl)) (neg h 0 8 21 34 rfl)) (neg h 0 8 97 18 rfl))))) (neg h 1 0 100 24 rfl)) (neg h 1 32 68 24 rfl)) (neg h 2 13 80 32 rfl)))))) (neg h 0 0 73 22 rfl)) (neg h 0 32 1 30 rfl)) (neg h 1 32 84 8 rfl)) (neg h 0 36 1 26 rfl)) (neg h 0 0 9 82 rfl)) (neg h 1 0 20 104 rfl)))))))) s2787)) (neg h 1 65 4 8 rfl))) (neg h 0 4 1 58 rfl)) (neg h 0 0 1 62 rfl))) (neg h 0 0 73 50 rfl))) (neg h 0 0 5 58 rfl))) endbit) rfl
  have s2789 := weaken (e:=0x2000000002000000000000000000) (f:=0x4000001000000001)
    (res 63 topbit (res 1 (res 37 (pos h 1 1 36 72 rfl) (neg h 0 36 1 26 rfl)) (neg h 0 0 1 62 rfl))) rfl
  have s2790 := weaken (e:=0x2000000002000000000000000000) (f:=0x1000000001)
    (res 127 (res 62 (res 8 (pos h 0 8 65 54 rfl) (res 44 (pos h 0 44 65 18 rfl) (neg h 1 0 36 8 rfl))) s2789) endbit) rfl
  have s2791 := weaken (e:=0x2000000002000040000000000000) (f:=1)
    (res 127 (res 36 (pos h 0 36 73 18 rfl) s2790) endbit) rfl
  have s2792 := weaken (e:=0x20000040000000000000) (f:=33)
    (res 63 topbit (res 127 (res 58 (res 4 (pos h 0 4 73 50 rfl) (res 8 (pos h 0 8 69 50 rfl) (res 62 (res 12 (pos h 0 12 65 50 rfl) (neg h 1 0 4 8 rfl)) (neg h 0 4 1 58 rfl)))) (neg h 0 0 5 58 rfl)) endbit)) rfl
  have s2793 := weaken (e:=0x40000000040000000000000) (f:=0x78000000000000000000000000000020)
    (res 63 topbit (res 127 (res 64 (res 101 (pos h 0 64 37 26 rfl) (res 0 s2785 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 58 (res 73 (res 118 (pos h 0 64 9 54 rfl) (res 109 s2791 (res 77 s2792 (res 93 (res 98 (pos h 0 64 29 34 rfl) (res 24 (pos h 0 24 69 34 rfl) (res 106 (res 100 (res 85 (pos h 0 64 21 42 rfl) (res 72 (pos h 0 72 21 34 rfl) (res 117 (res 52 (res 112 (pos h 0 112 5 10 rfl) (res 119 (pos h 0 52 65 2 rfl) (res 96 (pos h 0 96 21 10 rfl) (res 110 (pos h 0 100 17 10 rfl) (res 113 (res 97 s2702 (neg h 0 96 1 22 rfl)) (neg h 0 112 1 6 rfl)))))) (neg h 1 0 52 72 rfl)) (neg h 2 69 16 32 rfl)))) (neg h 1 0 100 24 rfl)) (neg h 1 98 20 8 rfl)))) (neg h 2 77 16 32 rfl))))) s2788) (neg h 0 0 5 58 rfl))) s2733))) s2757) endbit)) rfl
  have s2794 := weaken (e:=0x4000010200000010040000000000000) (f:=0x50400020000000000000000000000001)
    (res 127 (res 98 (pos h 0 64 29 34 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 106 (res 85 (pos h 0 64 21 42 rfl) (res 72 (pos h 0 72 21 34 rfl) (res 117 (res 52 (res 112 (pos h 0 112 5 10 rfl) (res 119 (pos h 0 52 65 2 rfl) (res 96 (pos h 0 96 21 10 rfl) (res 110 (pos h 0 100 17 10 rfl) (res 113 (res 97 s2702 (neg h 0 96 1 22 rfl)) (neg h 0 112 1 6 rfl)))))) (neg h 1 0 52 72 rfl)) (neg h 2 69 16 32 rfl)))) (neg h 1 98 20 8 rfl)))) endbit) rfl
  have s2795 := weaken (e:=0x4000000200000010440000000000020) (f:=0x58000020000000000000000000000001)
    (res 127 (res 63 topbit (res 98 (pos h 0 64 29 34 rfl) (res 25 (res 88 (pos h 0 88 5 34 rfl) (res 36 (res 24 (pos h 0 24 69 34 rfl) (res 100 (res 118 (res 73 (pos h 0 64 9 54 rfl) (res 45 (pos h 0 36 9 82 rfl) (res 84 (pos h 0 84 9 34 rfl) (res 16 (pos h 0 16 9 102 rfl) (res 50 (res 18 (res 56 (res 62 (pos h 1 50 4 8 rfl) (res 61 (pos h 0 56 5 66 rfl) (res 1 (res 2 (res 89 (pos h 1 1 4 88 rfl) (res 34 (pos h 2 2 16 32 rfl) (neg h 0 0 89 34 rfl))) (neg h 0 0 61 2 rfl)) (neg h 0 0 1 62 rfl)))) (neg h 1 16 68 40 rfl)) (neg h 0 0 45 18 rfl)) (neg h 0 0 73 50 rfl)))))) s2794) (neg h 1 0 100 24 rfl))) (neg h 1 0 36 88 rfl))) (neg h 0 0 25 98 rfl)))) endbit) rfl
  have s2796 := weaken (e:=0x4000000200000000000000002000000) (f:=0x28002000000002000400000000000001)
    (res 63 topbit (res 127 (res 50 (res 8 (res 16 (pos h 0 16 77 34 rfl) (res 13 (pos h 0 8 5 114 rfl) (res 21 (res 29 (res 106 (pos h 0 8 21 98 rfl) (res 17 (pos h 1 17 4 8 rfl) (neg h 0 0 17 106 rfl))) (neg h 2 13 16 96 rfl)) (neg h 0 16 5 42 rfl)))) (neg h 0 8 65 50 rfl)) (neg h 0 0 73 50 rfl)) endbit)) rfl
  have s2797 := weaken (e:=0x240000000040000000000000) (f:=0x78002000000000000000000000000000)
    (res 127 (res 5 (res 64 (res 101 (pos h 0 64 37 26 rfl) (res 0 s2785 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 88 (pos h 0 88 5 34 rfl) (res 98 (pos h 0 64 29 34 rfl) (res 25 (res 58 s2795 (res 65 (res 73 (res 118 (pos h 0 64 9 54 rfl) (res 85 (pos h 1 65 20 8 rfl) (res 50 (res 100 s2794 (res 117 (res 16 (pos h 0 16 77 34 rfl) (res 119 (res 52 (pos h 0 52 65 2 rfl) (neg h 1 16 36 72 rfl)) (neg h 0 100 1 18 rfl))) (neg h 2 69 16 32 rfl))) (neg h 1 50 68 8 rfl)))) s2796) (neg h 0 0 65 58 rfl))) (neg h 0 0 25 98 rfl))))) s2733))) s2757) s2793) endbit) rfl
  have s2798 := weaken (e:=0x200) (f:=0x20002020000000200000000000000002)
    (res 41 (res 25 (res 57 (pos h 2 9 16 32 rfl) (neg h 1 1 68 56 rfl)) (neg h 1 1 100 24 rfl)) (neg h 1 1 68 40 rfl)) rfl
  have s2799 := weaken (e:=0x40000000040000000000000) (f:=0x78002000000000000000000000000000)
    (res 127 (res 63 topbit (res 5 (res 64 (res 101 (pos h 0 64 37 26 rfl) (res 0 s2785 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 93 s2797 (res 77 (res 114 (pos h 0 64 13 50 rfl) (res 9 (res 1 (res 73 (pos h 1 1 4 72 rfl) (res 13 (pos h 1 1 4 8 rfl) (res 65 (res 29 (res 45 (res 91 (pos h 0 64 1 26 rfl) (res 24 (pos h 0 24 5 98 rfl) (res 25 (pos h 1 1 4 24 rfl) (res 41 (pos h 1 1 4 40 rfl) (res 8 (pos h 0 8 37 82 rfl) (res 18 (res 62 (res 22 (res 58 (pos h 1 18 4 40 rfl) (neg h 0 8 5 50 rfl)) (neg h 0 0 41 22 rfl)) (neg h 0 24 1 38 rfl)) (neg h 0 0 73 18 rfl))))))) (neg h 2 13 80 32 rfl)) (neg h 2 13 16 96 rfl)) (neg h 1 65 36 8 rfl)))) s2798) (neg h 0 0 9 114 rfl))) (neg h 2 77 16 32 rfl)))) s2733))) s2757) s2793)) endbit) rfl
  have s2800 := weaken (e:=0x20000000222) (f:=0x20000000200000000000000000000000)
    (res 13 (pos h 1 1 4 8 rfl) (res 45 (pos h 1 1 4 40 rfl) (neg h 2 13 80 32 rfl))) rfl
  have s2801 := weaken (e:=0x20000000220) (f:=0x20000020200000200000000000000000)
    (res 1 s2800 (res 25 (res 57 (pos h 2 9 16 32 rfl) (neg h 1 1 68 56 rfl)) (neg h 1 1 100 24 rfl))) rfl
  have s2802 := weaken (e:=0x40000000040000000000000) (f:=0x78000000000000000000000000000000)
    (res 127 (res 0 s2785 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 101 (pos h 0 64 37 26 rfl) (res 5 (res 109 (res 104 (pos h 0 104 5 18 rfl) (res 82 (pos h 0 64 45 18 rfl) (res 36 (pos h 0 36 73 18 rfl) (res 20 (res 41 (res 88 (res 93 (pos h 0 20 73 34 rfl) (res 9 s2801 (res 91 (res 89 (pos h 0 88 1 2 rfl) (res 65 (pos h 0 64 1 26 rfl) (neg h 1 65 36 24 rfl))) (neg h 0 0 9 82 rfl)))) (neg h 1 0 36 88 rfl)) (neg h 0 0 41 82 rfl)) (neg h 1 0 20 104 rfl))))) s2799) s2793))) s2757) s2733)) endbit) rfl
  have s2803 := weaken (e:=0x4000000000000000040000000000000) (f:=0x28000000200020000000200000000201)
    (res 127 (res 63 topbit (res 109 (res 13 (res 73 s2791 (res 8 (pos h 0 8 5 114 rfl) (res 50 (res 58 (res 62 (pos h 1 50 4 8 rfl) (neg h 0 8 1 54 rfl)) (neg h 0 8 65 50 rfl)) (neg h 0 0 73 50 rfl)))) (neg h 2 13 80 32 rfl)) (neg h 2 77 16 32 rfl))) endbit) rfl
  have s2804 := weaken (e:=0x200000000040000000000020) (f:=0x78000020000000000000000000000200)
    (res 127 (res 0 s2785 (res 64 (res 122 (res 88 (pos h 0 88 5 34 rfl) (res 98 (pos h 0 64 29 34 rfl) (res 58 s2795 (res 36 (res 25 (res 107 (res 65 (res 109 (pos h 0 36 73 18 rfl) (res 73 (res 106 (pos h 0 64 1 42 rfl) (res 118 (pos h 0 64 9 54 rfl) (neg h 1 98 20 8 rfl))) s2796)) (neg h 0 0 65 58 rfl)) (neg h 0 0 9 98 rfl)) (neg h 0 0 25 98 rfl)) (neg h 1 0 36 88 rfl))))) s2733) s2757)) endbit) rfl
  have s2805 := weaken (e:=0x40000000000020) (f:=0x78000020000000000000000000000200)
    (res 127 (res 0 s2785 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 114 (res 77 (pos h 0 64 13 50 rfl) (res 1 (res 93 s2804 (res 109 (res 45 (res 82 (pos h 0 64 45 18 rfl) (res 41 (pos h 1 1 4 40 rfl) (neg h 0 0 41 82 rfl))) s2803) (neg h 2 77 16 32 rfl))) (neg h 1 1 68 8 rfl))) (neg h 0 0 9 114 rfl))) s2757) s2733)) endbit) rfl
  have s2806 := weaken (e:=0x4000000000000010040000000000220) (f:=0x28000020240000000000000000000001)
    (res 127 (res 69 (pos h 0 64 5 58 rfl) (res 41 s2801 (res 8 (res 82 (res 13 (pos h 0 8 5 114 rfl) (res 109 (pos h 0 64 45 18 rfl) (res 29 (res 77 (res 1 (res 24 (pos h 0 24 5 98 rfl) (res 21 (pos h 1 1 20 8 rfl) (res 4 (pos h 0 4 73 50 rfl) (res 95 (pos h 0 64 13 18 rfl) (res 57 (res 78 (pos h 0 8 49 70 rfl) (neg h 0 4 17 74 rfl)) (neg h 0 24 33 66 rfl)))))) s2798) (neg h 2 77 16 32 rfl)) (neg h 2 13 16 96 rfl)))) (neg h 0 0 41 82 rfl)) (neg h 0 8 33 82 rfl)))) endbit) rfl
  have s2807 := weaken (e:=0x40000000000020) (f:=0x78000020000000000000000000000000)
    (res 127 (res 90 s2802 (res 0 s2785 (res 64 (res 122 (res 9 (res 93 (res 88 (pos h 0 88 5 34 rfl) (res 98 (pos h 0 64 29 34 rfl) (res 20 (pos h 0 20 73 34 rfl) (res 58 s2795 (res 121 (res 36 (res 25 (res 104 (res 48 (pos h 0 48 73 6 rfl) (res 110 (pos h 0 104 17 6 rfl) (res 109 (pos h 0 36 73 18 rfl) (res 105 (pos h 2 9 16 96 rfl) (res 113 (res 97 s2702 (neg h 1 97 4 8 rfl)) (neg h 0 48 65 10 rfl)))))) (neg h 1 0 20 104 rfl)) (neg h 0 0 25 98 rfl)) (neg h 1 0 36 88 rfl)) (neg h 0 88 33 2 rfl)))))) s2806) s2805) s2733) s2757))) endbit) rfl
  have s2809 := weaken (e:=0x2000000000010040000000000000) (f:=0x40000200000000000000021)
    (res 127 (res 77 s2792 (res 95 (res 82 (pos h 0 64 45 18 rfl) (res 73 s2791 (res 87 (res 65 (res 86 (pos h 0 64 1 22 rfl) (res 94 (pos h 0 64 1 30 rfl) (neg h 1 82 4 8 rfl))) (neg h 1 65 4 8 rfl)) (neg h 0 0 5 82 rfl)))) (neg h 0 0 5 90 rfl))) endbit) rfl
  have s2810 := weaken (e:=0x40000000000000) (f:=0x78000020000000000000000000000000)
    (res 127 (res 90 s2802 (res 0 s2785 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 5 s2807 (res 95 (res 77 s2792 (res 109 s2809 (res 93 (res 98 (pos h 0 64 29 34 rfl) (res 66 (pos h 0 64 29 2 rfl) (res 103 (res 102 (res 89 (pos h 0 64 25 38 rfl) (res 65 (pos h 0 64 1 38 rfl) (neg h 1 65 36 24 rfl))) (neg h 1 66 36 24 rfl)) (neg h 0 0 5 98 rfl)))) (neg h 2 77 16 32 rfl)))) (neg h 0 0 5 90 rfl)))) s2757) s2733))) endbit) rfl
  have s2811 := weaken (e:=0x40000000000000) (f:=0x78000000000000000000000000000020)
    (res 63 topbit (res 127 (res 101 (res 90 s2802 (res 0 s2785 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 58 (res 95 (res 77 s2792 (res 109 s2809 (res 93 (res 98 (pos h 0 64 29 34 rfl) (res 24 (pos h 0 24 69 34 rfl) (res 66 (pos h 0 64 29 2 rfl) (res 103 (res 100 (res 102 (pos h 0 100 1 2 rfl) (neg h 1 66 36 24 rfl)) (neg h 1 0 100 24 rfl)) (neg h 0 0 5 98 rfl))))) (neg h 2 77 16 32 rfl)))) (neg h 0 0 5 90 rfl)) (neg h 0 0 5 58 rfl))) s2757) s2733))) s2810) endbit)) rfl
  have s2812 := weaken (e:=0x4000020200000010040000000000020) (f:=0x10000000000000000000000000000001)
    (res 127 (res 63 topbit (res 96 (pos h 0 96 5 26 rfl) (res 88 (pos h 0 88 5 34 rfl) (res 98 (pos h 0 64 29 34 rfl) (res 20 (pos h 0 20 73 34 rfl) (res 36 (res 62 (pos h 0 36 65 26 rfl) (res 119 (pos h 0 36 65 18 rfl) (res 21 (res 117 (pos h 2 5 16 96 rfl) (neg h 0 96 21 2 rfl)) (neg h 0 20 1 42 rfl)))) (neg h 1 0 36 88 rfl))))))) endbit) rfl
  have s2813 := weaken (e:=0x20000000000000000000000020) (f:=0x800005000000000000000000000001)
    (res 21 (res 117 (pos h 2 5 16 96 rfl) (neg h 0 96 21 2 rfl)) (neg h 0 0 21 98 rfl)) rfl
  have s2814 := weaken (e:=0x20000000010040000000000020) (f:=0x48000005040000000000000000000001)
    (res 127 (res 25 (res 121 (res 48 (pos h 0 48 73 6 rfl) (res 119 (res 82 (pos h 0 64 37 18 rfl) (res 118 (res 41 (res 32 (pos h 0 32 9 86 rfl) (res 16 (pos h 0 16 9 102 rfl) (neg h 2 0 16 32 rfl))) (neg h 0 0 41 82 rfl)) (neg h 1 82 36 8 rfl))) s2813)) (neg h 0 96 25 2 rfl)) (neg h 0 0 25 98 rfl)) endbit) rfl
  have s2815 := weaken (e:=0x800024000000010000000000000000) (f:=0x40000000240000000000000000000000)
    (res 127 (res 82 (pos h 0 64 37 18 rfl) (res 85 (pos h 0 64 21 34 rfl) (res 118 (res 73 (pos h 0 64 9 54 rfl) (res 65 (pos h 0 64 1 54 rfl) (neg h 1 65 20 8 rfl))) (neg h 1 82 36 8 rfl)))) endbit) rfl
  have s2816 := weaken (e:=0x24000000010000000000000000) (f:=0x68000000240400000000000000000001)
    (res 127 (res 63 topbit (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 119 s2815 (res 50 (res 33 (res 118 (res 41 (res 37 (res 32 (pos h 0 32 9 86 rfl) (res 109 (pos h 1 33 68 8 rfl) (res 45 (pos h 1 33 4 8 rfl) (res 77 (res 18 (res 111 (pos h 0 64 13 34 rfl) (res 34 (res 2 (pos h 2 2 16 32 rfl) (neg h 0 0 109 2 rfl)) (neg h 0 32 77 2 rfl))) (neg h 0 0 45 18 rfl)) (neg h 2 77 16 32 rfl))))) (neg h 0 0 37 82 rfl)) (neg h 0 0 41 82 rfl)) (neg h 1 82 36 8 rfl)) (neg h 0 0 33 90 rfl)) (neg h 0 0 69 50 rfl)))) s2733)) endbit) rfl
  have s2817 := weaken (e:=0x40000000000000) (f:=0x78000000000000000000000000000000)
    (res 127 (res 0 s2785 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 90 s2802 (res 101 (res 96 (pos h 0 96 5 26 rfl) (res 5 (res 93 s2812 (res 98 (res 82 (res 109 (pos h 0 64 45 18 rfl) (res 77 (res 4 (pos h 0 4 73 50 rfl) (res 95 (pos h 0 64 13 18 rfl) (res 26 (res 2 (res 6 (res 30 (pos h 1 2 4 24 rfl) (neg h 0 4 65 26 rfl)) (neg h 0 4 89 2 rfl)) (neg h 0 0 93 2 rfl)) (neg h 0 0 69 26 rfl)))) (neg h 2 77 16 32 rfl))) s2816) s2814)) s2811)) s2810))) s2757) s2733)) endbit) rfl
  have s2818 := weaken (e:=0x24000000010000000000000000) (f:=0x68000000000000000040000000000001)
    (res 127 (res 90 (pos h 0 64 37 26 rfl) (res 18 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 93 (pos h 0 64 29 34 rfl) (res 119 s2815 (res 82 (res 50 (res 109 (pos h 0 64 45 18 rfl) (res 77 (res 95 (pos h 0 64 13 18 rfl) (res 2 (res 34 (pos h 2 2 16 32 rfl) (res 106 (res 85 (pos h 0 64 21 42 rfl) (neg h 0 0 85 34 rfl)) (neg h 1 34 20 72 rfl))) (neg h 0 0 93 2 rfl))) (neg h 2 77 16 32 rfl))) (neg h 0 0 69 50 rfl)) s2816)))) s2733) (neg h 1 18 36 72 rfl))) endbit) rfl
  have s2819 := weaken (e:=0x20000000010000000000000020) (f:=0x68000000000000000040000000000001)
    (res 63 topbit (res 127 (res 9 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 96 (pos h 0 96 5 26 rfl) (res 90 (pos h 0 64 37 26 rfl) (res 98 s2818 (res 25 (res 121 (res 119 (res 105 (pos h 2 9 16 96 rfl) (res 82 (pos h 0 64 37 18 rfl) (res 72 (res 118 (res 77 (pos h 0 72 5 50 rfl) (res 73 (pos h 0 64 9 54 rfl) (res 65 (pos h 0 64 1 54 rfl) (neg h 1 65 4 8 rfl)))) (neg h 1 82 36 8 rfl)) (neg h 0 72 33 18 rfl)))) s2813) (neg h 0 96 25 2 rfl)) (neg h 0 0 25 98 rfl)))))) s2733) (neg h 0 0 9 54 rfl)) endbit)) rfl
  have s2821 := weaken (e:=0x2000220) (f:=0x20002020000000200000000000000000)
    (res 1 (res 29 (pos h 1 1 4 24 rfl) (res 13 (pos h 1 1 4 8 rfl) (neg h 2 13 16 96 rfl))) s2798) rfl
  have s2822 := weaken (e:=0x10000000000000220) (f:=0x28000024000000200000000000000001)
    (res 127 (res 25 (res 109 (res 82 (pos h 0 64 45 18 rfl) (res 41 (res 57 (pos h 2 9 16 32 rfl) (res 66 (res 1 (res 111 (pos h 0 64 45 2 rfl) (res 13 (pos h 1 1 4 8 rfl) (neg h 0 0 13 98 rfl))) (neg h 1 1 68 56 rfl)) (neg h 0 0 57 66 rfl))) (neg h 0 0 41 82 rfl))) s2821) (neg h 0 0 25 98 rfl)) endbit) rfl
  have s2823 := weaken (e:=0x10000000000000020) (f:=0x68000000000000000040000000000001)
    (res 127 (res 63 topbit (res 9 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 101 s2819 (res 98 (res 93 (pos h 0 64 29 34 rfl) (res 41 s2801 (res 82 (res 32 (res 109 (pos h 0 64 45 18 rfl) (res 37 (pos h 0 32 5 90 rfl) (res 61 (pos h 0 32 29 66 rfl) (res 1 (res 25 s2821 (res 26 (res 2 (res 13 (pos h 1 1 4 8 rfl) (res 38 (res 29 (res 62 (pos h 1 2 36 24 rfl) (res 24 (pos h 0 24 5 98 rfl) (neg h 0 24 1 38 rfl))) (neg h 2 13 16 96 rfl)) (neg h 0 0 25 38 rfl))) (neg h 0 0 61 2 rfl)) (neg h 0 0 37 26 rfl))) s2798)))) (neg h 0 32 9 22 rfl)) (neg h 0 0 41 82 rfl)))) s2822))) s2733) (neg h 0 0 9 54 rfl))) endbit) rfl
  have s2825 := weaken (e:=0x4000004000000010000000000000000) (f:=0x20002020000000000000000000000021)
    (res 127 (res 93 (pos h 0 64 29 34 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 114 s2695 (res 77 (res 119 (res 72 (pos h 0 72 5 50 rfl) (res 111 (pos h 0 64 13 34 rfl) (res 85 (pos h 0 64 21 34 rfl) (res 74 (res 117 (pos h 0 64 53 10 rfl) (neg h 2 69 16 32 rfl)) (neg h 0 72 37 2 rfl))))) (neg h 0 0 5 114 rfl)) (neg h 2 77 16 32 rfl))))) endbit) rfl
  have s2827 := weaken (e:=0x800004001000010000000000000000) (f:=0x20000000200000000000000000)
    (res 127 (res 85 (pos h 0 64 21 34 rfl) (res 117 (res 74 (pos h 0 64 53 10 rfl) (res 66 (pos h 0 64 53 2 rfl) (res 94 (pos h 0 84 33 10 rfl) (res 86 (pos h 0 84 33 2 rfl) (neg h 1 66 20 8 rfl))))) (neg h 2 69 16 32 rfl))) endbit) rfl
  have s2828 := weaken (e:=0x4000000000000000000000000) (f:=0x78000000000000000000000000000000)
    (res 63 topbit (res 127 (res 0 s2785 (res 64 (res 54 s2817 (res 5 s2823 (res 58 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 101 s2818 (res 109 (res 104 (pos h 0 104 5 18 rfl) (res 40 (pos h 0 40 69 18 rfl) (res 20 (res 84 (res 119 s2827 (res 4 (res 36 (res 50 (res 52 (pos h 2 4 16 32 rfl) (res 32 (pos h 0 32 77 18 rfl) (neg h 1 32 20 72 rfl))) (neg h 0 0 69 50 rfl)) (neg h 0 36 65 18 rfl)) (neg h 0 4 65 50 rfl))) (neg h 1 0 84 40 rfl)) (neg h 1 0 20 104 rfl)))) s2825))) s2733) (neg h 0 0 5 58 rfl)))) s2757)) endbit)) rfl
  have s2829 := weaken (e:=0x10000000002000000) (f:=0x40800024000000200040000000000021)
    (res 63 topbit (res 127 (res 103 (res 4 (res 50 (res 18 (res 114 (res 21 (res 65 (res 110 (pos h 0 4 17 106 rfl) (res 115 (pos h 0 64 1 50 rfl) (res 102 (pos h 0 64 1 38 rfl) (res 17 (res 106 (res 29 (pos h 1 17 4 8 rfl) (res 85 (pos h 0 64 21 42 rfl) (res 34 (res 117 (res 2 (pos h 2 2 16 32 rfl) (res 74 (pos h 0 64 53 10 rfl) (neg h 1 2 52 72 rfl))) (neg h 2 69 16 32 rfl)) (neg h 0 0 29 34 rfl)))) (neg h 1 98 4 8 rfl)) (neg h 0 0 17 98 rfl))))) (neg h 0 0 65 54 rfl)) (neg h 0 0 21 98 rfl)) (neg h 0 0 5 114 rfl)) (neg h 0 0 101 18 rfl)) (neg h 0 0 69 50 rfl)) (neg h 0 4 65 50 rfl)) (neg h 0 0 5 98 rfl)) endbit)) rfl
  have s2830 := weaken (e:=0x4800000000000010000000002000000) (f:=0x60000020002000000000000000000001)
    (res 127 (res 69 (pos h 0 64 5 58 rfl) (res 117 (res 112 (pos h 0 112 5 10 rfl) (res 74 (pos h 0 64 53 10 rfl) (res 66 (pos h 0 64 53 2 rfl) (res 118 (res 16 (pos h 0 16 9 102 rfl) (res 65 (pos h 0 64 1 54 rfl) (res 96 (res 105 (pos h 0 96 9 22 rfl) (neg h 1 65 20 40 rfl)) (neg h 2 0 16 96 rfl)))) (neg h 1 66 52 8 rfl))))) (neg h 2 69 16 32 rfl))) endbit) rfl
  have s2831 := weaken (e:=0) (f:=0x78000020000000000000000000000000)
    (res 63 topbit (res 127 (res 0 s2785 (res 98 s2828 (res 25 (res 64 (res 54 s2817 (res 5 s2823 (res 58 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 119 (res 85 (res 106 (pos h 0 64 21 42 rfl) (res 118 (res 73 (pos h 0 64 9 54 rfl) (res 65 (pos h 0 64 1 54 rfl) (res 84 (pos h 0 84 1 34 rfl) (res 109 (res 40 (pos h 0 40 69 18 rfl) (neg h 1 0 84 40 rfl)) (neg h 1 65 36 8 rfl))))) (neg h 1 98 20 8 rfl))) s2830) s2829)) s2733) (neg h 0 0 5 58 rfl)))) s2757) (neg h 0 0 25 98 rfl)))) endbit)) rfl
  have s2832 := weaken (e:=0) (f:=0x78000000000000000000000000000000)
    (res 63 topbit (res 127 (res 64 (res 0 s2785 (res 54 s2817 (res 9 (res 5 s2823 (res 58 (res 98 s2828 (res 25 (res 101 (res 32 (pos h 0 32 69 26 rfl) (res 41 (res 57 (pos h 2 9 16 32 rfl) (neg h 0 32 25 66 rfl)) (neg h 0 32 9 22 rfl))) s2831) (neg h 0 0 25 98 rfl))) (neg h 0 0 5 58 rfl))) (neg h 0 0 9 54 rfl)))) s2757) endbit)) rfl
  have s2837 := weaken (e:=0x8000000000000000000000000000000) (f:=0x40080000000000000040000400000001)
    (res 64 (res 106 (res 81 (pos h 0 64 17 42 rfl) (neg h 0 0 81 34 rfl)) (neg h 1 34 20 72 rfl)) (ends hn)) rfl
  have s2838 := weaken (e:=0x8000000000000000000000000000000) (f:=0x40080000000000000040000000040001)
    (res 64 (res 97 (res 90 (pos h 0 64 33 26 rfl) (neg h 1 18 36 72 rfl)) (neg h 0 0 97 18 rfl)) (ends hn)) rfl
  have s2839 := weaken (e:=0x8000000000000000000000000000000) (f:=0x40080000000000000040000000000005)
    (res 64 (res 113 (res 74 (pos h 0 64 49 10 rfl) (neg h 1 2 52 72 rfl)) (neg h 0 0 113 2 rfl)) (ends hn)) rfl
  have s2840 := weaken (e:=0x8000000000000000000000000000000) (f:=0x40080000000000000040000000000001)
    (res 64 (res 34 (res 18 (res 2 (res 50 (pos h 2 2 16 32 rfl) (res 122 (res 65 (pos h 0 64 1 58 rfl) (neg h 0 0 65 50 rfl)) (neg h 1 50 4 72 rfl))) s2839) s2838) s2837) (ends hn)) rfl
  have s2841 := weaken (e:=0) (f:=0x40800000000000000040000400000001)
    (res 127 (res 64 (res 106 (res 85 (pos h 0 64 21 42 rfl) (neg h 0 0 85 34 rfl)) (neg h 1 34 20 72 rfl)) (ends hn)) endbit) rfl
  have s2842 := weaken (e:=0) (f:=0x40800000000000000040000000040001)
    (res 127 (res 64 (res 101 (res 90 (pos h 0 64 37 26 rfl) (neg h 1 18 36 72 rfl)) (neg h 0 0 101 18 rfl)) (ends hn)) endbit) rfl
  have s2843 := weaken (e:=0x8000000000000000000000000000000) (f:=0x40000000000000000040000000000001)
    (res 127 (res 64 (res 115 (res 119 (pos h 1 115 4 8 rfl) (res 65 (res 122 (pos h 0 64 1 58 rfl) (res 50 (res 34 (res 18 (res 2 (pos h 2 2 16 32 rfl) (res 117 (res 74 (pos h 0 64 53 10 rfl) (neg h 1 2 52 72 rfl)) (neg h 0 0 117 2 rfl))) s2842) s2841) (neg h 1 50 4 72 rfl))) (neg h 0 0 65 54 rfl))) s2840) (ends hn)) endbit) rfl
  have s2844 := weaken (e:=0x8000000040001010000000000000000) (f:=0)
    (res 127 (res 97 (pos h 0 64 33 26 rfl) (res 101 (pos h 0 64 37 26 rfl) (res 105 (pos h 0 72 33 18 rfl) (res 109 (pos h 0 72 37 18 rfl) (neg h 1 97 4 8 rfl))))) endbit) rfl
  have s2845 := weaken (e:=0x8000000000001010000000000000000) (f:=0x4000000000004000000000000000000)
    (res 127 (res 90 s2844 (res 106 (res 85 (pos h 0 64 21 42 rfl) (res 81 (pos h 0 64 17 42 rfl) (res 89 (pos h 0 72 17 34 rfl) (res 93 (pos h 0 72 21 34 rfl) (neg h 1 81 4 8 rfl))))) (neg h 2 74 16 32 rfl))) endbit) rfl
  have s2849 := weaken (e:=0x8000000040000010000000000000000) (f:=0x22000000000000000000000000000000)
    (res 127 (res 97 (pos h 0 64 33 26 rfl) (res 101 (pos h 0 64 37 26 rfl) (neg h 1 97 4 24 rfl))) endbit) rfl
  have s2851 := weaken (e:=0x8000000000000010000000000000000) (f:=0x66402200000000000000000000000000)
    (res 127 (res 114 (res 73 (pos h 0 64 9 50 rfl) (res 98 s2695 (res 89 (res 102 (pos h 0 64 25 38 rfl) (neg h 1 98 4 24 rfl)) (neg h 2 73 16 32 rfl)))) (neg h 1 114 4 8 rfl)) endbit) rfl
  have s2852 := weaken (e:=0x8000000000000010000000000000000) (f:=0x62402200000000000000000000000000)
    (res 127 (res 122 (res 65 (pos h 0 64 1 58 rfl) (res 69 (pos h 0 64 5 58 rfl) (neg h 1 65 4 56 rfl))) s2851) endbit) rfl
  have s2853 := weaken (e:=0x8000000000000010000000000000000) (f:=0x60400000040000000000000000000000)
    (res 127 (res 82 (res 105 (pos h 0 64 41 18 rfl) (res 109 (pos h 0 64 45 18 rfl) (res 121 (res 70 (pos h 0 64 57 6 rfl) (res 66 (pos h 0 64 57 2 rfl) (res 94 (res 74 (res 97 (pos h 0 64 33 30 rfl) (res 117 (pos h 0 64 53 10 rfl) (neg h 1 97 20 8 rfl))) (neg h 1 66 52 8 rfl)) (neg h 1 66 4 24 rfl)))) s2852))) (neg h 1 82 36 8 rfl)) endbit) rfl
  have s2854 := weaken (e:=0xa400000000000000000000000000000) (f:=0x40800000040000000000000000000001)
    (res 127 (res 64 (res 70 (pos h 0 64 57 6 rfl) (res 66 (pos h 0 64 57 2 rfl) (res 112 (pos h 0 112 9 6 rfl) (res 49 (res 94 (res 102 (res 16 (pos h 0 16 33 78 rfl) (res 96 (pos h 0 96 25 6 rfl) (neg h 2 0 16 96 rfl))) (neg h 1 66 36 24 rfl)) (neg h 1 66 4 24 rfl)) (neg h 0 0 49 70 rfl))))) (ends hn)) endbit) rfl
  have s2855 := weaken (e:=0xc000000000000010000000000000000) (f:=0x22000000000000000000000000000000)
    (res 127 (res 65 (pos h 0 64 1 58 rfl) (res 69 (pos h 0 64 5 58 rfl) (neg h 1 65 4 56 rfl))) endbit) rfl
  have s2856 := weaken (e:=0x8000000020000010000000000000000) (f:=0x44000000000000000000000000000000)
    (res 127 (res 98 (pos h 0 64 25 34 rfl) (res 102 (pos h 0 64 25 38 rfl) (neg h 1 98 4 24 rfl))) endbit) rfl
  have s2857 := weaken (e:=0x8000000000000000000000000000000) (f:=0x60800000040000000000000000000001)
    (res 127 (res 64 (res 118 (res 73 (pos h 0 64 9 54 rfl) (res 121 s2854 (res 122 s2855 (res 89 s2856 (res 105 (res 82 (pos h 0 64 41 18 rfl) (res 86 (pos h 0 64 41 22 rfl) (neg h 1 82 4 40 rfl))) (neg h 2 73 16 32 rfl)))))) s2853) (ends hn)) endbit) rfl
  have s2858 := weaken (e:=0) (f:=0x70800000000000000000000000000001)
    (res 127 (res 123 (res 54 (res 64 (res 90 (res 97 (pos h 0 64 33 26 rfl) (res 121 (res 22 (res 48 (pos h 0 48 73 6 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 66 (pos h 0 64 57 2 rfl) (res 88 (pos h 0 88 33 2 rfl) (res 16 (pos h 0 16 105 6 rfl) (res 122 (res 36 (res 32 (res 65 (pos h 0 64 1 58 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 109 (pos h 0 36 73 18 rfl) (res 105 (pos h 0 32 73 22 rfl) (neg h 1 65 4 40 rfl))))) (neg h 2 0 16 32 rfl)) (neg h 1 0 36 88 rfl)) (neg h 1 66 4 56 rfl))))))) (neg h 0 0 97 22 rfl)) s2849)) s2857) (ends hn)) s2843) s2832) endbit) rfl
  have s2859 := weaken (e:=0x2000000000000000000000000000000) (f:=0x70000000000000000000000000000001)
    (res 127 (res 119 (res 123 (res 54 (res 64 (res 48 (pos h 0 48 73 6 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 66 (pos h 0 64 57 2 rfl) (res 122 (res 65 (pos h 0 64 1 58 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 120 (pos h 0 120 1 2 rfl) (res 52 (res 117 (pos h 0 52 65 2 rfl) (res 73 (res 118 (pos h 0 64 9 54 rfl) (res 109 s2791 (res 90 (res 105 (res 101 (pos h 0 64 37 26 rfl) (res 89 (pos h 2 73 16 32 rfl) (neg h 1 65 36 24 rfl))) (neg h 1 65 4 40 rfl)) s2853))) (neg h 1 65 52 8 rfl))) (neg h 1 48 4 72 rfl))))) (neg h 1 66 4 56 rfl))))) (ends hn)) s2843) s2832) s2858) endbit) rfl
  have s2860 := weaken (e:=0) (f:=0x70000000000000000000000000000001)
    (res 127 (res 123 (res 64 (res 121 s2859 (res 90 s2849 (res 122 s2855 (res 118 (res 89 s2856 (res 73 (pos h 0 64 9 54 rfl) (res 105 (res 82 (pos h 0 64 41 18 rfl) (res 86 (pos h 0 64 41 22 rfl) (neg h 1 82 4 40 rfl))) (neg h 2 73 16 32 rfl)))) s2853)))) (ends hn)) s2832) endbit) rfl
  have s2861 := weaken (e:=0x8000000000000010000000000000000) (f:=0x62000000000000000000000000000000)
    (res 127 (res 90 s2849 (res 122 s2855 (res 118 (res 89 s2856 (res 73 (pos h 0 64 9 54 rfl) (res 105 (res 82 (pos h 0 64 41 18 rfl) (res 86 (pos h 0 64 41 22 rfl) (neg h 1 82 4 40 rfl))) (neg h 2 73 16 32 rfl)))) s2853))) endbit) rfl
  have s2862 := weaken (e:=0x2000200400000000000000000000000) (f:=0x1000100000000000000000000000000)
    (res 127 (res 88 (pos h 0 88 33 6 rfl) (res 72 (pos h 0 72 33 22 rfl) (neg h 2 72 16 32 rfl))) endbit) rfl
  have s2863 := weaken (e:=0xa000200000000010000000000000000) (f:=0x40000000000000000000000000000004)
    (res 127 (res 70 (pos h 0 64 57 6 rfl) (res 66 (pos h 0 64 57 2 rfl) (res 122 (res 120 (pos h 0 120 1 2 rfl) (res 82 (pos h 0 64 41 18 rfl) (res 86 (pos h 0 64 41 22 rfl) (res 104 (pos h 0 104 1 18 rfl) (res 42 (res 94 s2862 (res 90 (res 10 (pos h 2 10 80 32 rfl) (neg h 1 2 84 8 rfl)) (neg h 1 82 4 8 rfl))) (neg h 1 2 84 40 rfl)))))) (neg h 1 66 4 56 rfl)))) endbit) rfl
  have s2864 := weaken (e:=0x10000000000000000) (f:=0x70000000000000000000000000000000)
    (res 63 topbit (res 127 (res 0 (res 123 (res 121 (res 70 (pos h 0 64 57 6 rfl) (res 66 (pos h 0 64 57 2 rfl) (res 2 (pos h 0 0 121 2 rfl) (res 122 (res 58 (res 65 (pos h 0 64 1 58 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 120 (pos h 0 120 1 2 rfl) (res 105 s2863 (res 85 (res 109 (res 106 (pos h 0 64 21 42 rfl) (res 16 (pos h 0 16 69 42 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 86 (res 20 (res 61 (pos h 0 20 41 66 rfl) (neg h 0 16 45 2 rfl)) (neg h 1 16 4 104 rfl)) (neg h 1 66 20 40 rfl))))) (neg h 1 65 4 40 rfl)) (neg h 1 65 20 40 rfl)))))) (neg h 1 2 68 56 rfl)) (neg h 1 66 4 56 rfl))))) s2861) s2832) s2860) endbit)) rfl
  have s2865 := weaken (e:=0x4000000000000100000000000000001) (f:=0x60000200000000000000000000000002)
    (res 63 topbit (res 127 (res 5 (pos h 0 0 5 122 rfl) (res 109 (res 21 (res 18 (pos h 0 0 109 18 rfl) (res 86 (pos h 0 68 41 18 rfl) (res 106 (pos h 0 0 21 106 rfl) (res 16 (pos h 0 16 5 106 rfl) (res 66 (res 61 (pos h 0 0 61 66 rfl) (neg h 0 16 45 2 rfl)) (neg h 1 66 20 40 rfl)))))) (neg h 1 1 20 104 rfl)) (neg h 1 1 4 104 rfl))) endbit)) rfl
  have s2866 := weaken (e:=0x2000000000000000000000000000000) (f:=0x70000000000000000000000000000000)
    (res 127 (res 64 s2864 (res 0 (res 123 (res 6 (pos h 0 0 121 6 rfl) (res 2 (pos h 0 0 121 2 rfl) (res 122 (res 120 (pos h 0 120 1 2 rfl) (res 1 (pos h 0 0 1 122 rfl) (res 68 (res 105 (res 18 (pos h 0 0 105 18 rfl) (res 22 (pos h 0 0 105 22 rfl) (res 104 (pos h 0 104 1 18 rfl) (res 106 (res 94 s2862 (res 90 (res 74 (pos h 2 74 16 32 rfl) (neg h 1 2 20 72 rfl)) (neg h 1 18 4 72 rfl))) (neg h 1 2 20 104 rfl))))) s2865) (neg h 1 64 4 56 rfl)))) (neg h 1 2 4 120 rfl)))) s2832) s2860)) endbit) rfl
  have s2867 := weaken (e:=0xc000000000000000000000000000001) (f:=0x22000000000000000000000000000000)
    (res 127 (res 1 (pos h 0 0 1 122 rfl) (res 5 (pos h 0 0 5 122 rfl) (neg h 1 1 4 120 rfl))) endbit) rfl
  have s2868 := weaken (e:=0x8000200000000000000000000000001) (f:=0x44000000000000000000000000000000)
    (res 127 (res 18 (pos h 0 0 105 18 rfl) (res 22 (pos h 0 0 105 22 rfl) (neg h 1 18 4 104 rfl))) endbit) rfl
  have s2869 := weaken (e:=0x8000000040000000000000000000001) (f:=0x22000000000000000000000000000000)
    (res 127 (res 33 (pos h 0 0 33 90 rfl) (res 37 (pos h 0 0 37 90 rfl) (neg h 1 33 4 88 rfl))) endbit) rfl
  have s2870 := weaken (e:=0) (f:=0x44000000040000000000000000040004)
    (res 54 (res 22 (res 6 (res 38 (pos h 2 6 16 32 rfl) (neg h 1 2 36 88 rfl)) (neg h 1 2 4 120 rfl)) (neg h 1 18 4 104 rfl)) (neg h 1 18 36 72 rfl)) rfl
  have s2871 := weaken (e:=0x8000000000004000000000000000001) (f:=0x22000000000000000000000000000000)
    (res 127 (res 53 (pos h 0 0 53 74 rfl) (res 49 (pos h 0 0 49 74 rfl) (neg h 1 49 4 72 rfl))) endbit) rfl
  have s2872 := weaken (e:=0x8000000000000000000000000000001) (f:=0x22000000000000000000000000000000)
    (res 127 (res 122 s2867 (res 90 s2869 (res 74 s2871 (res 106 (res 21 (pos h 0 0 21 106 rfl) (res 17 (pos h 0 0 17 106 rfl) (neg h 1 17 4 104 rfl))) (neg h 2 74 16 32 rfl))))) endbit) rfl
  have s2873 := weaken (e:=0) (f:=0x70000000000000000000000000000000)
    (res 123 (res 0 (res 121 s2866 s2872) s2860) s2832) rfl
  have s2874 := weaken (e:=0x8000400400000000000000000000001) (f:=0x21000000000000000000000000000002)
    (res 127 (res 121 (res 21 (pos h 0 0 21 106 rfl) (res 104 (pos h 0 104 17 2 rfl) (res 105 s2862 (neg h 1 1 20 104 rfl)))) s2872) endbit) rfl
  have s2875 := weaken (e:=0x8000000000000000000000000000001) (f:=0x60000000040000000000000000000000)
    (res 63 topbit (res 127 (res 121 (res 6 (pos h 0 0 121 6 rfl) (res 2 (pos h 0 0 121 2 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 1 (pos h 0 0 1 122 rfl) (res 120 (pos h 0 120 1 2 rfl) (res 94 (res 38 (res 33 (pos h 0 0 33 94 rfl) (res 89 (pos h 0 0 89 38 rfl) (res 32 (pos h 0 32 89 6 rfl) (res 62 (res 93 (res 65 (pos h 0 0 65 62 rfl) (res 28 (pos h 0 28 65 34 rfl) (res 34 (pos h 0 0 93 34 rfl) (res 101 (res 26 (pos h 0 0 101 26 rfl) (res 30 (res 24 (pos h 0 24 97 6 rfl) (res 106 s2874 (res 22 (res 54 (res 16 (pos h 0 16 105 6 rfl) (res 20 (pos h 0 20 73 34 rfl) (neg h 1 16 4 8 rfl))) (neg h 1 34 20 72 rfl)) (neg h 1 2 20 104 rfl)))) (neg h 1 2 4 24 rfl))) (neg h 1 65 36 24 rfl))))) (neg h 1 1 4 88 rfl)) (neg h 0 32 1 30 rfl))))) (neg h 1 2 36 88 rfl)) (neg h 1 2 4 88 rfl))))) (neg h 1 2 4 120 rfl)))) s2872) endbit)) rfl
  have s2876 := weaken (e:=0x2004000020000000000000000000000) (f:=0x1000000010000000000000000000000)
    (res 127 (res 104 (pos h 0 104 17 6 rfl) (res 72 (pos h 0 72 17 38 rfl) (neg h 2 72 16 32 rfl))) endbit) rfl
  have s2877 := weaken (e:=0x8000000000000000000000000000001) (f:=0x60000000000000000000000000000000)
    (res 127 (res 121 (res 6 (pos h 0 0 121 6 rfl) (res 2 (pos h 0 0 121 2 rfl) (res 122 (res 120 (pos h 0 120 1 2 rfl) (res 1 (pos h 0 0 1 122 rfl) (res 90 (res 37 (pos h 0 0 37 90 rfl) (res 88 (pos h 0 88 33 2 rfl) (res 89 (res 38 (pos h 0 0 89 38 rfl) (res 110 s2876 (res 74 (res 106 (pos h 2 74 16 32 rfl) (neg h 1 2 4 104 rfl)) (neg h 1 2 36 72 rfl)))) (neg h 1 1 36 88 rfl)))) s2875))) (neg h 1 2 4 120 rfl)))) s2872) endbit) rfl
  have s2878 := weaken (e:=0xa000000040000010000000000000000) (f:=0x21000000000000020000000000000000)
    (res 127 (res 66 (pos h 0 64 57 2 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 88 (pos h 0 88 33 2 rfl) (res 101 (pos h 0 64 37 26 rfl) (res 72 s2844 (res 89 (res 104 (res 110 s2876 (res 106 (pos h 0 104 17 2 rfl) (neg h 1 66 4 40 rfl))) (neg h 2 72 16 32 rfl)) (neg h 1 65 36 24 rfl))))))) endbit) rfl
  have s2879 := weaken (e:=0x8000000000000000000000000000000) (f:=0x60000000000000000000000000000000)
    (res 127 (res 0 s2877 (res 64 (res 121 (res 70 (pos h 0 64 57 6 rfl) (res 66 (pos h 0 64 57 2 rfl) (res 122 (res 120 (pos h 0 120 1 2 rfl) (res 65 (pos h 0 64 1 58 rfl) (res 90 s2878 (res 119 (res 118 (res 94 (res 102 (res 115 (pos h 1 115 4 8 rfl) (res 112 (pos h 0 112 9 6 rfl) (res 96 (pos h 0 96 25 6 rfl) (res 49 (res 16 (pos h 0 16 33 78 rfl) (neg h 2 0 16 96 rfl)) (neg h 0 0 49 66 rfl))))) (neg h 1 66 36 24 rfl)) (neg h 1 66 4 24 rfl)) s2853) s2857)))) (neg h 1 66 4 56 rfl)))) s2861) (ends hn))) endbit) rfl
  have s2880 := weaken (e:=0x2000000000000000000000000000000) (f:=0x60000000040000060000000000000001)
    (res 127 (res 64 (res 70 (pos h 0 64 57 6 rfl) (res 123 s2879 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 57 (res 94 (res 102 (res 24 (pos h 0 24 33 70 rfl) (res 89 (pos h 0 64 25 38 rfl) (res 96 (pos h 0 96 25 6 rfl) (res 101 (res 93 (res 68 (pos h 0 68 33 26 rfl) (res 98 (pos h 0 64 29 34 rfl) (res 92 (res 95 (pos h 0 92 1 2 rfl) (res 5 (res 54 s2814 s2823) (neg h 0 0 5 90 rfl))) (neg h 1 0 68 24 rfl)))) (neg h 1 65 4 24 rfl)) (neg h 1 65 36 24 rfl))))) (neg h 1 66 36 24 rfl)) (neg h 1 66 4 24 rfl)) (neg h 0 0 57 66 rfl))) s2733))) (ends hn)) endbit) rfl
  have s2881 := weaken (e:=0x2000040000000000000000000000000) (f:=0x60000000040000020000000000000001)
    (res 127 (res 66 (res 123 s2879 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 89 (pos h 0 64 25 38 rfl) (res 96 (pos h 0 96 25 6 rfl) (res 101 (res 93 (res 103 (pos h 0 64 37 2 rfl) (res 98 (pos h 0 64 29 34 rfl) (res 5 (res 54 s2814 s2823) (neg h 0 0 5 98 rfl)))) (neg h 1 65 4 24 rfl)) (neg h 1 65 36 24 rfl))))) (ends hn)) s2733)) s2880) endbit) rfl
  have s2882 := weaken (e:=0x2000000400000050000000000000000) (f:=0x21000041000000220000000000000000)
    (res 127 (res 97 (pos h 0 64 33 30 rfl) (res 88 (pos h 0 88 33 6 rfl) (res 103 (res 101 (pos h 0 64 37 2 rfl) (res 89 (res 110 s2876 (res 111 (res 109 (pos h 0 64 45 2 rfl) (res 73 (res 105 (pos h 2 73 16 32 rfl) (neg h 1 65 4 40 rfl)) (neg h 1 65 36 8 rfl))) (neg h 0 96 1 14 rfl))) (neg h 1 65 36 24 rfl))) (neg h 0 96 1 6 rfl)))) endbit) rfl
  have s2883 := weaken (e:=0x201000000010000000000000000) (f:=0x40000000400000000000000000)
    (res 127 (res 86 (pos h 0 64 41 22 rfl) (res 118 (pos h 0 96 9 22 rfl) (neg h 2 70 16 32 rfl))) endbit) rfl
  have s2884 := weaken (e:=0x6000000400000050000000000000000) (f:=0x21000040000000020000000000000000)
    (res 127 (res 70 (pos h 0 64 57 6 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 88 (pos h 0 88 33 6 rfl) (res 96 (res 101 (pos h 0 96 5 26 rfl) (res 89 (res 110 s2876 (res 105 s2883 (res 109 (res 104 (pos h 0 104 5 18 rfl) (res 111 (pos h 0 64 45 2 rfl) (neg h 0 104 1 6 rfl))) (neg h 1 65 4 40 rfl)))) (neg h 1 65 36 24 rfl))) s2882)))) endbit) rfl
  have s2885 := weaken (e:=0x2000001000000010000000000000000) (f:=0x60000040440000020000000000000000)
    (res 127 (res 70 (pos h 0 64 57 6 rfl) (res 123 s2879 (res 122 (res 101 (pos h 0 96 5 26 rfl) (res 105 s2883 (res 89 (res 72 (res 78 (pos h 0 72 49 6 rfl) (res 110 (pos h 0 72 17 38 rfl) (neg h 2 78 16 32 rfl))) (neg h 0 72 33 18 rfl)) (neg h 1 65 36 24 rfl)))) s2733))) endbit) rfl
  have s2886 := weaken (e:=0x50000000000000000) (f:=0x241000000220000000000000000)
    (res 109 (res 111 (pos h 0 64 45 2 rfl) (neg h 0 96 9 6 rfl)) (neg h 1 65 4 40 rfl)) rfl
  have s2887 := weaken (e:=0x2000000000000000000000000000000) (f:=0x61000000040000020000000000000001)
    (res 127 (res 64 (res 70 (pos h 0 64 57 6 rfl) (res 123 s2879 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 66 (res 102 s2881 (res 94 s2884 (res 96 s2885 (res 105 (res 86 (pos h 0 64 41 22 rfl) (res 82 (res 118 (res 73 (pos h 0 64 9 54 rfl) (res 112 (pos h 0 112 9 6 rfl) (res 117 (res 77 (res 16 (res 74 (pos h 0 64 53 10 rfl) (res 95 (pos h 0 64 13 18 rfl) (res 21 (pos h 0 16 5 106 rfl) (neg h 0 0 21 74 rfl)))) (neg h 2 0 16 96 rfl)) (neg h 1 65 4 8 rfl)) (neg h 1 65 52 8 rfl)))) (neg h 2 70 16 32 rfl)) (neg h 1 82 4 8 rfl))) s2886)))) s2880)) s2733))) (ends hn)) endbit) rfl
  have s2888 := weaken (e:=0x6400000000000020000000200000000) (f:=0x8000041000000000000000000000001)
    (res 127 (res 64 (res 70 (pos h 0 64 57 6 rfl) (res 73 (pos h 0 64 9 54 rfl) (res 112 (pos h 0 112 9 6 rfl) (res 119 (pos h 0 64 1 54 rfl) (res 50 (res 16 (res 49 (res 17 (res 21 (pos h 0 16 5 106 rfl) (res 93 (pos h 0 16 77 34 rfl) (res 1 (pos h 2 1 16 32 rfl) (neg h 1 1 20 72 rfl)))) (neg h 0 0 17 102 rfl)) (neg h 0 0 49 70 rfl)) (neg h 2 0 16 96 rfl)) (neg h 0 0 73 50 rfl)))))) (ends hn)) endbit) rfl
  have s2889 := weaken (e:=0x2000000000000020000000000000000) (f:=0x60000041040000000000000000000001)
    (res 127 (res 123 s2879 (res 33 (res 64 (res 70 (pos h 0 64 57 6 rfl) (res 122 (res 118 s2888 (res 82 (res 86 (res 109 (pos h 0 64 45 18 rfl) (res 105 (pos h 0 64 41 22 rfl) (res 72 (res 114 (res 77 (pos h 0 72 5 50 rfl) s2713) (neg h 0 96 9 18 rfl)) (neg h 0 72 33 18 rfl)))) (neg h 2 70 16 32 rfl)) (neg h 1 82 36 8 rfl))) s2733)) (ends hn)) (neg h 0 0 33 90 rfl))) endbit) rfl
  have s2890 := weaken (e:=0x2000000000000000000000000000000) (f:=0x60400260040000000000000000000001)
    (res 127 (res 123 s2879 (res 122 (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 64 (res 70 (pos h 0 64 57 6 rfl) (res 82 (res 86 (res 109 (pos h 0 64 45 18 rfl) (res 80 (pos h 0 80 41 6 rfl) (res 97 (res 114 s2713 (res 93 (res 119 (pos h 0 64 33 22 rfl) (res 115 (pos h 0 64 33 18 rfl) (res 5 (res 1 (res 89 (pos h 1 1 4 88 rfl) (neg h 0 80 9 34 rfl)) (neg h 0 0 1 114 rfl)) (neg h 0 0 5 114 rfl)))) (neg h 2 77 16 32 rfl))) (neg h 1 97 4 8 rfl)))) (neg h 2 70 16 32 rfl)) (neg h 1 82 36 8 rfl))) (ends hn))) (neg h 0 72 33 18 rfl)) s2733)) endbit) rfl
  have s2891 := weaken (e:=0x2000000000000060000000000000000) (f:=0x60000040040000000000000000000001)
    (res 127 (res 123 s2879 (res 33 (res 64 (res 70 (pos h 0 64 57 6 rfl) (res 122 (res 96 (res 101 (pos h 0 96 5 26 rfl) (res 105 s2883 (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 118 (res 73 (pos h 0 64 9 54 rfl) (res 119 (pos h 0 64 1 54 rfl) (res 49 (res 17 (res 1 (pos h 2 1 16 32 rfl) (res 91 (res 53 (res 21 (res 5 (res 89 (pos h 0 64 25 2 rfl) (res 37 (pos h 2 5 16 32 rfl) (neg h 1 1 36 88 rfl))) (neg h 1 1 4 72 rfl)) (neg h 1 1 20 104 rfl)) (neg h 1 1 52 72 rfl)) (neg h 0 0 1 90 rfl))) (neg h 0 0 17 102 rfl)) (neg h 0 0 49 70 rfl)))) s2890)) (neg h 0 72 33 18 rfl)))) s2889) s2733)) (ends hn)) (neg h 0 0 33 90 rfl))) endbit) rfl
  have s2892 := weaken (e:=0x6400040000000020000000200000000) (f:=0x8000000000000000000000000000001)
    (res 127 (res 96 (pos h 0 96 25 6 rfl) (res 64 (res 89 (pos h 0 64 25 38 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 73 (pos h 0 64 9 54 rfl) (res 112 (pos h 0 112 9 6 rfl) (res 119 (pos h 0 64 1 54 rfl) (res 50 (res 16 (res 49 (res 21 (pos h 0 16 5 106 rfl) (res 25 (pos h 0 16 9 102 rfl) (res 93 (pos h 0 16 77 34 rfl) (res 1 (res 17 (pos h 2 1 16 32 rfl) (neg h 1 17 4 72 rfl)) (neg h 1 1 68 24 rfl))))) (neg h 0 0 49 70 rfl)) (neg h 2 0 16 96 rfl)) (neg h 0 0 73 50 rfl)))))))) (ends hn))) endbit) rfl
  have s2893 := weaken (e:=0x2000400050000000000000000) (f:=0x800080000000000000000)
    (res 115 (pos h 0 64 33 18 rfl) (res 99 (pos h 0 64 33 2 rfl) (neg h 2 67 16 32 rfl))) rfl
  have s2894 := weaken (e:=0x2000000000000060000000000000000) (f:=0x60000000040000000000000000000001)
    (res 127 (res 123 s2879 (res 33 (res 64 (res 122 (res 67 (pos h 0 64 1 2 rfl) (res 102 (res 89 (pos h 0 64 25 38 rfl) (res 96 (pos h 0 96 25 6 rfl) (res 118 s2892 (res 82 (res 83 (pos h 0 64 1 18 rfl) (res 97 s2893 (res 119 (res 81 (pos h 0 64 17 38 rfl) (res 117 (pos h 0 64 53 2 rfl) (neg h 1 81 36 8 rfl))) (neg h 0 96 1 22 rfl)))) (neg h 1 82 36 8 rfl))))) s2891)) s2733) (ends hn)) (neg h 0 0 33 90 rfl))) endbit) rfl
  have s2895 := weaken (e:=0x2000000000000020000000000000000) (f:=0x60000000040000000000000000000001)
    (res 127 (res 63 topbit (res 64 (res 70 (pos h 0 64 57 6 rfl) (res 123 s2879 (res 66 s2894 (res 57 (res 94 (res 102 (res 32 (pos h 0 32 25 70 rfl) (res 97 (pos h 0 64 33 30 rfl) (res 95 (pos h 0 64 1 30 rfl) (res 24 (pos h 0 24 33 70 rfl) (res 89 (pos h 0 64 25 38 rfl) (res 103 (pos h 0 64 1 38 rfl) (res 58 (res 38 (res 5 (res 29 (res 25 (res 34 (res 62 (pos h 1 34 4 24 rfl) (res 1 (pos h 1 1 4 24 rfl) (neg h 0 0 1 62 rfl))) (neg h 0 0 89 34 rfl)) (neg h 0 0 25 70 rfl)) (neg h 0 24 5 66 rfl)) (neg h 0 0 5 90 rfl)) (neg h 0 32 65 6 rfl)) (neg h 0 32 65 26 rfl)))))))) (neg h 1 66 36 24 rfl)) (neg h 1 66 4 24 rfl)) (neg h 0 0 57 66 rfl))))) (ends hn))) endbit) rfl
  have s2896 := weaken (e:=0x200000002) (f:=0x80000000c0000000000000000010000)
    (res 49 (res 17 (pos h 2 1 16 32 rfl) (neg h 0 16 1 74 rfl)) (neg h 0 16 33 74 rfl)) rfl
  have s2897 := weaken (e:=0x2000000000000000000000000000000) (f:=0x60000000040000000000000000000001)
    (res 127 (res 123 s2879 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 124 (res 33 (res 65 s2895 (res 58 (res 66 (res 102 s2881 (res 120 (res 68 (pos h 1 64 4 56 rfl) (res 103 (res 101 (pos h 0 64 37 2 rfl) (res 89 (res 91 (pos h 0 64 25 2 rfl) (res 1 (res 26 (res 16 (res 117 (pos h 0 16 101 10 rfl) (res 85 (pos h 0 16 69 42 rfl) (neg h 2 69 16 32 rfl))) s2896) (neg h 0 0 65 26 rfl)) (neg h 0 0 1 90 rfl))) (neg h 1 65 36 24 rfl))) (neg h 0 68 1 34 rfl))) s2887)) s2880) (neg h 0 0 65 58 rfl))) (neg h 0 0 33 90 rfl)) s2873)) (ends hn)) s2733)) endbit) rfl
  have s2898 := weaken (e:=0x4000000040000000000000000010000) (f:=1)
    (res 127 (res 63 topbit (res 21 (pos h 0 16 5 106 rfl) (res 53 (pos h 0 16 37 74 rfl) (res 42 (res 10 (pos h 2 10 80 32 rfl) (neg h 0 0 53 10 rfl)) (neg h 0 0 21 42 rfl))))) endbit) rfl
  have s2899 := weaken (e:=0x200000002) (f:=0x8000000080000000000000000000401)
    (res 81 (res 113 (pos h 2 1 80 32 rfl) (neg h 0 0 113 10 rfl)) (neg h 0 0 81 10 rfl)) rfl
  have s2900 := weaken (e:=0x4000000060000040000000200000002) (f:=0x28000000000000000000000000000001)
    (res 63 topbit (res 127 (res 64 (res 91 (pos h 0 64 25 2 rfl) (res 102 (pos h 0 64 25 38 rfl) (res 16 s2898 (res 69 (pos h 0 64 5 58 rfl) (res 10 (res 42 (pos h 2 10 80 32 rfl) (res 21 (res 81 (res 111 (res 110 (pos h 0 64 17 46 rfl) (res 113 (pos h 2 1 80 32 rfl) (res 109 (pos h 0 64 45 2 rfl) (res 26 (res 106 (pos h 2 10 16 96 rfl) (res 17 (res 98 (res 93 (pos h 1 17 4 72 rfl) (res 77 (pos h 0 64 13 34 rfl) (neg h 2 77 16 32 rfl))) (neg h 1 98 4 8 rfl)) (neg h 0 0 17 106 rfl))) (neg h 0 16 97 10 rfl))))) (neg h 0 0 69 42 rfl)) (neg h 0 0 81 42 rfl)) (neg h 0 0 21 42 rfl))) s2899))))) (ends hn)) endbit)) rfl
  have s2901 := weaken (e:=0x6000000060000040000000000000402) (f:=0x8000000000000000000000200000001)
    (res 127 (res 63 topbit (res 30 (res 64 (res 101 (pos h 0 64 37 26 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 42 (pos h 2 10 80 32 rfl) (res 21 (res 81 (res 111 (res 110 (pos h 0 64 17 46 rfl) (res 109 (pos h 0 64 45 2 rfl) (res 2 (res 41 (res 22 (pos h 1 2 20 8 rfl) (res 61 (pos h 1 1 20 40 rfl) (res 9 (pos h 2 9 80 32 rfl) (res 55 (res 20 (res 54 (pos h 0 20 1 34 rfl) (neg h 0 0 9 54 rfl)) (neg h 0 20 41 2 rfl)) (neg h 0 0 33 22 rfl))))) (neg h 1 33 68 8 rfl)) (neg h 1 2 68 40 rfl)))) (neg h 0 0 69 42 rfl)) (neg h 0 0 81 42 rfl)) (neg h 0 0 21 42 rfl)))))) (ends hn)) (neg h 0 0 33 30 rfl))) endbit) rfl
  have s2902 := weaken (e:=0x6000000060000040000000000000002) (f:=0x28000000000000000000000000000001)
    (res 127 (res 64 (res 91 (pos h 0 64 25 2 rfl) (res 101 (pos h 0 64 37 26 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 33 s2900 (res 103 (res 10 s2901 (res 43 (res 81 (res 113 (res 79 (res 111 (res 35 (pos h 1 35 68 8 rfl) (res 83 (pos h 0 64 17 2 rfl) (res 115 (pos h 0 64 49 2 rfl) (res 95 (pos h 2 79 16 32 rfl) (res 3 (res 87 (pos h 1 3 84 40 rfl) (neg h 1 83 4 8 rfl)) (neg h 2 3 80 32 rfl)))))) (neg h 0 0 101 10 rfl)) (neg h 0 0 69 10 rfl)) (neg h 0 0 113 10 rfl)) (neg h 0 0 81 10 rfl)) (neg h 0 0 33 10 rfl))) (neg h 0 0 33 70 rfl))))))) (ends hn)) endbit) rfl
  have s2903 := weaken (e:=0x40000000000000000) (f:=0x20000020000000200000000000000403)
    (res 64 (res 79 (res 111 (res 77 (pos h 0 64 13 2 rfl) (res 109 (pos h 0 64 45 2 rfl) (res 9 s2798 (neg h 1 1 68 8 rfl)))) (neg h 0 0 101 10 rfl)) (neg h 0 0 69 10 rfl)) (ends hn)) rfl
  have s2904 := weaken (e:=0) (f:=0x20002020000000200000000000000002)
    (res 9 s2798 (neg h 1 1 100 8 rfl)) rfl
  have s2905 := weaken (e:=0x4000000040000040000000000000000) (f:=0x20000000000000000000000000000003)
    (res 127 (res 64 (res 101 (pos h 0 64 37 26 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 10 (res 42 (pos h 2 10 80 32 rfl) (res 111 (res 109 (pos h 0 64 45 2 rfl) s2904) (neg h 0 0 69 42 rfl))) s2903))) (ends hn)) endbit) rfl
  have s2906 := weaken (e:=0x40000000000000000000000) (f:=0x28000000020000000000000000010001)
    (res 127 (res 64 (res 101 (pos h 0 64 37 26 rfl) (res 34 (res 65 (res 50 (res 91 (pos h 0 64 1 26 rfl) (res 2 (res 18 (pos h 2 2 16 32 rfl) (neg h 0 16 73 2 rfl)) (neg h 0 0 89 2 rfl))) (neg h 0 16 73 34 rfl)) (neg h 1 65 36 24 rfl)) (neg h 0 0 89 34 rfl))) (ends hn)) endbit) rfl
  have s2907 := weaken (e:=0x2000000020000000000000000000000) (f:=0x8000000080000000000000000040001)
    (res 105 (res 73 (pos h 2 73 16 32 rfl) (neg h 0 0 73 18 rfl)) (neg h 0 0 105 18 rfl)) rfl
  have s2908 := weaken (e:=0x2000000) (f:=0x60000020000000000004000000000001)
    (res 127 (res 123 s2879 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 73 (res 119 (res 118 (pos h 0 64 9 54 rfl) (res 85 (res 106 (pos h 0 64 21 42 rfl) (res 98 (pos h 0 64 21 34 rfl) (neg h 1 98 20 8 rfl))) s2830)) (neg h 0 0 69 50 rfl)) (neg h 0 0 73 50 rfl))) (ends hn)) s2733)) endbit) rfl
  have s2909 := weaken (e:=0x2000000000002000000000000000002) (f:=0x60000000000000000000000400000001)
    (res 127 (res 123 s2879 (res 122 (res 90 (res 16 s2898 (res 89 (res 66 s2902 (res 64 (res 118 (pos h 0 64 9 54 rfl) (res 105 (pos h 2 73 16 32 rfl) (res 74 (res 42 (res 106 (pos h 2 74 16 32 rfl) (res 117 (pos h 0 64 53 10 rfl) (res 10 (pos h 2 10 80 32 rfl) (res 17 (res 97 (res 113 (pos h 2 1 16 96 rfl) (neg h 0 0 113 10 rfl)) (neg h 1 97 20 8 rfl)) (neg h 0 0 17 106 rfl))))) (neg h 1 34 84 8 rfl)) (neg h 1 66 52 8 rfl)))) (ends hn))) s2906)) s2897) s2733)) endbit) rfl
  have s2910 := weaken (e:=0) (f:=0x40000400000002640000000400000021)
    (res 64 (res 110 (res 54 (res 111 (res 77 s2792 (res 65 (pos h 0 64 1 46 rfl) (neg h 1 65 4 8 rfl))) (neg h 0 0 5 106 rfl)) (neg h 1 34 20 72 rfl)) (neg h 1 66 4 40 rfl)) (ends hn)) rfl
  have s2911 := weaken (e:=0x2000000000000000000000002000002) (f:=0x60000000000000000000000400000001)
    (res 63 topbit (res 127 (res 123 s2879 (res 122 (res 90 (res 16 s2898 (res 89 (res 66 s2902 (res 64 (res 101 (pos h 0 64 37 26 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 29 (res 5 (pos h 1 1 4 24 rfl) (res 73 s2909 (res 106 (res 85 (pos h 0 64 21 42 rfl) (res 119 s2830 (neg h 0 0 85 34 rfl))) s2910))) (neg h 0 0 29 34 rfl))))) (ends hn))) s2906)) s2897) s2733)) endbit)) rfl
  have s2912 := weaken (e:=0x4000400040000002200000004000000) (f:=0x8000000000000000000000000000001)
    (res 63 topbit (res 74 (pos h 2 74 16 32 rfl) (res 10 (pos h 2 10 16 96 rfl) (res 49 (res 53 (pos h 1 49 4 8 rfl) (neg h 0 0 53 10 rfl)) (neg h 0 0 49 74 rfl))))) rfl
  have s2913 := weaken (e:=0x2000000000000000000000000000002) (f:=0x60000000080000000000000000000001)
    (res 127 (res 63 topbit (res 123 s2879 (res 122 (res 90 (res 16 s2898 (res 89 (res 66 s2902 (res 57 (res 64 (res 102 (pos h 0 64 25 38 rfl) (res 101 (pos h 0 64 37 26 rfl) (res 25 (res 18 (res 50 (res 34 (res 2 (pos h 2 2 16 32 rfl) (res 61 (res 26 (res 37 (pos h 1 1 36 24 rfl) (res 5 (pos h 1 1 4 56 rfl) (res 106 s2912 (res 17 (res 21 (pos h 1 17 4 40 rfl) (res 53 (pos h 1 17 36 8 rfl) (neg h 2 5 16 32 rfl))) (neg h 0 0 17 106 rfl))))) (neg h 1 2 100 24 rfl)) (neg h 0 0 61 2 rfl))) s2911) s2908) s2907) (neg h 0 0 25 66 rfl)))) (ends hn)) (neg h 0 0 57 66 rfl))) s2906)) s2897) s2733))) endbit) rfl
  have s2915 := weaken (e:=0x2000000000000000000000000000002) (f:=0x60000400000000000000000000000001)
    (res 127 (res 90 (res 64 (res 91 (res 65 (pos h 0 64 1 26 rfl) (res 123 s2879 (res 122 (res 16 s2898 (res 89 (res 88 (pos h 0 88 1 2 rfl) (res 66 s2902 (res 57 (res 101 (pos h 0 64 37 26 rfl) (res 70 (pos h 0 64 57 6 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 124 (res 110 (res 86 (res 81 (pos h 0 64 17 46 rfl) (res 40 (pos h 0 40 17 70 rfl) (res 120 (res 105 (pos h 0 64 41 22 rfl) (res 42 (res 68 (pos h 1 64 4 56 rfl) (res 109 (res 10 (pos h 2 10 80 32 rfl) (res 108 (res 111 (pos h 0 108 1 2 rfl) (neg h 0 0 101 10 rfl)) (neg h 1 0 68 40 rfl))) (neg h 1 65 4 40 rfl))) (neg h 0 0 81 42 rfl))) s2876))) (neg h 1 66 20 40 rfl)) (neg h 1 66 4 40 rfl)) s2873)))) (neg h 0 0 57 66 rfl)))) s2906)) s2733))) s2913) (ends hn)) s2897) endbit) rfl
  have s2916 := weaken (e:=0x2000000000000000000000000000002) (f:=0x60000000000000000000000000000001)
    (res 127 (res 64 (res 123 s2879 (res 90 (res 122 (res 16 s2898 (res 89 (res 102 (pos h 0 64 25 38 rfl) (res 66 s2902 (res 57 (res 106 (res 74 (pos h 2 74 16 32 rfl) (res 49 (res 118 (res 110 (res 32 (pos h 0 32 17 78 rfl) (res 48 (pos h 0 48 9 70 rfl) (neg h 2 0 16 32 rfl))) (neg h 1 66 36 8 rfl)) (neg h 1 66 52 8 rfl)) (neg h 0 0 49 74 rfl))) s2915) (neg h 0 0 57 66 rfl)))) s2906)) s2733) s2897)) (ends hn)) endbit) rfl
  have s2917 := weaken (e:=0x2000000000000000000000000000000) (f:=0x60000000000000000000000000000001)
    (res 127 (res 123 s2879 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 90 (res 101 (pos h 0 64 37 26 rfl) (res 16 s2898 (res 89 (res 102 (pos h 0 64 25 38 rfl) (res 1 s2916 (res 103 (res 109 (res 66 s2905 (res 82 (pos h 0 64 45 18 rfl) (res 67 (res 41 (res 91 (pos h 1 67 36 24 rfl) (res 9 (pos h 2 9 80 32 rfl) (neg h 0 0 9 82 rfl))) (neg h 0 0 41 82 rfl)) (neg h 0 0 1 66 rfl)))) s2904) (neg h 0 0 1 102 rfl)))) s2906))) s2897)) (ends hn)) s2733)) endbit) rfl
  have s2918 := weaken (e:=0x40000000000000000000000) (f:=0x60000000000000000000000000000003)
    (res 63 topbit (res 127 (res 123 s2879 (res 122 (res 16 s2898 (res 89 (res 121 s2917 (res 18 (res 64 (res 62 (res 5 (res 24 (pos h 0 24 65 38 rfl) (res 54 (res 26 (pos h 1 18 36 8 rfl) (neg h 0 24 97 2 rfl)) s2823)) (neg h 1 1 4 120 rfl)) (neg h 0 0 1 62 rfl)) (ends hn)) (neg h 0 16 105 2 rfl))) s2906)) s2733)) endbit)) rfl
  have s2919 := weaken (e:=0x4000000040000000000000000020002) (f:=0x2a000000000000000000000000000001)
    (res 127 (res 64 (res 101 (pos h 0 64 37 26 rfl) (res 97 (res 113 (pos h 2 1 16 96 rfl) (res 117 (res 74 (pos h 0 64 53 10 rfl) (res 112 (pos h 0 112 5 10 rfl) (res 80 (pos h 0 80 37 10 rfl) (res 49 (res 32 (res 33 (pos h 2 1 16 32 rfl) (res 37 (pos h 0 32 5 90 rfl) (neg h 1 33 4 88 rfl))) (neg h 2 0 80 32 rfl)) (neg h 0 0 49 74 rfl))))) (neg h 1 113 4 8 rfl))) (neg h 1 97 4 24 rfl))) (ends hn)) endbit) rfl
  have s2920 := weaken (e:=0x40000000000000000000000) (f:=0x60000000000000000000000000000001)
    (res 127 (res 123 s2879 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 121 s2917 (res 65 (res 91 (pos h 0 64 1 26 rfl) (res 1 (res 17 s2919 (res 106 (res 74 (pos h 2 74 16 32 rfl) (neg h 0 0 17 74 rfl)) (neg h 0 0 17 106 rfl))) s2918)) (neg h 1 65 4 56 rfl)))) (ends hn)) s2733)) endbit) rfl
  have s2921 := weaken (e:=2) (f:=0x60200000000000000000000000000001)
    (res 127 (res 123 s2879 (res 90 s2920 (res 33 (res 121 s2917 (res 64 (res 122 (res 113 (res 81 (pos h 2 1 80 32 rfl) (res 85 (res 89 (res 80 (pos h 0 80 5 42 rfl) (res 102 (pos h 0 64 25 38 rfl) (res 91 (res 66 (pos h 0 64 25 2 rfl) (neg h 1 66 36 24 rfl)) (neg h 0 80 1 10 rfl)))) (neg h 1 81 36 8 rfl)) (neg h 1 81 4 40 rfl))) (neg h 1 113 4 8 rfl)) s2733) (ends hn))) (neg h 0 0 33 90 rfl)))) endbit) rfl
  have s2922 := weaken (e:=2) (f:=0x60000000000000000000000000000001)
    (res 127 (res 123 s2879 (res 90 s2920 (res 33 (res 121 s2917 (res 64 (res 122 (res 117 (res 74 (pos h 0 64 53 10 rfl) (res 112 (pos h 0 112 5 10 rfl) (res 49 (res 17 (pos h 2 1 16 32 rfl) (res 106 (res 21 (res 96 (pos h 0 96 21 10 rfl) (res 16 (pos h 0 16 5 106 rfl) (neg h 2 0 16 96 rfl))) (neg h 1 17 4 104 rfl)) (neg h 0 0 17 106 rfl))) (neg h 0 0 49 74 rfl)))) s2921) s2733) (ends hn))) (neg h 0 0 33 90 rfl)))) endbit) rfl
  have s2923 := weaken (e:=0) (f:=0x60000000000000000000000000000001)
    (res 63 topbit (res 127 (res 123 s2879 (res 122 (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 121 s2917 (res 2 (res 90 s2920 (res 88 (res 93 (pos h 0 88 5 34 rfl) (res 1 s2922 (res 62 (res 5 (res 91 (res 25 (res 54 (res 10 (pos h 1 2 52 8 rfl) (res 53 (res 113 (res 8 (res 48 (pos h 0 48 5 74 rfl) (res 78 (pos h 0 64 49 14 rfl) (res 13 (pos h 0 8 5 114 rfl) (res 110 (pos h 0 8 17 102 rfl) (res 74 (pos h 0 8 17 66 rfl) (res 50 (res 45 (res 94 (res 72 (res 58 (pos h 1 50 4 8 rfl) (res 40 (pos h 0 40 5 82 rfl) (res 105 (pos h 0 72 33 22 rfl) (neg h 0 40 65 18 rfl)))) (neg h 0 72 49 2 rfl)) (neg h 2 78 16 32 rfl)) (neg h 2 13 80 32 rfl)) (neg h 0 48 73 2 rfl))))))) (neg h 0 8 113 2 rfl)) (neg h 0 0 113 10 rfl)) (neg h 0 0 53 10 rfl))) s2823) (neg h 1 1 68 24 rfl)) (neg h 0 0 1 90 rfl)) (neg h 1 1 4 120 rfl)) (neg h 0 0 1 62 rfl)))) (neg h 0 88 33 2 rfl))) (neg h 0 0 121 2 rfl)))) (ends hn)) s2733)) endbit)) rfl
  have s2924 := weaken (e:=0x4000000000000010000000000000001) (f:=0x2a000000040070000000000000000000)
    (res 63 topbit (res 127 (res 5 (pos h 0 0 5 122 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 65 (res 62 (pos h 0 0 65 62 rfl) (res 4 (res 88 (res 93 (pos h 0 88 5 34 rfl) (res 109 (res 95 (res 18 (pos h 0 0 109 18 rfl) (res 22 (pos h 0 4 105 18 rfl) (res 94 (pos h 0 64 1 30 rfl) (neg h 1 18 4 72 rfl)))) (neg h 0 76 17 2 rfl)) (neg h 2 77 16 32 rfl))) (neg h 0 88 33 2 rfl)) (neg h 0 4 1 58 rfl))) (neg h 1 65 4 56 rfl)))) endbit)) rfl
  have s2925 := weaken (e:=0x14000000000001010000000000000001) (f:=0x2a000000000000000000000000000000)
    (res 127 (res 63 topbit (res 5 (pos h 0 0 5 122 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 65 (res 62 (pos h 0 0 65 62 rfl) (res 4 (res 1 (res 77 (pos h 0 72 5 50 rfl) (res 52 (pos h 1 0 52 72 rfl) (res 76 (pos h 1 0 4 72 rfl) (res 53 (res 48 (pos h 0 48 5 74 rfl) (res 78 (pos h 0 4 49 74 rfl) (res 49 (res 90 (res 37 (pos h 0 0 37 90 rfl) (res 16 (pos h 0 16 37 74 rfl) (res 33 (res 17 (pos h 2 1 16 32 rfl) (neg h 0 16 1 46 rfl)) (neg h 1 33 4 88 rfl)))) s2924) (neg h 0 48 1 14 rfl)))) (neg h 0 52 1 10 rfl))))) (neg h 1 1 4 120 rfl)) (neg h 0 4 1 58 rfl))) (neg h 1 65 4 56 rfl))))) endbit) rfl
  have s2926 := weaken (e:=0x40004030000000000000003) (f:=0x2a000000000000000000000000000000)
    (res 127 (res 37 (pos h 0 0 37 90 rfl) (res 91 (pos h 0 64 1 26 rfl) (res 33 s2749 (neg h 1 33 4 88 rfl)))) endbit) rfl
  have s2927 := weaken (e:=0x10000000000000000) (f:=0x62000000000000000000000000000000)
    (res 127 (res 63 topbit (res 123 s2879 (res 122 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 1 (res 124 (res 69 (pos h 0 64 5 58 rfl) (res 65 (res 62 (pos h 0 0 65 62 rfl) (res 72 s2925 (res 74 (res 53 (pos h 0 0 53 74 rfl) (res 49 (res 52 (res 90 s2926 (res 88 (res 105 (res 16 (pos h 1 16 36 72 rfl) (res 54 (res 32 (pos h 0 32 73 22 rfl) (res 17 (res 33 (pos h 2 1 16 32 rfl) (neg h 0 32 1 30 rfl)) (neg h 0 16 1 46 rfl))) s2762)) (neg h 0 72 33 18 rfl)) (neg h 0 88 33 2 rfl))) (neg h 0 52 1 10 rfl)) (neg h 1 49 4 72 rfl))) (neg h 0 72 49 2 rfl)))) (neg h 1 65 4 56 rfl))) s2873) (neg h 1 1 4 120 rfl))) s2923) s2733))) endbit) rfl
  have s2928 := weaken (e:=3) (f:=0x2a000000020001000000000000000000)
    (res 127 (res 74 (res 106 (res 53 (pos h 0 0 53 74 rfl) (res 75 (pos h 0 0 1 74 rfl) (res 107 (pos h 0 0 1 106 rfl) (res 17 (res 91 (pos h 0 0 17 74 rfl) (neg h 2 75 16 32 rfl)) (neg h 1 17 36 72 rfl))))) (neg h 0 72 17 34 rfl)) (neg h 0 72 49 2 rfl)) endbit) rfl
  have s2929 := weaken (e:=0x14000000000000000000000000000001) (f:=0x2a000000040000002000000000000000)
    (res 63 topbit (res 127 (res 5 (pos h 0 0 5 122 rfl) (res 1 (res 88 (res 93 (pos h 0 88 5 34 rfl) (res 36 (pos h 1 0 36 88 rfl) (res 38 (res 89 (pos h 0 0 89 38 rfl) (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 52 (pos h 1 0 52 72 rfl) (res 109 (res 54 (res 18 (pos h 0 0 109 18 rfl) (res 73 (pos h 0 0 73 54 rfl) (res 105 (res 22 (pos h 0 0 105 22 rfl) (res 94 (pos h 0 72 33 22 rfl) (neg h 1 18 4 72 rfl))) (neg h 2 73 16 32 rfl)))) (neg h 0 52 9 2 rfl)) (neg h 2 77 16 32 rfl)))) s2928)) (neg h 0 36 25 2 rfl)))) (neg h 0 88 33 2 rfl)) (neg h 1 1 4 120 rfl))) endbit)) rfl
  have s2930 := weaken (e:=0) (f:=0x62000000000000000000000000000000)
    (res 127 (res 123 s2879 (res 122 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 124 (res 1 (res 64 s2927 (res 66 (res 61 (pos h 0 0 61 66 rfl) (res 90 (res 37 (pos h 0 0 37 90 rfl) (res 109 (res 91 (pos h 0 0 1 90 rfl) (res 33 (res 72 (pos h 0 72 37 18 rfl) (res 74 s2749 (neg h 0 72 49 2 rfl))) (neg h 1 33 4 88 rfl))) s2751)) s2929)) (neg h 0 64 57 2 rfl))) (neg h 1 1 4 120 rfl)) s2873)) s2923) s2733)) endbit) rfl
  have s2931 := weaken (e:=0x4000000040000000000000000010000) (f:=0x2000000020)
    (res 127 (res 21 (pos h 0 16 5 106 rfl) (res 53 (pos h 0 16 37 74 rfl) (neg h 2 5 16 32 rfl))) endbit) rfl
  have s2932 := weaken (e:=0x40000000000000000000002) (f:=0x60000000000000000020000000040000)
    (res 127 (res 123 s2879 (res 122 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 16 s2931 (res 21 (res 55 (res 106 (pos h 0 0 21 106 rfl) (res 54 (pos h 0 0 1 54 rfl) (res 34 (pos h 0 0 21 34 rfl) (neg h 1 34 20 72 rfl)))) (neg h 0 16 37 2 rfl)) (neg h 2 5 16 32 rfl))))) s2923) s2733)) endbit) rfl
  have s2933 := weaken (e:=0x2000040000000000000000000002) (f:=0x60000200000001000040000000000000)
    (res 63 topbit (res 127 (res 0 (res 91 (pos h 0 0 1 90 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 123 s2879 (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 16 s2931 (res 89 (res 61 (res 66 (pos h 0 0 61 66 rfl) (res 53 (res 74 (pos h 0 0 53 74 rfl) (res 118 (res 80 (pos h 0 80 9 38 rfl) (res 121 (res 112 (pos h 0 112 9 6 rfl) (res 104 (pos h 0 104 5 18 rfl) (res 64 s2781 (res 33 s2777 (res 96 (res 101 (pos h 0 96 5 26 rfl) s2778) (neg h 2 64 16 32 rfl)))))) s2930)) (neg h 1 66 52 8 rfl))) s2932)) (neg h 0 16 45 2 rfl)) (neg h 0 16 73 2 rfl))))) s2733)))) s2923) endbit)) rfl
  have s2934 := weaken (e:=0x2000040000000000000000200002) (f:=0x60000000000001000000000000000000)
    (res 63 topbit (res 127 (res 0 (res 18 (pos h 0 0 109 18 rfl) (res 123 s2879 (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 16 s2931 (res 61 (res 66 (pos h 0 0 61 66 rfl) (res 53 (res 74 (pos h 0 0 53 74 rfl) (res 118 (res 52 (pos h 0 52 9 66 rfl) (res 24 (pos h 0 24 37 66 rfl) (res 106 (pos h 0 0 21 106 rfl) (res 105 s2754 (res 86 (res 20 (pos h 0 20 41 66 rfl) (res 28 (res 94 (pos h 0 28 33 66 rfl) (res 54 (res 73 (pos h 0 0 73 54 rfl) (res 36 (pos h 0 36 73 18 rfl) (res 95 (res 4 (res 78 (pos h 0 4 17 74 rfl) (res 70 (pos h 0 4 57 66 rfl) (neg h 1 66 4 8 rfl))) (neg h 2 4 16 32 rfl)) (neg h 0 72 1 22 rfl)))) s2933)) (neg h 1 16 4 8 rfl))) (neg h 1 66 20 40 rfl)))))) (neg h 1 66 52 8 rfl))) s2932)) (neg h 0 16 45 2 rfl))))) s2733))) s2923) endbit)) rfl
  have s2935 := weaken (e:=0x2000040000000000000000000002) (f:=0x60000000000001000000000000000000)
    (res 63 topbit (res 127 (res 123 s2879 (res 122 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 16 s2931 (res 91 (pos h 0 0 1 90 rfl) (res 121 (res 18 (pos h 0 0 109 18 rfl) (res 61 (res 89 (res 66 (pos h 0 0 61 66 rfl) (res 53 (res 74 (pos h 0 0 53 74 rfl) (res 118 (res 112 (pos h 0 112 9 6 rfl) (res 80 (pos h 0 80 9 38 rfl) (res 119 (pos h 0 0 1 118 rfl) (res 21 s2934 (res 23 (res 114 (res 22 (pos h 0 0 1 22 rfl) (res 96 (pos h 0 96 13 18 rfl) (res 57 (res 113 (res 64 (res 70 (pos h 0 0 57 70 rfl) (res 78 (pos h 0 64 49 14 rfl) (neg h 1 66 4 8 rfl))) (neg h 2 64 16 32 rfl)) (neg h 0 16 97 6 rfl)) (neg h 0 16 41 6 rfl)))) (neg h 0 16 5 98 rfl)) (neg h 0 16 5 2 rfl)))))) (neg h 1 66 52 8 rfl))) s2932)) (neg h 0 16 73 2 rfl)) (neg h 0 16 45 2 rfl))) s2930))))) s2923) s2733)) endbit)) rfl
  have s2936 := weaken (e:=0x40000000000000000000002) (f:=0x60000000000001000000000000000000)
    (res 127 (res 123 s2879 (res 122 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 16 s2931 (res 109 s2935 (res 64 (res 105 (res 54 (res 22 (pos h 0 0 105 22 rfl) (res 32 (pos h 0 32 73 22 rfl) (res 55 (pos h 0 0 1 54 rfl) s2782))) s2781) s2776) s2751))))) s2923) s2733)) endbit) rfl
  have s2937 := weaken (e:=0x800000000000000000000003) (f:=0x20002000040000000000000000400040)
    (res 94 (pos h 0 0 1 94 rfl) (res 18 (res 2 (res 77 (pos h 0 0 77 18 rfl) (res 93 (pos h 0 0 93 2 rfl) (neg h 2 77 16 32 rfl))) (neg h 1 2 4 88 rfl)) (neg h 1 18 4 72 rfl))) rfl
  have s2938 := weaken (e:=0x40001) (f:=0x8000800c40001000000000000000040)
    (res 2 (res 73 s2755 (neg h 0 72 1 22 rfl)) (neg h 1 2 4 88 rfl)) rfl
  have s2939 := weaken (e:=0x600000000000000000000050004) (f:=0x60002000040000000000000000000000)
    (res 127 (res 0 (res 22 (pos h 0 0 105 22 rfl) (res 123 s2879 (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 64 (res 69 (pos h 0 64 5 58 rfl) (res 54 (res 85 (pos h 0 64 21 42 rfl) (res 89 (pos h 0 16 73 38 rfl) (res 32 (pos h 0 32 73 22 rfl) (res 38 s2767 s2765)))) s2762)) s2756)) s2733))) s2923) endbit) rfl
  have s2940 := weaken (e:=0x40002) (f:=0x60002000000001000000000000000000)
    (res 63 topbit (res 127 (res 0 (res 90 s2936 (res 121 (res 6 (pos h 0 0 121 6 rfl) (res 123 s2879 (res 105 (res 22 (pos h 0 0 105 22 rfl) (res 95 s2937 (res 77 (res 50 (pos h 0 0 77 50 rfl) (res 106 (res 21 (pos h 0 0 21 106 rfl) (res 16 (res 107 (pos h 0 0 1 106 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 94 (res 88 (pos h 0 88 33 6 rfl) (res 93 (res 34 (pos h 0 0 93 34 rfl) (res 2 s2939 (res 38 (res 39 (pos h 0 0 1 38 rfl) (res 32 (pos h 0 32 89 6 rfl) (res 4 (pos h 0 4 89 34 rfl) (res 45 (res 37 (res 82 (pos h 0 0 45 82 rfl) (res 55 (pos h 0 0 37 18 rfl) (res 114 (res 54 (res 64 (pos h 0 64 13 50 rfl) s2752) (neg h 0 4 1 50 rfl)) (neg h 2 2 80 32 rfl)))) (neg h 0 32 5 2 rfl)) (neg h 0 32 13 18 rfl))))) (neg h 1 2 36 88 rfl)))) (neg h 0 88 5 2 rfl))) s2938)) s2733)) (neg h 0 16 5 74 rfl))) s2754)) (neg h 0 72 5 18 rfl)))) (neg h 0 72 33 18 rfl)))) s2930)) s2923) endbit)) rfl
  have s2941 := weaken (e:=2) (f:=0x60002000000001000000000000000000)
    (res 127 (res 0 (res 123 s2879 (res 90 s2936 (res 105 (res 106 (res 21 (pos h 0 0 21 106 rfl) (res 22 (pos h 0 0 105 22 rfl) (res 121 (res 6 (pos h 0 0 121 6 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 95 s2937 (res 16 (res 18 s2940 (res 54 (res 94 (res 64 (res 55 (pos h 0 0 1 54 rfl) (res 89 (pos h 0 16 73 38 rfl) (res 32 (pos h 0 32 73 22 rfl) (res 49 (pos h 0 16 33 78 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 38 s2767 (neg h 0 32 17 6 rfl))))))) s2752) (neg h 1 18 4 72 rfl)) (neg h 1 18 36 72 rfl))) (neg h 0 16 5 74 rfl)))) s2733)) s2930))) s2754) (neg h 0 72 33 18 rfl)))) s2923) endbit) rfl
  have s2942 := weaken (e:=2) (f:=0x60000000000001000000000000000000)
    (res 63 topbit (res 127 (res 0 (res 123 s2879 (res 90 s2936 (res 105 (res 22 (pos h 0 0 105 22 rfl) (res 109 (res 18 (pos h 0 0 109 18 rfl) (res 54 (res 94 (res 36 (pos h 0 36 73 18 rfl) (res 32 (pos h 0 32 73 22 rfl) (res 33 (pos h 0 0 33 94 rfl) (res 62 (res 40 (pos h 0 40 65 22 rfl) (res 44 (pos h 0 44 65 18 rfl) (neg h 1 32 4 8 rfl))) (neg h 0 32 1 30 rfl))))) (neg h 1 18 4 72 rfl)) (neg h 1 18 36 72 rfl))) s2941)) (neg h 0 72 33 18 rfl)))) s2923) endbit)) rfl
  have s2943 := weaken (e:=0x2200000000000000000000000001) (f:=0x40000000040000000000000000000000)
    (res 63 topbit (res 127 (res 22 (pos h 0 0 105 22 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 54 (res 94 (res 36 (pos h 0 36 73 18 rfl) (res 32 (pos h 0 32 73 22 rfl) (res 33 (pos h 0 0 33 94 rfl) (res 62 (res 40 (pos h 0 40 65 22 rfl) (res 44 (pos h 0 44 65 18 rfl) (neg h 1 32 4 8 rfl))) (neg h 0 32 1 30 rfl))))) (neg h 1 18 4 72 rfl)) (neg h 1 18 36 72 rfl)))) endbit)) rfl
  have s2944 := weaken (e:=0x200000000000000000000000000) (f:=0x60000000040000000000000000040002)
    (res 63 topbit (res 127 (res 0 (res 109 s2943 (res 22 (pos h 0 0 105 22 rfl) (res 121 (res 123 s2879 (res 122 (res 54 (res 94 (res 64 (res 32 (pos h 0 32 73 22 rfl) (res 33 (pos h 0 0 33 94 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 62 (res 57 (res 41 (res 56 (pos h 0 56 65 6 rfl) (res 40 (pos h 0 40 65 22 rfl) (res 24 (pos h 0 24 33 70 rfl) (res 8 (pos h 0 8 33 86 rfl) (neg h 2 8 16 32 rfl))))) (neg h 1 1 68 40 rfl)) (neg h 1 1 68 56 rfl)) (neg h 0 32 1 30 rfl))))) s2752) (neg h 1 18 4 72 rfl)) (neg h 1 18 36 72 rfl)) s2733)) s2930))) s2923) endbit)) rfl
  have s2945 := weaken (e:=0x400000000000040000000040000) (f:=0x60002000000000000000000000000002)
    (res 127 (res 63 topbit (res 0 (res 21 (pos h 0 0 21 106 rfl) (res 123 s2879 (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 73 (pos h 0 0 73 54 rfl) (res 64 (res 77 (res 69 (pos h 0 64 5 58 rfl) (res 85 (pos h 0 64 21 42 rfl) (res 95 (pos h 0 0 77 18 rfl) (res 4 (pos h 0 4 73 50 rfl) (res 30 (res 14 (res 62 (res 46 (pos h 2 14 16 32 rfl) (neg h 0 4 17 42 rfl)) (neg h 0 4 1 58 rfl)) (neg h 0 4 81 10 rfl)) (neg h 0 4 65 26 rfl)))))) (neg h 1 1 4 72 rfl)) s2752))) s2733))) s2923)) endbit) rfl
  have s2946 := weaken (e:=0) (f:=0x60000000040001000000000000000000)
    (res 127 (res 1 s2942 (res 0 (res 121 (res 6 (pos h 0 0 121 6 rfl) (res 123 s2879 (res 122 (res 105 (res 22 (pos h 0 0 105 22 rfl) (res 106 (res 109 s2943 (res 18 (res 54 s2945 (res 64 s2762 (res 97 (res 2 s2756 (res 30 (pos h 0 0 97 30 rfl) (res 26 (res 10 (pos h 2 10 16 96 rfl) (neg h 1 2 20 8 rfl)) (neg h 1 2 4 24 rfl)))) (neg h 0 64 33 26 rfl)))) s2944)) s2754)) (neg h 0 72 33 18 rfl)) s2733))) s2930) s2923)) endbit) rfl
  have s2947 := weaken (e:=0) (f:=0x60002000000001000000000000000000)
    (res 127 (res 0 (res 90 (res 37 (pos h 0 0 37 90 rfl) (res 1 s2942 (res 123 s2879 (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 64 (res 105 (res 73 s2746 (neg h 1 1 36 72 rfl)) s2776) s2751)) s2733)))) s2946) s2923) endbit) rfl
  have s2948 := weaken (e:=0x200000000000000000000000000) (f:=0x60000000000001000000000000000000)
    (res 63 topbit (res 127 (res 90 (res 123 s2879 (res 122 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 16 s2931 (res 109 (res 18 (pos h 0 0 109 18 rfl) (res 61 (res 24 (pos h 0 24 37 66 rfl) (res 56 (pos h 0 56 5 66 rfl) (res 1 s2942 (res 73 s2746 (res 106 (res 77 (res 21 (pos h 0 0 21 106 rfl) (res 40 (pos h 0 40 21 66 rfl) (res 58 (res 8 (pos h 0 8 69 50 rfl) (neg h 2 8 16 32 rfl)) (neg h 0 16 5 42 rfl)))) (neg h 1 1 4 72 rfl)) s2754))))) (neg h 0 16 45 2 rfl))) s2947)))) s2923) s2733)) s2946) endbit)) rfl
  have s2949 := weaken (e:=0) (f:=0x60000000000001000000000000000000)
    (res 63 topbit (res 127 (res 123 s2879 (res 122 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 1 s2942 (res 90 (res 37 (pos h 0 0 37 90 rfl) (res 16 s2931 (res 109 (res 18 (pos h 0 0 109 18 rfl) (res 61 (res 66 (pos h 0 0 61 66 rfl) (res 56 (pos h 0 56 5 66 rfl) (res 24 (pos h 0 24 37 66 rfl) (res 105 s2948 (res 21 (res 106 (pos h 0 0 21 106 rfl) (res 86 (res 41 (pos h 0 0 41 86 rfl) (res 45 (res 8 (pos h 0 8 37 82 rfl) (res 40 (pos h 0 40 5 82 rfl) (neg h 2 8 16 32 rfl))) (neg h 1 1 4 40 rfl))) (neg h 1 66 20 40 rfl))) (neg h 1 1 20 104 rfl)))))) (neg h 0 16 45 2 rfl))) s2947))) s2946))) s2923) s2733)) endbit)) rfl
  have s2950 := weaken (e:=0x40000000000000000000000) (f:=0x60000000000000000000000000000000)
    (res 63 topbit (res 127 (res 123 s2879 (res 122 (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 54 (res 109 (pos h 0 72 37 18 rfl) (res 73 (pos h 0 0 73 54 rfl) (res 64 (res 93 (res 69 (pos h 0 64 5 58 rfl) (res 34 (pos h 0 0 93 34 rfl) (res 106 (pos h 0 72 21 34 rfl) (res 20 (pos h 0 20 73 34 rfl) (res 65 (res 62 (pos h 0 0 65 62 rfl) (res 4 (res 21 (res 38 s2766 (res 110 (pos h 0 4 17 106 rfl) (neg h 1 34 4 72 rfl))) (neg h 0 20 1 42 rfl)) (neg h 0 4 1 58 rfl))) (neg h 1 65 4 8 rfl)))))) (neg h 2 77 16 32 rfl)) s2752))) s2775)) s2923)) s2949) s2733)) endbit)) rfl
  have s2951 := weaken (e:=0x200000) (f:=0x60002000000000000000000000000000)
    (res 127 (res 63 topbit (res 123 s2879 (res 122 (res 16 (pos h 0 16 5 106 rfl) (res 90 s2950 (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 0 (res 121 (res 6 (pos h 0 0 121 6 rfl) (res 5 (pos h 0 0 5 122 rfl) (res 54 (res 93 (res 73 (pos h 0 0 73 54 rfl) (res 64 (res 20 (pos h 0 20 73 34 rfl) (res 1 (res 69 (pos h 0 64 5 58 rfl) (res 105 (res 22 (pos h 0 0 105 22 rfl) (res 94 (pos h 0 72 33 22 rfl) (res 57 (res 95 s2937 (res 61 (res 17 (pos h 1 17 4 40 rfl) (neg h 0 16 1 78 rfl)) (neg h 0 20 41 2 rfl))) (neg h 0 16 41 6 rfl)))) s2773)) (neg h 1 1 4 72 rfl))) s2752)) (neg h 2 77 16 32 rfl)) s2753))) s2930) s2923)) s2949))) s2733))) endbit) rfl
  have s2952 := weaken (e:=0x200000) (f:=0x60000000000000000000000000000000)
    (res 63 topbit (res 127 (res 90 s2950 (res 123 s2879 (res 122 (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 121 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 16 (pos h 0 16 5 106 rfl) (res 49 (res 109 (res 18 (pos h 0 0 109 18 rfl) (res 105 s2943 (res 54 (res 61 (res 69 (res 73 (pos h 0 0 73 54 rfl) (res 48 (pos h 0 48 73 6 rfl) (res 66 (pos h 0 0 61 66 rfl) (res 58 (pos h 0 0 69 58 rfl) (res 1 (res 102 (res 53 (res 9 (pos h 1 1 52 8 rfl) (res 41 (pos h 1 1 20 40 rfl) (res 25 (pos h 0 0 25 102 rfl) (res 57 (pos h 1 49 4 8 rfl) (neg h 2 9 16 32 rfl))))) (neg h 0 48 5 10 rfl)) (neg h 1 66 36 24 rfl)) (neg h 1 1 4 72 rfl)))))) s2773) (neg h 0 16 45 2 rfl)) (neg h 1 18 36 72 rfl)))) s2951) (neg h 0 16 33 74 rfl)))) s2923) s2930)) s2949) s2733))) endbit)) rfl
  have s2953 := weaken (e:=0x2000000000000000000000000000) (f:=0x60000400000000000000000000000000)
    (res 63 topbit (res 127 (res 21 s2952 (res 90 s2950 (res 123 s2879 (res 122 (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 121 (res 0 (res 5 (pos h 0 0 5 122 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 105 s2943 (res 54 (res 1 (res 69 (res 48 (pos h 0 48 73 6 rfl) (res 41 (pos h 1 1 68 40 rfl) (res 64 (pos h 0 64 5 58 rfl) (res 58 (pos h 0 0 69 58 rfl) (res 8 (res 81 (res 97 (res 113 (res 16 (res 13 (pos h 0 8 5 114 rfl) (res 65 (pos h 2 65 16 32 rfl) (res 110 (res 62 (pos h 0 16 65 46 rfl) s2736) s2702))) (neg h 0 16 5 42 rfl)) (neg h 0 48 65 10 rfl)) (neg h 0 64 33 26 rfl)) (neg h 0 64 17 42 rfl)) (neg h 0 8 33 82 rfl)))))) s2773) (neg h 1 1 20 104 rfl)) (neg h 1 18 36 72 rfl))))) s2923) s2930)) s2949) s2733)))) endbit)) rfl
  have s2954 := weaken (e:=0) (f:=0x60002000000000000000000000000000)
    (res 63 topbit (res 127 (res 21 s2952 (res 123 s2879 (res 122 (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 0 (res 54 (res 93 (res 73 (pos h 0 0 73 54 rfl) (res 64 (res 20 (pos h 0 20 73 34 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 62 (res 65 (pos h 0 0 65 62 rfl) (neg h 1 65 4 8 rfl)) (neg h 0 20 1 42 rfl)))) s2752)) (neg h 2 77 16 32 rfl)) s2753) s2923)) s2949) s2733))) endbit)) rfl
  have s2955 := weaken (e:=0) (f:=0x68000000000000000000000000000000)
    (res 127 (res 122 (res 0 (res 72 (res 77 (pos h 0 72 5 50 rfl) (res 90 s2950 (res 21 s2952 (res 109 (res 18 (pos h 0 0 109 18 rfl) (res 105 s2943 (res 106 (res 54 (res 1 (res 69 (res 107 (pos h 0 0 1 106 rfl) (res 73 (pos h 0 0 73 54 rfl) (res 64 (pos h 0 64 5 58 rfl) (res 66 (res 82 (res 114 (res 98 (pos h 2 66 16 32 rfl) (neg h 0 64 9 34 rfl)) (neg h 0 64 9 50 rfl)) (neg h 0 64 41 18 rfl)) (neg h 0 64 41 2 rfl))))) s2773) (neg h 1 1 20 104 rfl)) (neg h 1 18 36 72 rfl)) s2953))) s2954)))) s2949) s2923) s2733) endbit) rfl
  have s2956 := weaken (e:=0) (f:=0x60000000000000000000000000000000)
    (res 123 s2879 s2955) rfl
  have s2957 := weaken (e:=0x2000000000000000000000000000) (f:=0x48000000000002000400000000040004)
    (res 127 (res 125 (res 8 (res 86 (res 70 (res 10 (pos h 0 8 117 2 rfl) (res 26 (pos h 0 8 101 18 rfl) (res 118 (res 102 (pos h 2 70 16 32 rfl) (neg h 1 2 100 24 rfl)) (neg h 1 2 116 8 rfl)))) (neg h 1 2 68 56 rfl)) (neg h 1 18 68 40 rfl)) (neg h 0 8 65 50 rfl)) s2956) endbit) rfl
  have s2958 := weaken (e:=0x2000000000000040000000000001) (f:=0x48000000000020000000000000000020)
    (res 63 topbit (res 127 (res 18 (pos h 0 0 109 18 rfl) (res 125 (res 2 (pos h 0 0 125 2 rfl) (res 73 (pos h 0 0 73 54 rfl) (res 36 (pos h 0 36 73 18 rfl) (res 58 (res 69 (pos h 0 0 69 58 rfl) (res 65 (res 62 (pos h 0 0 65 62 rfl) (res 4 (res 37 (res 22 (pos h 0 4 105 18 rfl) (res 90 (pos h 0 0 37 90 rfl) (res 94 (pos h 0 4 33 90 rfl) (neg h 1 18 4 72 rfl)))) (neg h 0 36 1 26 rfl)) (neg h 0 4 1 58 rfl))) (neg h 1 65 4 8 rfl))) s2957)))) s2956)) endbit)) rfl
  have s2959 := weaken (e:=0x24002000040000000000000000000000) (f:=0)
    (res 127 (res 104 (pos h 0 104 5 18 rfl) (res 120 (pos h 0 120 5 2 rfl) (res 88 (pos h 0 88 37 2 rfl) (res 72 (pos h 0 72 37 18 rfl) (neg h 2 72 16 32 rfl))))) endbit) rfl
  have s2960 := weaken (e:=0x4002000000000000000000000000001) (f:=0x48000000000000000000000000000000)
    (res 127 (res 18 (pos h 0 0 109 18 rfl) (res 125 (res 5 (pos h 0 0 5 122 rfl) (res 90 s2959 (res 105 s2943 (res 54 (res 72 (res 77 (pos h 0 72 5 50 rfl) s2958) (neg h 0 72 33 18 rfl)) (neg h 1 18 36 72 rfl))))) s2956)) endbit) rfl
  have s2961 := weaken (e:=0x2000000000000000000000000001) (f:=0x48000000000000000000000000200000)
    (res 127 (res 63 topbit (res 125 (res 2 (pos h 0 0 125 2 rfl) (res 18 (pos h 0 0 109 18 rfl) (res 122 s2960 (res 6 (res 4 s2721 (res 22 (res 90 (res 121 (pos h 0 0 121 6 rfl) (res 46 (res 20 (pos h 0 20 105 2 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 16 (res 62 (res 30 (res 53 (pos h 0 16 37 74 rfl) (res 14 (pos h 2 14 16 32 rfl) (neg h 0 4 49 10 rfl))) (neg h 0 4 33 26 rfl)) (neg h 0 20 1 42 rfl)) (neg h 0 16 105 2 rfl)))) (neg h 0 4 17 42 rfl))) s2870) (neg h 1 18 4 104 rfl))) (neg h 1 2 4 120 rfl))))) s2956)) endbit) rfl
  have s2962 := weaken (e:=1) (f:=0x4c000000000000000000000000240000)
    (res 127 (res 63 topbit (res 125 (res 2 (pos h 0 0 125 2 rfl) (res 6 (res 22 (res 90 (res 121 (pos h 0 0 121 6 rfl) (res 4 (pos h 0 4 121 2 rfl) (res 20 (pos h 0 20 105 2 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 16 (res 46 (res 62 (res 30 (res 53 (pos h 0 16 37 74 rfl) (res 14 (pos h 2 14 16 32 rfl) (neg h 0 4 49 10 rfl))) (neg h 0 4 33 26 rfl)) (neg h 0 20 1 42 rfl)) (neg h 0 4 17 42 rfl)) (neg h 0 16 105 2 rfl)))))) s2870) (neg h 1 18 4 104 rfl)) (neg h 1 2 4 120 rfl))) s2956)) endbit) rfl
  have s2963 := weaken (e:=0x40000000000000000000001) (f:=0x48000000000000000000000000240000)
    (res 63 topbit (res 127 (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 125 (res 2 (pos h 0 0 125 2 rfl) (res 37 (pos h 0 0 37 90 rfl) (res 16 s2931 (res 53 (res 121 (res 58 (res 74 (pos h 0 0 53 74 rfl) (res 48 (pos h 0 48 5 74 rfl) (res 49 (pos h 1 49 4 72 rfl) (res 56 (pos h 0 56 69 2 rfl) (res 54 (res 62 (res 52 (pos h 0 52 73 2 rfl) (res 60 (pos h 0 60 65 2 rfl) (neg h 1 48 4 8 rfl))) (neg h 0 48 1 14 rfl)) (neg h 1 2 52 72 rfl)))))) (neg h 0 16 5 42 rfl)) (neg h 0 16 105 2 rfl)) (neg h 2 5 16 32 rfl))))) s2956)) s2962) endbit)) rfl
  have s2964 := weaken (e:=0x30000000000000000100000000000001) (f:=0x100010000000000000000000200000)
    (res 127 (res 63 topbit (res 58 (pos h 0 56 69 2 rfl) (res 68 (pos h 1 0 68 56 rfl) (res 16 (res 84 (pos h 1 16 68 40 rfl) (neg h 2 68 16 32 rfl)) (neg h 0 16 5 42 rfl))))) endbit) rfl
  have s2965 := weaken (e:=0x4000000000000004000000000000001) (f:=0x40002000000002000010001000240000)
    (res 127 (res 125 (res 120 (pos h 0 120 5 2 rfl) (res 2 (pos h 0 0 125 2 rfl) (res 65 (pos h 0 0 65 62 rfl) (res 60 (pos h 0 60 65 2 rfl) (res 101 (res 26 (pos h 0 0 101 26 rfl) (res 96 (pos h 0 96 5 26 rfl) (res 102 (res 118 (res 100 (pos h 0 100 25 2 rfl) (res 116 (pos h 0 116 9 2 rfl) (res 124 (res 56 s2964 (res 32 (res 48 (res 34 (pos h 0 32 93 2 rfl) (res 50 (pos h 0 48 77 2 rfl) (neg h 2 2 16 32 rfl))) (neg h 1 48 4 8 rfl)) (neg h 1 32 4 24 rfl))) (neg h 1 96 4 24 rfl)))) (neg h 1 18 100 8 rfl)) (neg h 1 2 100 24 rfl)))) (neg h 1 65 36 8 rfl)))))) s2956) endbit) rfl
  have s2966 := weaken (e:=1) (f:=0x48000000000000000000000000240000)
    (res 63 topbit (res 127 (res 109 s2961 (res 125 (res 2 (pos h 0 0 125 2 rfl) (res 122 (res 5 (pos h 0 0 5 122 rfl) (res 90 s2963 (res 38 (res 54 (res 36 (pos h 0 36 89 2 rfl) (res 73 (pos h 0 0 73 54 rfl) (res 52 (pos h 0 52 73 2 rfl) (res 62 s2965 (res 4 (res 37 (res 6 (pos h 0 4 121 2 rfl) (res 94 (pos h 0 4 33 90 rfl) (neg h 1 2 4 88 rfl))) (neg h 0 36 1 26 rfl)) (neg h 0 4 1 58 rfl)))))) (neg h 1 18 36 72 rfl)) (neg h 1 2 36 88 rfl)))) s2962)) s2956)) endbit)) rfl
  have s2968 := weaken (e:=0x20000000000000004000000000000000) (f:=0x8000000000000000110000000010000)
    (res 127 (res 60 (pos h 0 60 65 2 rfl) (res 24 (res 48 (res 26 (pos h 0 24 101 2 rfl) (res 113 (pos h 0 48 65 14 rfl) (neg h 0 16 97 10 rfl))) (neg h 1 48 4 8 rfl)) (neg h 1 16 36 8 rfl))) endbit) rfl
  have s2969 := weaken (e:=0x20000000000000000000000000000001) (f:=0x8000000000000000010000000210000)
    (res 63 topbit (res 127 (res 58 (res 56 (pos h 0 56 69 2 rfl) (res 2 (pos h 0 0 125 2 rfl) (res 62 s2968 (res 53 (res 20 (res 74 (pos h 0 0 53 74 rfl) (res 22 (pos h 0 20 105 2 rfl) (res 94 (pos h 0 20 33 74 rfl) (neg h 1 2 20 72 rfl)))) (neg h 0 20 1 42 rfl)) (neg h 0 52 1 10 rfl))))) (neg h 0 16 5 42 rfl)) endbit)) rfl
  have s2970 := weaken (e:=0x20000000000000000400000004000000) (f:=0x4040000000200004)
    (res 63 topbit (res 127 (res 20 (res 10 (res 22 (pos h 0 20 105 2 rfl) (res 42 (pos h 2 10 16 32 rfl) (neg h 1 2 20 40 rfl))) (neg h 1 2 52 8 rfl)) (neg h 0 20 1 42 rfl)) endbit)) rfl
  have s2971 := weaken (e:=1) (f:=0x48000000000000000000000000200000)
    (res 63 topbit (res 127 (res 125 (res 2 (pos h 0 0 125 2 rfl) (res 18 (res 16 (pos h 0 16 109 2 rfl) (res 58 (res 69 (pos h 0 0 69 58 rfl) (res 56 (pos h 0 56 69 2 rfl) (res 52 (res 54 (pos h 0 52 73 2 rfl) (res 74 (res 53 (pos h 0 0 53 74 rfl) (res 26 (res 101 (pos h 0 0 101 26 rfl) (res 62 (res 60 (pos h 0 60 65 2 rfl) (res 117 (pos h 0 52 65 10 rfl) (res 20 (res 85 (pos h 0 20 65 42 rfl) (neg h 2 69 16 32 rfl)) (neg h 1 16 4 40 rfl)))) s2970)) (neg h 0 16 37 10 rfl))) (neg h 1 2 52 72 rfl))) s2969))) (neg h 0 16 5 42 rfl))) s2966)) s2956) endbit)) rfl
  have s2972 := weaken (e:=1) (f:=0x48000000000000000040000000000000)
    (res 63 topbit (res 127 (res 125 (res 2 (pos h 0 0 125 2 rfl) (res 21 (res 106 (pos h 0 0 21 106 rfl) (res 22 (res 20 (pos h 0 20 105 2 rfl) (res 105 (pos h 0 0 105 22 rfl) (res 74 (res 34 (res 29 (res 53 (pos h 0 0 53 74 rfl) (res 32 (pos h 0 32 93 2 rfl) (res 98 (pos h 0 0 29 98 rfl) (res 50 (res 118 (res 119 (res 77 (pos h 0 0 77 50 rfl) (res 9 (pos h 0 0 9 118 rfl) (res 1 (pos h 0 0 1 118 rfl) (res 69 (pos h 0 0 69 50 rfl) (neg h 1 1 68 8 rfl))))) (neg h 0 32 21 66 rfl)) (neg h 1 98 20 8 rfl)) (neg h 0 32 73 18 rfl))))) (neg h 0 20 9 34 rfl)) (neg h 1 34 20 72 rfl)) (neg h 1 2 52 72 rfl)))) (neg h 1 2 20 104 rfl))) s2971)) s2956) endbit)) rfl
  have s2973 := weaken (e:=0x20000000000004000040000000200001) (f:=0x8000200000000000000000000100000)
    (res 127 (res 73 (pos h 0 0 73 54 rfl) (res 106 (pos h 0 0 21 106 rfl) (res 72 (pos h 0 72 53 2 rfl) (res 95 (pos h 0 0 21 74 rfl) (res 89 (res 90 (res 94 (res 16 (pos h 0 16 73 38 rfl) (res 88 (pos h 0 88 37 2 rfl) (res 92 (pos h 0 92 33 2 rfl) (neg h 1 16 4 72 rfl)))) (neg h 0 72 1 22 rfl)) (neg h 0 72 33 18 rfl)) (neg h 0 72 17 34 rfl)))))) endbit) rfl
  have s2974 := weaken (e:=0x20000000000000000000000000000000) (f:=0x20000000110000)
    (res 63 topbit (res 127 (res 30 (res 28 (pos h 0 28 97 2 rfl) (res 26 (res 24 (pos h 0 24 101 2 rfl) (neg h 1 16 4 8 rfl)) (neg h 0 16 37 10 rfl))) (neg h 0 20 33 10 rfl)) endbit)) rfl
  have s2975 := weaken (e:=0x20000000000000000000000000000001) (f:=0x30000000100000)
    (res 63 topbit (res 127 (res 62 (res 30 (res 65 (pos h 0 0 65 62 rfl) (res 97 (pos h 0 0 97 30 rfl) (res 16 (res 81 (pos h 0 16 65 46 rfl) (res 113 (pos h 0 16 97 14 rfl) (neg h 2 65 16 32 rfl))) s2974))) (neg h 0 20 33 10 rfl)) (neg h 0 52 1 10 rfl)) endbit)) rfl
  have s2978 := weaken (e:=1) (f:=0x8000600020006000000000000000004)
    (res 127 (res 72 (res 121 (res 78 (pos h 0 72 49 6 rfl) (res 6 (pos h 0 0 121 6 rfl) (neg h 1 2 4 72 rfl))) (neg h 2 73 16 32 rfl)) (neg h 0 72 17 34 rfl)) endbit) rfl
  have s2979 := weaken (e:=1) (f:=0x48000000000000000000000000000000)
    (res 127 (res 125 (res 2 (pos h 0 0 125 2 rfl) (res 21 (res 106 (pos h 0 0 21 106 rfl) (res 22 (res 105 (pos h 0 0 105 22 rfl) (res 20 (pos h 0 20 105 2 rfl) (res 54 (res 73 (pos h 0 0 73 54 rfl) (res 52 (pos h 0 52 73 2 rfl) (res 74 s2973 (res 53 (res 89 (res 38 (pos h 0 0 89 38 rfl) (res 110 (res 4 (pos h 0 4 17 106 rfl) (res 36 (pos h 0 36 17 74 rfl) (neg h 2 4 16 32 rfl))) (neg h 1 2 36 72 rfl))) s2978) s2975)))) s2972))) (neg h 1 2 20 104 rfl))) s2971)) s2956) endbit) rfl
  have s2980 := weaken (e:=0x24000000000000000004000000000000) (f:=0x200000000400000000000010005)
    (res 127 (res 107 (res 64 (res 66 (pos h 0 64 61 2 rfl) (res 48 (pos h 0 48 77 2 rfl) (res 32 (res 109 (pos h 0 32 77 18 rfl) (res 37 (pos h 0 32 5 90 rfl) (res 33 (res 111 (res 106 (pos h 0 32 1 74 rfl) (res 110 (pos h 0 32 1 78 rfl) (neg h 1 66 4 40 rfl))) (neg h 0 0 109 2 rfl)) (neg h 1 33 4 72 rfl)))) (neg h 2 0 16 32 rfl)))) (ends hn)) (neg h 0 0 105 2 rfl)) endbit) rfl
  have s2981 := weaken (e:=0) (f:=0x48000200000000000000000000000004)
    (res 63 topbit (res 127 (res 125 (res 0 s2979 (res 64 (res 121 (res 70 (pos h 0 64 57 6 rfl) (res 58 (res 56 (pos h 0 56 69 2 rfl) (res 66 (pos h 0 64 61 2 rfl) (res 122 (res 18 (res 16 (pos h 0 16 109 2 rfl) (res 50 s2980 (res 13 (res 73 (res 29 (res 32 (res 8 (pos h 0 8 5 114 rfl) (res 118 (pos h 0 64 9 54 rfl) (res 24 (pos h 0 24 5 98 rfl) (res 34 (pos h 0 32 93 2 rfl) (res 40 (res 42 (pos h 0 40 85 2 rfl) (neg h 1 34 84 8 rfl)) (neg h 2 8 16 32 rfl)))))) (neg h 0 32 73 18 rfl)) (neg h 0 16 13 34 rfl)) (neg h 0 0 73 50 rfl)) (neg h 0 0 13 50 rfl)))) (neg h 0 0 105 18 rfl)) (neg h 1 66 4 56 rfl)))) (neg h 1 2 68 56 rfl))) (neg h 0 0 121 2 rfl)) (ends hn))) s2956) endbit)) rfl
  have s2982 := weaken (e:=0) (f:=0x48000000000000000000000000000004)
    (res 127 (res 125 (res 0 s2979 (res 64 (res 66 (pos h 0 64 61 2 rfl) (res 121 (res 70 (pos h 0 64 57 6 rfl) (res 122 (res 120 (pos h 0 120 5 2 rfl) (res 105 (res 86 (pos h 0 64 41 22 rfl) (res 106 (res 104 (pos h 0 104 21 2 rfl) (res 94 s2862 (res 90 (res 74 (pos h 2 74 16 32 rfl) (neg h 1 66 20 8 rfl)) (neg h 1 66 4 24 rfl)))) (neg h 1 66 20 40 rfl))) s2981)) (neg h 1 66 4 56 rfl))) (neg h 0 0 121 2 rfl))) (ends hn))) s2956) endbit) rfl
  have s2984 := weaken (e:=0x20000200400000000200000000000000) (f:=0x1000100000000000000000000000001)
    (res 127 (res 63 topbit (res 92 (pos h 0 92 33 2 rfl) (res 72 (pos h 0 72 33 22 rfl) (res 24 (pos h 0 24 33 70 rfl) (res 20 (res 8 (res 22 (pos h 0 20 105 2 rfl) (res 41 (pos h 0 8 33 86 rfl) (neg h 0 0 41 22 rfl))) (neg h 2 8 16 96 rfl)) (neg h 1 0 20 72 rfl)))))) endbit) rfl
  have s2985 := weaken (e:=0x24000600000000000000000000000000) (f:=0x8000000000000000000000000000001)
    (res 127 (res 64 (res 85 (pos h 0 64 21 42 rfl) (res 104 (pos h 0 104 21 2 rfl) (res 86 (pos h 0 64 41 22 rfl) (res 66 (pos h 0 64 61 2 rfl) (res 57 (res 120 (pos h 0 120 5 2 rfl) (res 69 (pos h 0 64 5 58 rfl) (res 94 s2984 (res 74 (res 117 (pos h 0 64 53 10 rfl) (res 90 (pos h 2 74 16 32 rfl) (res 101 (res 33 (pos h 1 33 68 24 rfl) (neg h 0 0 33 90 rfl)) (neg h 2 69 16 32 rfl)))) (neg h 1 66 20 8 rfl))))) (neg h 0 0 57 66 rfl)))))) (ends hn)) endbit) rfl
  have s2986 := weaken (e:=0x200000000000000000000000000) (f:=0x48000000000000000000000000000000)
    (res 127 (res 63 topbit (res 2 (res 0 s2979 (res 125 (res 64 (res 66 (pos h 0 64 61 2 rfl) (res 57 (res 86 (pos h 0 64 41 22 rfl) (res 106 (res 122 s2985 (res 1 (res 70 (res 21 (pos h 1 1 20 104 rfl) (res 69 (pos h 1 1 68 56 rfl) (res 111 (pos h 0 64 41 6 rfl) (res 68 (pos h 0 68 57 2 rfl) (res 42 (res 110 (pos h 1 2 68 40 rfl) (neg h 0 68 1 42 rfl)) (neg h 0 0 21 42 rfl)))))) (neg h 1 66 4 56 rfl)) (neg h 0 0 1 122 rfl))) (neg h 1 66 20 40 rfl))) (neg h 0 0 57 66 rfl))) (ends hn)) s2956)) s2982)) endbit) rfl
  have s2988 := weaken (e:=0x20000000040000010000000000000000) (f:=0xc004000002000200000000000000000)
    (res 127 (res 66 (pos h 0 64 61 2 rfl) (res 88 (pos h 0 88 37 2 rfl) (res 101 (pos h 0 64 37 26 rfl) (res 89 (res 117 (res 102 (pos h 0 64 25 38 rfl) (res 74 (pos h 0 64 53 10 rfl) (neg h 1 66 36 8 rfl))) (neg h 2 69 16 32 rfl)) (neg h 0 88 1 34 rfl))))) endbit) rfl
  have s2989 := weaken (e:=0) (f:=0xc000000040000000000000000010001)
    (res 17 (res 1 (res 33 (res 49 (pos h 2 1 16 32 rfl) (neg h 0 16 33 74 rfl)) (neg h 0 0 33 90 rfl)) (neg h 0 0 1 122 rfl)) (neg h 0 16 1 106 rfl)) rfl
  have s2990 := weaken (e:=0) (f:=0x4c000000000000000000000000000000)
    (res 127 (res 125 (res 0 s2979 (res 105 s2986 (res 18 (res 16 (pos h 0 16 109 2 rfl) (res 64 (res 66 (pos h 0 64 61 2 rfl) (res 57 (res 1 (res 70 (res 17 (res 69 (pos h 1 1 68 56 rfl) (res 68 (pos h 0 68 57 2 rfl) (res 85 (pos h 1 17 68 40 rfl) (res 90 (res 110 (res 108 (pos h 0 108 17 2 rfl) (res 40 (pos h 0 40 17 70 rfl) (neg h 1 0 68 40 rfl))) s2988) s2989)))) (neg h 0 16 1 106 rfl)) (neg h 1 66 4 56 rfl)) (neg h 0 0 1 122 rfl)) (neg h 0 0 57 66 rfl))) (ends hn))) (neg h 0 0 105 18 rfl)))) s2956) endbit) rfl
  have s2991 := weaken (e:=0x20200000000000000000000000000000) (f:=0x8000000000000000000000000000001)
    (res 127 (res 64 (res 66 (pos h 0 64 61 2 rfl) (res 57 (res 74 (pos h 0 64 53 10 rfl) (res 49 (pos h 1 49 68 8 rfl) (neg h 0 0 49 74 rfl))) (neg h 0 0 57 66 rfl))) (ends hn)) endbit) rfl
  have s2992 := weaken (e:=0x20000000002000000000000000000000) (f:=0x8000000000000000000000000000001)
    (res 127 (res 64 (res 66 (pos h 0 64 61 2 rfl) (res 57 (res 106 (pos h 0 64 21 42 rfl) (res 17 (pos h 1 17 68 40 rfl) (neg h 0 0 17 106 rfl))) (neg h 0 0 57 66 rfl))) (ends hn)) endbit) rfl
  have s2993 := weaken (e:=0) (f:=0x48000000000000000000000000000000)
    (res 127 (res 125 (res 0 s2979 (res 64 (res 66 (pos h 0 64 61 2 rfl) (res 57 (res 122 (res 69 (pos h 0 64 5 58 rfl) (res 117 s2991 (res 85 s2992 (res 101 (res 90 (pos h 0 64 37 26 rfl) (res 33 (pos h 1 33 68 24 rfl) (neg h 0 0 33 90 rfl))) (neg h 2 69 16 32 rfl))))) s2990) (neg h 0 0 57 66 rfl))) (ends hn))) s2956) endbit) rfl
  have s3005 := weaken (e:=0) (f:=0x40000020100000)
    (res 63 topbit (neg h 0 20 9 34 rfl)) rfl
  have s3006 := weaken (e:=0) (f:=0x2000005000000000)
    (res 63 topbit (neg h 0 36 25 2 rfl)) rfl
  have s3007 := weaken (e:=0) (f:=0x2000000000000050)
    (res 63 topbit (neg h 0 4 57 2 rfl)) rfl
  have s3008 := weaken (e:=0) (f:=0x4020000010)
    (res 63 topbit (neg h 0 4 25 34 rfl)) rfl
  have s3009 := weaken (e:=0) (f:=0x40201000000000)
    (res 63 topbit (neg h 0 36 9 18 rfl)) rfl
  have s3010 := weaken (e:=0) (f:=0x200000400010)
    (res 63 topbit (neg h 0 4 41 18 rfl)) rfl
  have s3011 := weaken (e:=0) (f:=0x40000000002010)
    (res 63 topbit (neg h 0 4 9 50 rfl)) rfl
  have s3015 := weaken (e:=0) (f:=0x20401000000000)
    (res 63 topbit (neg h 0 36 17 10 rfl)) rfl
  have s3019 := weaken (e:=0) (f:=0x2040000010)
    (res 63 topbit (neg h 0 4 33 26 rfl)) rfl
  have s3020 := weaken (e:=0) (f:=0x4000000000000030)
    (res 63 topbit (neg h 0 4 1 58 rfl)) rfl
  have s3021 := weaken (e:=0) (f:=0x2500000000000000)
    (res 63 topbit (neg h 0 56 5 2 rfl)) rfl
  have s3027 := weaken (e:=0) (f:=0x400210000000000)
    (res 63 topbit (neg h 0 40 5 18 rfl)) rfl
  have s3029 := weaken (e:=0) (f:=0x400000000002100)
    (res 63 topbit (neg h 0 8 5 50 rfl)) rfl
  have s3034 := weaken (e:=0) (f:=0x2000000000000005)
    (res 63 topbit (neg h 0 0 61 2 rfl)) rfl
  have s3036 := weaken (e:=0) (f:=0x4200100000000)
    (res 63 topbit (neg h 0 32 13 18 rfl)) rfl
  have s3037 := weaken (e:=0) (f:=0x200000040001)
    (res 63 topbit (neg h 0 0 45 18 rfl)) rfl
  have s3038 := weaken (e:=0) (f:=0x4000000002001)
    (res 63 topbit (neg h 0 0 13 50 rfl)) rfl
  have s3040 := weaken (e:=0) (f:=0x20000004010000)
    (res 63 topbit (neg h 0 16 37 10 rfl)) rfl
  have s3042 := weaken (e:=0) (f:=0x20040100000000)
    (res 63 topbit (neg h 0 32 21 10 rfl)) rfl
  have s3045 := weaken (e:=0) (f:=0x400002100000000)
    (res 63 topbit (neg h 0 32 5 26 rfl)) rfl
  have s3046 := weaken (e:=0) (f:=0x2004000001)
    (res 63 topbit (neg h 0 0 37 26 rfl)) rfl
  have s3047 := weaken (e:=0) (f:=0x400000000000021)
    (res 63 topbit (neg h 0 0 5 58 rfl)) rfl
  have s3052 := weaken (e:=0) (f:=0x200000000004100)
    (res 63 topbit (neg h 0 8 49 6 rfl)) rfl
  have s3054 := weaken (e:=0) (f:=0x4000030000000000)
    (res 63 topbit (neg h 0 40 1 22 rfl)) rfl
  have s3055 := weaken (e:=0) (f:=0x20040000100)
    (res 63 topbit (neg h 0 8 33 22 rfl)) rfl
  have s3056 := weaken (e:=0) (f:=0x4000000000000300)
    (res 63 topbit (neg h 0 8 1 54 rfl)) rfl
  have s3057 := weaken (e:=0) (f:=0x241000000000000)
    (res 63 topbit (neg h 0 48 9 6 rfl)) rfl
  have s3059 := weaken (e:=0) (f:=0x40000002010000)
    (res 63 topbit (neg h 0 16 9 38 rfl)) rfl
  have s3060 := weaken (e:=0) (f:=0x200004100000000)
    (res 63 topbit (neg h 0 32 25 6 rfl)) rfl
  have s3061 := weaken (e:=0) (f:=0x200000000000041)
    (res 63 topbit (neg h 0 0 57 6 rfl)) rfl
  have s3062 := weaken (e:=0) (f:=0x4002000001)
    (res 63 topbit (neg h 0 0 25 38 rfl)) rfl
  have s3063 := weaken (e:=0) (f:=0x40020100000000)
    (res 63 topbit (neg h 0 32 9 22 rfl)) rfl
  have s3064 := weaken (e:=0) (f:=0x20000400001)
    (res 63 topbit (neg h 0 0 41 22 rfl)) rfl
  have s3065 := weaken (e:=0) (f:=0x40000000000201)
    (res 63 topbit (neg h 0 0 9 54 rfl)) rfl
  have s3066 := weaken (e:=0) (f:=0x4003000000000000)
    (res 63 topbit (neg h 0 48 1 14 rfl)) rfl
  have s3068 := weaken (e:=0) (f:=0x4000000000030000)
    (res 63 topbit (neg h 0 16 1 46 rfl)) rfl
  have s3070 := weaken (e:=0) (f:=0x2000000004001)
    (res 63 topbit (neg h 0 0 49 14 rfl)) rfl
  have s3071 := weaken (e:=0) (f:=0x400000020001)
    (res 63 topbit (neg h 0 0 17 46 rfl)) rfl
  have s3072 := weaken (e:=0) (f:=0x4000000300000000)
    (res 63 topbit (neg h 0 32 1 30 rfl)) rfl
  have s3073 := weaken (e:=0) (f:=0x240000001)
    (res 63 topbit (neg h 0 0 33 30 rfl)) rfl
  have s3074 := weaken (e:=0) (f:=0x4000000000000003)
    (res 63 topbit (neg h 0 0 1 62 rfl)) rfl
  have s3085 := weaken (e:=0x70000000000000000000000000000000) (f:=0)
    (res 127 (pos h 0 124 1 2 rfl) endbit) rfl
  have s3086 := weaken (e:=0x20000000000000005000000000000000) (f:=0)
    (res 127 (pos h 0 60 65 2 rfl) endbit) rfl
  have s3087 := weaken (e:=0x40000000000000003000000000000000) (f:=0)
    (res 127 (pos h 0 60 1 66 rfl) endbit) rfl
  have s3089 := weaken (e:=0x20000000000000000000000050000000) (f:=0)
    (res 127 (pos h 0 28 97 2 rfl) endbit) rfl
  have s3091 := weaken (e:=0x40000000300000000000000000000000) (f:=0)
    (res 127 (pos h 0 92 1 34 rfl) endbit) rfl
  have s3093 := weaken (e:=0x40000000000000000000000030000000) (f:=0)
    (res 127 (pos h 0 28 1 98 rfl) endbit) rfl
  have s3095 := weaken (e:=0x20000000000000000000500000000000) (f:=0)
    (res 127 (pos h 0 44 81 2 rfl) endbit) rfl
  have s3098 := weaken (e:=0x20000000000000000000000000005000) (f:=0)
    (res 127 (pos h 0 12 113 2 rfl) endbit) rfl
  have s3103 := weaken (e:=0x40003000000000000000000000000000) (f:=0)
    (res 127 (pos h 0 108 1 18 rfl) endbit) rfl
  have s3104 := weaken (e:=0x2000000000004000100000000000) (f:=0)
    (res 127 (pos h 0 44 65 18 rfl) endbit) rfl
  have s3105 := weaken (e:=0x40000000000000000000300000000000) (f:=0)
    (res 127 (pos h 0 44 1 82 rfl) endbit) rfl
  have s3107 := weaken (e:=0x2000000000000000000040001000) (f:=0)
    (res 127 (pos h 0 12 97 18 rfl) endbit) rfl
  have s3109 := weaken (e:=0x40000000000030000000000000000000) (f:=0)
    (res 127 (pos h 0 76 1 50 rfl) endbit) rfl
  have s3111 := weaken (e:=0x40000000000000000000000000003000) (f:=0)
    (res 127 (pos h 0 12 1 114 rfl) endbit) rfl
  have s3112 := weaken (e:=0x20500000000000000000000000000000) (f:=0)
    (res 127 (pos h 0 116 9 2 rfl) endbit) rfl
  have s3113 := weaken (e:=0x20000000000000000050000000000000) (f:=0)
    (res 127 (pos h 0 52 73 2 rfl) endbit) rfl
  have s3116 := weaken (e:=0x20000000000000000000000000500000) (f:=0)
    (res 127 (pos h 0 20 105 2 rfl) endbit) rfl
  have s3119 := weaken (e:=0x200000000040000000100000) (f:=0)
    (res 127 (pos h 0 20 73 34 rfl) endbit) rfl
  have s3121 := weaken (e:=0x20000050000000000000000000000000) (f:=0)
    (res 127 (pos h 0 100 25 2 rfl) endbit) rfl
  have s3122 := weaken (e:=0x20000000000000000000005000000000) (f:=0)
    (res 127 (pos h 0 36 89 2 rfl) endbit) rfl
  have s3125 := weaken (e:=0x20000000000000000000000000000050) (f:=0)
    (res 127 (pos h 0 4 121 2 rfl) endbit) rfl
  have s3131 := weaken (e:=0x2000000000000040001000000000) (f:=0)
    (res 127 (pos h 0 36 73 18 rfl) endbit) rfl
  have s3133 := weaken (e:=0x2000004000100000000000000000) (f:=0)
    (res 127 (pos h 0 68 41 18 rfl) endbit) rfl
  have s3134 := weaken (e:=0x2000000000000000000000400010) (f:=0)
    (res 127 (pos h 0 4 105 18 rfl) endbit) rfl
  have s3137 := weaken (e:=0x20000040000000000010) (f:=0)
    (res 127 (pos h 0 4 73 50 rfl) endbit) rfl
  have s3139 := weaken (e:=0x40300000000000000000000000000000) (f:=0)
    (res 127 (pos h 0 116 1 10 rfl) endbit) rfl
  have s3141 := weaken (e:=0x40000000000000000030000000000000) (f:=0)
    (res 127 (pos h 0 52 1 74 rfl) endbit) rfl
  have s3145 := weaken (e:=0x40000000003000000000000000000000) (f:=0)
    (res 127 (pos h 0 84 1 42 rfl) endbit) rfl
  have s3147 := weaken (e:=0x40000000000000000000000000300000) (f:=0)
    (res 127 (pos h 0 20 1 106 rfl) endbit) rfl
  have s3152 := weaken (e:=0x200000000000000000000000004010) (f:=0)
    (res 127 (pos h 0 4 113 10 rfl) endbit) rfl
  have s3155 := weaken (e:=0x2000000000400000000010) (f:=0)
    (res 127 (pos h 0 4 81 42 rfl) endbit) rfl
  have s3157 := weaken (e:=0x40000030000000000000000000000000) (f:=0)
    (res 127 (pos h 0 100 1 26 rfl) endbit) rfl
  have s3158 := weaken (e:=0x20000000004000001000000000) (f:=0)
    (res 127 (pos h 0 36 65 26 rfl) endbit) rfl
  have s3159 := weaken (e:=0x40000000000000000000003000000000) (f:=0)
    (res 127 (pos h 0 36 1 90 rfl) endbit) rfl
  have s3160 := weaken (e:=0x20400000100000000000000000) (f:=0)
    (res 127 (pos h 0 68 33 26 rfl) endbit) rfl
  have s3161 := weaken (e:=0x20000000000000000040000010) (f:=0)
    (res 127 (pos h 0 4 97 26 rfl) endbit) rfl
  have s3163 := weaken (e:=0x40000000000000300000000000000000) (f:=0)
    (res 127 (pos h 0 68 1 58 rfl) endbit) rfl
  have s3164 := weaken (e:=0x204000000000000010) (f:=0)
    (res 127 (pos h 0 4 65 58 rfl) endbit) rfl
  have s3165 := weaken (e:=0x40000000000000000000000000000030) (f:=0)
    (res 127 (pos h 0 4 1 122 rfl) endbit) rfl
  have s3166 := weaken (e:=0x25000000000000000000000000000000) (f:=0)
    (res 127 (pos h 0 120 5 2 rfl) endbit) rfl
  have s3167 := weaken (e:=0x20000000000000000500000000000000) (f:=0)
    (res 127 (pos h 0 56 69 2 rfl) endbit) rfl
  have s3170 := weaken (e:=0x20000000000000000000000005000000) (f:=0)
    (res 127 (pos h 0 24 101 2 rfl) endbit) rfl
  have s3172 := weaken (e:=0x4000000210000000000000000000000) (f:=0)
    (res 127 (pos h 0 88 5 34 rfl) endbit) rfl
  have s3173 := weaken (e:=0x200000000400000001000000) (f:=0)
    (res 127 (pos h 0 24 69 34 rfl) endbit) rfl
  have s3175 := weaken (e:=0x20000500000000000000000000000000) (f:=0)
    (res 127 (pos h 0 104 21 2 rfl) endbit) rfl
  have s3176 := weaken (e:=0x20000000000000000000050000000000) (f:=0)
    (res 127 (pos h 0 40 85 2 rfl) endbit) rfl
  have s3179 := weaken (e:=0x20000000000000000000000000000500) (f:=0)
    (res 127 (pos h 0 8 117 2 rfl) endbit) rfl
  have s3181 := weaken (e:=0x400200001000000000000000000) (f:=0)
    (res 127 (pos h 0 72 21 34 rfl) endbit) rfl
  have s3183 := weaken (e:=0x400000000000000000020000100) (f:=0)
    (res 127 (pos h 0 8 21 98 rfl) endbit) rfl
  have s3184 := weaken (e:=0x4002100000000000000000000000000) (f:=0)
    (res 127 (pos h 0 104 5 18 rfl) endbit) rfl
  have s3185 := weaken (e:=0x2000000000000400010000000000) (f:=0)
    (res 127 (pos h 0 40 69 18 rfl) endbit) rfl
  have s3186 := weaken (e:=0x4000000000000000000210000000000) (f:=0)
    (res 127 (pos h 0 40 5 82 rfl) endbit) rfl
  have s3187 := weaken (e:=0x2000040001000000000000000000) (f:=0)
    (res 127 (pos h 0 72 37 18 rfl) endbit) rfl
  have s3188 := weaken (e:=0x2000000000000000000004000100) (f:=0)
    (res 127 (pos h 0 8 101 18 rfl) endbit) rfl
  have s3190 := weaken (e:=0x4000000000021000000000000000000) (f:=0)
    (res 127 (pos h 0 72 5 50 rfl) endbit) rfl
  have s3191 := weaken (e:=0x20000400000000000100) (f:=0)
    (res 127 (pos h 0 8 69 50 rfl) endbit) rfl
  have s3192 := weaken (e:=0x4000000000000000000000000002100) (f:=0)
    (res 127 (pos h 0 8 5 114 rfl) endbit) rfl
  have s3194 := weaken (e:=0x20000000000000000005000000000000) (f:=0)
    (res 127 (pos h 0 48 77 2 rfl) endbit) rfl
  have s3197 := weaken (e:=0x20000000000000000000000000050000) (f:=0)
    (res 127 (pos h 0 16 109 2 rfl) endbit) rfl
  have s3200 := weaken (e:=0x200000000004000000010000) (f:=0)
    (res 127 (pos h 0 16 77 34 rfl) endbit) rfl
  have s3203 := weaken (e:=0x20000000000000000000000500000000) (f:=0)
    (res 127 (pos h 0 32 93 2 rfl) endbit) rfl
  have s3205 := weaken (e:=0x20000000000000050000000000000000) (f:=0)
    (res 127 (pos h 0 64 61 2 rfl) endbit) rfl
  have s3206 := weaken (e:=0x20000000000000000000000000000005) (f:=0)
    (res 127 (pos h 0 0 125 2 rfl) endbit) rfl
  have s3209 := weaken (e:=0x200000000000000400000001) (f:=0)
    (res 127 (pos h 0 0 93 34 rfl) endbit) rfl
  have s3210 := weaken (e:=0x4000000000000000020000001) (f:=0)
    (res 127 (pos h 0 0 29 98 rfl) endbit) rfl
  have s3212 := weaken (e:=0x2000000000000004000100000000) (f:=0)
    (res 127 (pos h 0 32 77 18 rfl) endbit) rfl
  have s3213 := weaken (e:=0x40000000000000000200100000000) (f:=0)
    (res 127 (pos h 0 32 13 82 rfl) endbit) rfl
  have s3214 := weaken (e:=0x2000000400010000000000000000) (f:=0)
    (res 127 (pos h 0 64 45 18 rfl) endbit) rfl
  have s3215 := weaken (e:=0x2000000000000000000000040001) (f:=0)
    (res 127 (pos h 0 0 109 18 rfl) endbit) rfl
  have s3216 := weaken (e:=0x400000000200000000001) (f:=0)
    (res 127 (pos h 0 0 45 82 rfl) endbit) rfl
  have s3218 := weaken (e:=0x20000004000000000001) (f:=0)
    (res 127 (pos h 0 0 77 50 rfl) endbit) rfl
  have s3219 := weaken (e:=0x40000000000000000000000002001) (f:=0)
    (res 127 (pos h 0 0 13 114 rfl) endbit) rfl
  have s3225 := weaken (e:=0x40000000020000000010000) (f:=0)
    (res 127 (pos h 0 16 37 74 rfl) endbit) rfl
  have s3227 := weaken (e:=0x2000000400000000010000) (f:=0)
    (res 127 (pos h 0 16 69 42 rfl) endbit) rfl
  have s3231 := weaken (e:=0x400000000000020000100000000) (f:=0)
    (res 127 (pos h 0 32 21 74 rfl) endbit) rfl
  have s3232 := weaken (e:=0x200000000004010000000000000000) (f:=0)
    (res 127 (pos h 0 64 53 10 rfl) endbit) rfl
  have s3234 := weaken (e:=0x4000020000000000001) (f:=0)
    (res 127 (pos h 0 0 53 74 rfl) endbit) rfl
  have s3236 := weaken (e:=0x2000000000040000000001) (f:=0)
    (res 127 (pos h 0 0 85 42 rfl) endbit) rfl
  have s3237 := weaken (e:=0x400000000000000000000200001) (f:=0)
    (res 127 (pos h 0 0 21 106 rfl) endbit) rfl
  have s3239 := weaken (e:=0x20000000000400000100000000) (f:=0)
    (res 127 (pos h 0 32 69 26 rfl) endbit) rfl
  have s3241 := weaken (e:=0x20040000010000000000000000) (f:=0)
    (res 127 (pos h 0 64 37 26 rfl) endbit) rfl
  have s3242 := weaken (e:=0x20000000000000000004000001) (f:=0)
    (res 127 (pos h 0 0 101 26 rfl) endbit) rfl
  have s3243 := weaken (e:=0x40000000000002000000001) (f:=0)
    (res 127 (pos h 0 0 37 90 rfl) endbit) rfl
  have s3244 := weaken (e:=0x4000000000000210000000000000000) (f:=0)
    (res 127 (pos h 0 64 5 58 rfl) endbit) rfl
  have s3246 := weaken (e:=0x4000000000000000000000000000021) (f:=0)
    (res 127 (pos h 0 0 5 122 rfl) endbit) rfl
  have s3247 := weaken (e:=0x43000000000000000000000000000000) (f:=0)
    (res 127 (pos h 0 120 1 6 rfl) endbit) rfl
  have s3249 := weaken (e:=0x40000000000000000300000000000000) (f:=0)
    (res 127 (pos h 0 56 1 70 rfl) endbit) rfl
  have s3253 := weaken (e:=0x40000000030000000000000000000000) (f:=0)
    (res 127 (pos h 0 88 1 38 rfl) endbit) rfl
  have s3255 := weaken (e:=0x40000000000000000000000003000000) (f:=0)
    (res 127 (pos h 0 24 1 102 rfl) endbit) rfl
  have s3258 := weaken (e:=0x4000000000000200010000000000) (f:=0)
    (res 127 (pos h 0 40 17 70 rfl) endbit) rfl
  have s3262 := weaken (e:=0x4000020001000000000000000000) (f:=0)
    (res 127 (pos h 0 72 17 38 rfl) endbit) rfl
  have s3265 := weaken (e:=0x40000300000000000000000000000000) (f:=0)
    (res 127 (pos h 0 104 1 22 rfl) endbit) rfl
  have s3266 := weaken (e:=0x200000000004000010000000000) (f:=0)
    (res 127 (pos h 0 40 65 22 rfl) endbit) rfl
  have s3267 := weaken (e:=0x40000000000000000000030000000000) (f:=0)
    (res 127 (pos h 0 40 1 86 rfl) endbit) rfl
  have s3268 := weaken (e:=0x200400001000000000000000000) (f:=0)
    (res 127 (pos h 0 72 33 22 rfl) endbit) rfl
  have s3269 := weaken (e:=0x200000000000000000040000100) (f:=0)
    (res 127 (pos h 0 8 97 22 rfl) endbit) rfl
  have s3271 := weaken (e:=0x40000000000003000000000000000000) (f:=0)
    (res 127 (pos h 0 72 1 54 rfl) endbit) rfl
  have s3272 := weaken (e:=0x2004000000000000100) (f:=0)
    (res 127 (pos h 0 8 65 54 rfl) endbit) rfl
  have s3273 := weaken (e:=0x40000000000000000000000000000300) (f:=0)
    (res 127 (pos h 0 8 1 118 rfl) endbit) rfl
  have s3275 := weaken (e:=0x2000000000000000041000000000000) (f:=0)
    (res 127 (pos h 0 48 73 6 rfl) endbit) rfl
  have s3276 := weaken (e:=0x400000000000000201000000000000) (f:=0)
    (res 127 (pos h 0 48 9 70 rfl) endbit) rfl
  have s3281 := weaken (e:=0x20000000040000000010000) (f:=0)
    (res 127 (pos h 0 16 73 38 rfl) endbit) rfl
  have s3285 := weaken (e:=0x40000000000200000100000000) (f:=0)
    (res 127 (pos h 0 32 25 70 rfl) endbit) rfl
  have s3286 := weaken (e:=0x2000000000000410000000000000000) (f:=0)
    (res 127 (pos h 0 64 57 6 rfl) endbit) rfl
  have s3287 := weaken (e:=0x2000000000000000000000000000041) (f:=0)
    (res 127 (pos h 0 0 121 6 rfl) endbit) rfl
  have s3288 := weaken (e:=0x400200000000000001) (f:=0)
    (res 127 (pos h 0 0 57 70 rfl) endbit) rfl
  have s3289 := weaken (e:=0x40020000010000000000000000) (f:=0)
    (res 127 (pos h 0 64 25 38 rfl) endbit) rfl
  have s3290 := weaken (e:=0x20000000000004000000001) (f:=0)
    (res 127 (pos h 0 0 89 38 rfl) endbit) rfl
  have s3291 := weaken (e:=0x40000000000000000002000001) (f:=0)
    (res 127 (pos h 0 0 25 102 rfl) endbit) rfl
  have s3293 := weaken (e:=0x200000000000040000100000000) (f:=0)
    (res 127 (pos h 0 32 73 22 rfl) endbit) rfl
  have s3295 := weaken (e:=0x200004000010000000000000000) (f:=0)
    (res 127 (pos h 0 64 41 22 rfl) endbit) rfl
  have s3296 := weaken (e:=0x200000000000000000000400001) (f:=0)
    (res 127 (pos h 0 0 105 22 rfl) endbit) rfl
  have s3297 := weaken (e:=0x4000000000020000000001) (f:=0)
    (res 127 (pos h 0 0 41 86 rfl) endbit) rfl
  have s3298 := weaken (e:=0x400000000002010000000000000000) (f:=0)
    (res 127 (pos h 0 64 9 54 rfl) endbit) rfl
  have s3299 := weaken (e:=0x2000040000000000001) (f:=0)
    (res 127 (pos h 0 0 73 54 rfl) endbit) rfl
  have s3309 := weaken (e:=0x40000000000000000000000000030000) (f:=0)
    (res 127 (pos h 0 16 1 110 rfl) endbit) rfl
  have s3315 := weaken (e:=0x40000002000000000001) (f:=0)
    (res 127 (pos h 0 0 49 78 rfl) endbit) rfl
  have s3317 := weaken (e:=0x200000000400000000001) (f:=0)
    (res 127 (pos h 0 0 81 46 rfl) endbit) rfl
  have s3321 := weaken (e:=0x40000000000000000000000300000000) (f:=0)
    (res 127 (pos h 0 32 1 94 rfl) endbit) rfl
  have s3324 := weaken (e:=0x400000000000000200000001) (f:=0)
    (res 127 (pos h 0 0 33 94 rfl) endbit) rfl
  have s3325 := weaken (e:=0x40000000000000030000000000000000) (f:=0)
    (res 127 (pos h 0 64 1 62 rfl) endbit) rfl
  have s3326 := weaken (e:=0x24000000000000001) (f:=0)
    (res 127 (pos h 0 0 65 62 rfl) endbit) rfl
  have s3327 := weaken (e:=0x40000000000000000000000000000003) (f:=0)
    (res 127 (pos h 0 0 1 126 rfl) endbit) rfl
  have s3328 := weaken (e:=0x8880000000000000000000000000000) (f:=0)
    (res 127 (pos h 1 115 4 8 rfl) endbit) rfl
  have s3334 := weaken (e:=0x8000000008800000000000000000000) (f:=0)
    (res 127 (pos h 1 83 4 40 rfl) endbit) rfl
  have s3352 := weaken (e:=0x8000000000000880000000000000000) (f:=0)
    (res 127 (pos h 1 67 4 56 rfl) endbit) rfl
  have s3355 := weaken (e:=0x8000800080000000000000000000) (f:=0)
    (res 127 (pos h 2 79 16 32 rfl) endbit) rfl
  have s3358 := weaken (e:=0x20000000000200000000000000) (f:=0x40000000000000000000000000000001)
    (res 125 (res 123 (res 54 (res 52 s3113 (res 64 (res 66 s3205 (res 90 s3241 (res 33 (pos h 1 33 68 24 rfl) (res 102 (res 30 (res 32 s3285 (res 28 s3089 (res 4 s3161 (res 62 (res 24 (res 60 s3086 (res 56 (res 8 (res 40 (pos h 2 8 16 32 rfl) (neg h 1 32 20 8 rfl)) (neg h 1 0 52 8 rfl)) (neg h 1 0 4 56 rfl))) (neg h 1 0 4 24 rfl)) s3072)))) s3073) (neg h 1 66 36 24 rfl))))) (ends hn))) s2843) s2993) s2956) rfl
  have s3359 := weaken (e:=0x200000000000000) (f:=0x40000000002000200000000000000001)
    (res 125 (res 64 (res 66 s3205 (res 123 (res 54 (res 101 s3358 (res 117 (res 74 s3232 (res 49 (pos h 1 49 68 8 rfl) (res 118 (res 14 (res 115 (res 48 s3276 (res 4 s3152 (res 12 s3098 (res 119 s3328 (res 62 (res 8 (res 18 (res 34 (res 38 (res 10 s3179 (res 26 (pos h 1 18 36 8 rfl) (res 42 (pos h 1 34 20 8 rfl) (res 58 (pos h 1 34 4 24 rfl) (neg h 2 10 16 32 rfl))))) (neg h 0 4 81 34 rfl)) (neg h 0 0 85 34 rfl)) (neg h 0 0 101 18 rfl)) (neg h 1 0 4 8 rfl)) s3066))))) (neg h 0 0 49 66 rfl)) s3070) (neg h 1 66 52 8 rfl)))) (neg h 2 69 16 32 rfl))) s2843) s2993)) (ends hn)) s2956) rfl
  have s3361 := weaken (e:=0x20000000000000000000000000000000) (f:=0x200000000000101)
    (res 6 (res 4 s3125 (res 14 (res 12 s3098 (neg h 1 0 4 8 rfl)) s3052)) s3061) rfl
  have s3362 := weaken (e:=0) (f:=0x40000000002000200000000000000001)
    (res 125 (res 57 s3359 (res 6 (res 4 s3125 (res 8 (res 10 s3179 (res 95 (res 79 (res 111 s3355 (res 42 (res 46 (res 40 s3176 (res 44 s3095 (neg h 1 0 4 40 rfl))) (neg h 0 4 65 42 rfl)) (neg h 0 0 69 42 rfl))) (neg h 0 0 69 10 rfl)) (neg h 0 0 85 10 rfl))) s3361)) s3061)) s2956) rfl
  have s3363 := weaken (e:=0x20000000000000000000000000000000) (f:=0x8000000000200000000000000011)
    (res 42 (res 46 (res 40 s3176 (res 44 s3095 (neg h 1 0 4 40 rfl))) (neg h 0 4 65 42 rfl)) (neg h 0 0 69 42 rfl)) rfl
  have s3364 := weaken (e:=0x20000000000080000000000000000000) (f:=0x200000000000000011)
    (res 111 (res 95 s3355 (res 30 (res 26 (res 28 s3089 (res 24 s3170 (neg h 1 0 4 24 rfl))) (neg h 0 0 69 26 rfl)) (neg h 0 4 65 26 rfl))) s3363) rfl
  have s3365 := weaken (e:=0x20000000002000000000000000000010) (f:=1)
    (res 6 s3125 (res 46 s3155 (res 57 (res 17 (pos h 1 17 68 40 rfl) s3071) s3061))) rfl
  have s3366 := weaken (e:=0x20000000000000000000000000000000) (f:=0x200000000000000011)
    (res 79 s3364 (res 10 (res 14 (res 8 s3179 (res 12 s3098 (neg h 1 0 4 8 rfl))) (neg h 0 4 65 10 rfl)) (neg h 0 0 69 10 rfl))) rfl
  have s3367 := weaken (e:=0) (f:=0x40000000000000200000000000000001)
    (res 125 (res 85 (res 4 s3365 s3366) s3362) s2956) rfl
  have s3368 := weaken (e:=0x2000000000000000000) (f:=0x40000000000000000000000000000001)
    (res 64 (res 69 (res 122 s3244 (res 123 (res 114 (pos h 0 64 9 50 rfl) (res 118 s3298 (neg h 1 114 4 8 rfl))) s2993)) s3367) (ends hn)) rfl
  have s3369 := weaken (e:=0) (f:=0x40000000000000000000000000000001)
    (res 123 (res 125 (res 64 (res 66 s3205 (res 69 (res 122 s3244 (res 70 (res 89 s2856 (res 121 s3286 (res 73 s3368 (res 105 (res 82 (pos h 0 64 41 18 rfl) (res 86 s3295 (neg h 1 82 4 40 rfl))) (neg h 2 73 16 32 rfl))))) (neg h 1 66 4 56 rfl))) s3367)) (ends hn)) s2956) s2993) rfl
  have s3371 := weaken (e:=0x4002000200000000000000000000000) (f:=0x40000000000000000000000000000000)
    (res 123 (res 0 (res 1 (pos h 0 0 1 122 rfl) (res 5 s3246 (res 125 (res 18 s3215 (res 90 s2959 (res 77 (pos h 2 77 16 32 rfl) (res 54 (res 73 s3299 (neg h 1 1 4 72 rfl)) (neg h 1 18 36 72 rfl))))) s2956))) s3369) s2993) rfl
  have s3374 := weaken (e:=0x4000000020000000000000000000000) (f:=0x40000000000000000000000000000000)
    (res 123 (res 0 (res 1 (pos h 0 0 1 122 rfl) (res 125 (res 2 s3206 (res 34 (pos h 0 0 89 34 rfl) (res 38 s3290 (res 90 (res 33 (pos h 0 0 33 90 rfl) (res 37 s3243 (res 109 s2959 (res 105 (res 73 (res 18 (pos h 0 0 105 18 rfl) (res 50 (pos h 0 0 73 50 rfl) (neg h 2 2 16 32 rfl))) (neg h 1 1 36 72 rfl)) (neg h 1 33 4 72 rfl))))) (neg h 1 2 36 88 rfl))))) s2956)) s3369) s2993) rfl
  have s3375 := weaken (e:=0x4000000000000000000000000000000) (f:=0x40000000000000000000000000000000)
    (res 125 (res 0 (res 2 s3206 (res 123 (res 120 s3166 (res 5 s3246 (res 1 (pos h 0 0 1 122 rfl) (res 89 s3374 (res 93 (res 88 s3172 (res 109 s3371 (res 105 (res 22 s3296 (res 104 (pos h 0 104 1 18 rfl) (res 106 (res 72 s3181 (neg h 2 72 16 32 rfl)) (neg h 1 2 20 104 rfl)))) (neg h 1 1 4 104 rfl)))) (neg h 1 1 4 88 rfl)))))) s2993)) s3369) s2956) rfl
  have s3376 := weaken (e:=0x2000000000000000000) (f:=0x40000000000000000000000000000000)
    (res 122 s3375 (res 0 (res 123 (res 50 (pos h 0 0 73 50 rfl) (res 54 s3299 (neg h 1 50 4 72 rfl))) s2993) s3369)) rfl
  have s3377 := weaken (e:=0) (f:=0x40000000000000000000000000000000)
    (res 125 (res 123 (res 0 (res 2 s3206 (res 122 s3375 (res 105 s2868 (res 6 (res 121 s3287 (res 73 s3376 (res 89 (res 34 (pos h 0 0 89 34 rfl) (res 38 s3290 (neg h 1 34 4 88 rfl))) (neg h 2 73 16 32 rfl)))) (neg h 1 2 4 120 rfl))))) s3369) s2993) s2956) rfl
  have s3378 := weaken (e:=0x20000000020000000000000000000001) (f:=0x2000004000400000000)
    (res 126 (res 38 s3290 (res 88 s3253 (res 1 s3327 (res 124 s3085 (res 2 s3206 (res 18 (res 109 s3215 (res 16 s3197 (res 37 (res 52 (res 36 s3159 (res 55 (pos h 0 0 37 18 rfl) (res 53 s3141 (neg h 0 36 17 2 rfl)))) (neg h 1 16 36 72 rfl)) (neg h 1 1 36 72 rfl)))) (neg h 2 2 16 32 rfl))))))) s3377) rfl
  have s3379 := weaken (e:=0x8000000020000000000000000000001) (f:=0x20000200000000000000000000000000)
    (res 126 (res 88 s3253 (res 1 s3327 (res 121 (res 21 (res 120 s3247 (res 6 s3287 (res 2 (pos h 0 0 121 2 rfl) (res 110 s2876 (res 106 s3237 (neg h 1 2 4 104 rfl)))))) (neg h 1 1 20 104 rfl)) s2872))) s3377) rfl
  have s3380 := weaken (e:=0x28000000020000000000000000000001) (f:=0x2000000000000000000)
    (res 126 (res 124 s3085 (res 34 (pos h 0 0 89 34 rfl) (res 38 s3290 (res 88 s3253 (res 1 s3327 (res 50 (res 77 s3218 (res 16 (pos h 0 16 73 34 rfl) (res 5 (res 52 (res 4 s3165 (res 55 (pos h 0 0 5 50 rfl) (res 53 s3141 (res 21 (res 20 s3147 s2974) (neg h 0 4 17 34 rfl))))) (neg h 1 16 36 72 rfl)) (neg h 1 1 4 72 rfl)))) s3378)))))) s3377) rfl
  have s3381 := weaken (e:=0x8000000020000000000000000000001) (f:=0x200000000000000000000000000)
    (res 126 (res 88 s3253 (res 34 (pos h 0 0 89 34 rfl) (res 125 (res 124 s3085 (res 2 s3206 (res 73 (res 50 (pos h 0 0 73 50 rfl) (res 18 (res 109 s3215 (res 16 s3197 (res 52 (res 53 s3141 (res 26 (res 97 (pos h 0 0 97 26 rfl) (res 101 s3242 (neg h 1 97 4 8 rfl))) s3040)) (neg h 1 16 36 72 rfl)))) (neg h 2 2 16 32 rfl))) s3380))) s3379))) s3377) rfl
  have s3382 := weaken (e:=0x20000000000000000000000100000001) (f:=0x4000000040000)
    (res 2 s3206 (res 34 s3203 (neg h 2 2 16 32 rfl))) rfl
  have s3383 := weaken (e:=0x2000000000000000001) (f:=0xc000200000000000004000000000000)
    (res 126 (res 72 s3271 (res 90 (res 37 s3243 (res 54 s3299 (res 1 s3327 (res 32 (res 33 s3321 (res 109 (res 18 s3215 (res 125 s3382 (res 21 (res 53 (res 20 s3147 (res 16 s3225 (res 29 (res 17 (res 25 (pos h 1 17 4 8 rfl) s3059) (neg h 0 16 1 106 rfl)) s3005))) (neg h 1 33 20 72 rfl)) (neg h 1 1 20 104 rfl)))) (neg h 1 33 4 72 rfl))) (neg h 0 32 73 18 rfl))))) (neg h 0 72 33 18 rfl))) s3377) rfl
  have s3384 := weaken (e:=0xa000000000000004000000000001) (f:=0x4000000000040006000000000)
    (res 126 (res 18 s3215 (res 32 s3212 (res 2 (pos h 0 0 109 2 rfl) (res 114 (res 41 (res 58 (res 13 s3219 (res 86 s3297 (res 118 (pos h 1 50 68 8 rfl) (res 4 (res 6 (pos h 0 4 105 2 rfl) (neg h 2 6 80 32 rfl)) s3011)))) s3045) s3063) (neg h 2 2 16 96 rfl))))) s3377) rfl
  have s3385 := weaken (e:=0x20000000004000000000001) (f:=0x20000200000001000040000000000000)
    (res 126 (res 77 s3218 (res 123 s3381 (res 90 (res 37 s3243 (res 38 s3290 (res 88 s3253 (res 1 s3327 (res 21 (res 20 s3147 (res 106 s3237 (res 29 (res 111 (res 98 s3210 (res 109 s3384 (res 93 (res 92 s3091 (res 16 s3200 (neg h 1 16 4 72 rfl))) (neg h 2 77 16 32 rfl)))) (neg h 0 72 5 34 rfl)) s3005))) (neg h 1 1 20 104 rfl)))))) (neg h 0 72 33 18 rfl)))) s3377) rfl
  have s3386 := weaken (e:=0x20002000000000000000001) (f:=0x4000200000000000000000000000000)
    (res 126 (res 123 s3381 (res 104 (res 72 s3271 (res 54 s3299 (res 50 (res 125 (res 2 s3206 (res 106 s3175 (res 48 s3194 (res 49 (res 57 (res 78 s3315 (res 56 s3249 (res 70 s3288 (res 10 (res 8 s3179 (res 25 (res 24 s3255 (res 40 (res 42 s3176 (res 110 s3258 (neg h 1 2 68 40 rfl))) (neg h 2 8 16 32 rfl))) (neg h 0 8 17 98 rfl))) (neg h 1 2 68 8 rfl))))) s3057) (neg h 0 48 1 74 rfl))))) s3385) s3383))) (neg h 0 104 1 18 rfl))) s3377) rfl
  have s3387 := weaken (e:=0x20000000000000000000001) (f:=0x4000200000020000000000000000000)
    (res 126 (res 123 s3381 (res 73 s3386 (res 72 (res 110 s3262 (res 38 s3290 (res 1 s3327 (res 5 (res 4 s3165 (res 29 (res 111 (res 98 s3210 (res 106 (pos h 0 0 5 106 rfl) (res 102 (res 34 (res 64 s3289 (res 25 s3291 (res 9 (pos h 0 0 9 102 rfl) (res 58 (pos h 1 34 68 24 rfl) (res 65 (res 82 (res 114 (res 121 (res 62 s3326 (res 2 (pos h 2 2 80 32 rfl) (res 6 s3287 (neg h 1 2 4 56 rfl)))) (neg h 2 9 16 96 rfl)) (neg h 0 64 9 50 rfl)) (neg h 0 64 41 18 rfl)) (neg h 0 64 1 58 rfl)))))) (neg h 1 34 4 72 rfl)) (neg h 1 98 4 8 rfl)))) (neg h 0 4 73 34 rfl)) s3008)) (neg h 1 1 4 72 rfl))))) (neg h 0 72 1 50 rfl)))) s3377) rfl
  have s3388 := weaken (e:=0x40001000000000000000001) (f:=0x2000000000000000000)
    (res 126 (res 1 s3327 (res 37 s3243 (res 109 s3187 (neg h 1 1 36 72 rfl)))) s3377) rfl
  have s3389 := weaken (e:=0x100000001) (f:=0x4004400040002000000004000000000)
    (res 126 (res 1 s3327 (res 34 (res 74 (res 125 s3203 (res 53 s3234 (neg h 1 1 52 72 rfl))) (neg h 2 74 16 32 rfl)) (neg h 1 34 4 72 rfl))) s3377) rfl
  have s3390 := weaken (e:=0x20000000000000000000001) (f:=0x4000200000000000000000000000000)
    (res 126 (res 38 s3290 (res 1 s3327 (res 123 s3381 (res 104 (res 73 s3386 (res 72 (res 110 s3262 (res 77 (res 50 s3218 (res 32 (res 90 s3388 (res 106 (res 125 s3175 (res 53 s3231 (neg h 1 1 52 72 rfl))) s3389)) (neg h 0 32 73 18 rfl))) s3387)) (neg h 0 72 1 50 rfl))) (neg h 0 104 1 18 rfl))))) s3377) rfl
  have s3391 := weaken (e:=0x20000000000000000000001) (f:=0xc000000000002000000000000000000)
    (res 126 (res 105 (res 22 s3296 (res 38 s3290 (res 88 s3253 (res 1 s3327 (res 72 (res 94 s3268 (res 90 s3388 (res 121 (res 18 (res 6 s3287 (res 109 s3215 (res 54 (res 37 (res 32 s3293 (res 36 s3159 (res 57 (res 33 (res 61 (pos h 1 33 4 24 rfl) s3006) (neg h 0 32 1 90 rfl)) s3060))) (neg h 1 1 36 72 rfl)) (neg h 2 6 16 32 rfl)))) (neg h 1 18 4 72 rfl)) (neg h 0 88 33 2 rfl)))) (neg h 0 72 1 50 rfl)))))) s3390) s3377) rfl
  have s3392 := weaken (e:=0x20000000000000000000001) (f:=0xc000000000000000000000000000000)
    (res 126 (res 105 (res 22 s3296 (res 104 s3265 (res 38 s3290 (res 88 s3253 (res 1 s3327 (res 73 (res 72 s3271 (res 54 s3299 (res 121 (pos h 2 73 16 32 rfl) (res 6 (res 90 (res 74 (res 106 (res 111 (pos h 0 0 105 6 rfl) (res 37 s3243 (res 53 s3234 (res 21 s3237 (res 5 (res 4 s3165 (res 29 (res 78 (res 45 (res 13 (res 8 s3183 (res 49 s3315 (res 61 (pos h 2 13 16 32 rfl) (res 9 (res 41 (res 25 (res 57 (pos h 2 9 16 32 rfl) (neg h 1 49 4 8 rfl)) (neg h 1 1 36 24 rfl)) (neg h 1 1 20 40 rfl)) (neg h 0 8 1 114 rfl))))) s3011) s3010) (neg h 0 4 33 74 rfl)) s3008)) (neg h 2 5 16 32 rfl)))))) (neg h 0 104 17 2 rfl)) (neg h 0 72 49 2 rfl)) (neg h 0 88 33 2 rfl)) (neg h 2 6 16 32 rfl))))) s3391)))))) s3390) s3377) rfl
  have s3393 := weaken (e:=0x8000200020002000000000000000001) (f:=0)
    (res 18 (pos h 0 0 105 18 rfl) (res 34 (pos h 0 0 89 34 rfl) (res 50 (pos h 0 0 73 50 rfl) (res 121 (pos h 2 73 16 32 rfl) (res 2 (res 125 s3206 s2872) (neg h 2 2 16 32 rfl)))))) rfl
  have s3394 := weaken (e:=0x20000000000000000000001) (f:=0x4000000000000000000000000000000)
    (res 126 (res 1 s3327 (res 88 s3253 (res 38 s3290 (res 105 (res 123 (res 73 s3393 (res 125 s3380 (res 121 (res 53 (res 120 s3247 (res 2 (pos h 0 0 121 2 rfl) (res 110 s2876 (res 74 s3234 (neg h 1 2 36 72 rfl))))) (neg h 1 1 52 72 rfl)) s2872))) s3392) s3390)))) s3377) rfl
  have s3395 := weaken (e:=0xa000200000000000000000000000001) (f:=0)
    (res 126 (res 104 s3265 (res 120 s3247 (res 6 s3287 (res 2 (pos h 0 0 121 2 rfl) (res 94 s2862 (res 90 (res 88 (pos h 0 88 33 2 rfl) (res 72 (pos h 0 72 33 18 rfl) (neg h 2 72 16 32 rfl))) (neg h 1 2 4 88 rfl))))))) s3377) rfl
  have s3397 := weaken (e:=0x20000200000000000040000000000000) (f:=0)
    (res 126 (res 124 s3085 (res 104 s3265 (res 32 s3293 (res 52 s3113 (neg h 1 32 20 72 rfl))))) s3377) rfl
  have s3398 := weaken (e:=0) (f:=0x40001100000000)
    (res 126 (res 45 (res 44 s3105 (res 41 (res 40 s3267 (neg h 1 32 4 8 rfl)) s3063)) s3009) s3377) rfl
  have s3399 := weaken (e:=0x8000200000000000000000100000001) (f:=0)
    (res 121 s3395 (res 125 (res 18 (pos h 0 0 105 18 rfl) (res 50 (pos h 0 32 73 18 rfl) s3382)) s2872)) rfl
  have s3400 := weaken (e:=0x8000200000000000000000000000001) (f:=0x20000000000000000000000)
    (res 126 (res 104 s3265 (res 22 s3296 (res 121 s3395 (res 125 (res 124 s3085 (res 54 s3397 (res 32 s3399 (res 52 (res 36 (res 53 s3141 (res 38 s3122 (res 42 (res 6 (res 81 (pos h 0 0 81 42 rfl) (res 85 s3236 (res 111 (pos h 0 0 105 6 rfl) (res 4 s3125 (res 93 (res 77 (res 34 s3209 (res 109 (pos h 2 77 16 32 rfl) (neg h 0 32 77 2 rfl))) (neg h 0 4 73 34 rfl)) (neg h 1 81 4 8 rfl)))))) (neg h 2 6 16 32 rfl)) s3042))) s3398) (neg h 1 32 20 72 rfl))))) s2872)))) s3377) rfl
  have s3401 := weaken (e:=0x20000000000000000000000000000001) (f:=0x40000100000000)
    (res 126 (res 124 s3085 (res 41 (res 36 (res 40 s3267 (res 86 s3297 (res 38 s3122 (res 116 (res 57 (res 118 s3112 (res 56 s3249 (res 70 s3288 (res 100 (res 102 s3121 (neg h 2 70 16 32 rfl)) (neg h 1 32 68 24 rfl))))) s3060) (neg h 1 32 84 8 rfl))))) s3398) s3063)) s3377) rfl
  have s3402 := weaken (e:=0x20002000000000000000000100000001) (f:=0)
    (res 18 s3215 (res 50 s3212 s3382)) rfl
  have s3403 := weaken (e:=0x20000000000000000000000000000001) (f:=0x200000000000040000000000000)
    (res 126 (res 2 s3206 (res 1 s3327 (res 32 (res 33 s3321 (res 34 s3203 (res 109 s3402 (res 5 (res 37 (res 4 s3165 (res 36 s3159 (res 13 (res 45 (res 114 s3219 (res 82 s3216 (neg h 2 2 80 32 rfl))) s3009) s3011))) (neg h 1 33 4 72 rfl)) (neg h 1 1 4 104 rfl))))) s3401))) s3377) rfl
  have s3404 := weaken (e:=0x20000000000000000000000000000001) (f:=0x200020000000000000000000000)
    (res 126 (res 124 s3085 (res 54 (res 73 s3299 (res 52 s3113 (res 121 (res 120 s3247 (res 48 s3275 (neg h 1 48 4 72 rfl))) (neg h 2 73 16 32 rfl)))) s3403)) s3377) rfl
  have s3405 := weaken (e:=0x8000000000000000000000000000001) (f:=0x4000000000000000000000000000000)
    (res 126 (res 89 s3394 (res 1 s3327 (res 105 s3400 (res 125 s3404 (res 121 (res 37 (res 21 (res 6 s3287 (res 2 (pos h 0 0 121 2 rfl) (res 90 s3243 (res 106 s3237 (res 94 (res 74 (res 33 s3324 (res 53 s3234 (neg h 1 33 20 72 rfl))) (neg h 2 74 16 32 rfl)) (neg h 1 2 4 88 rfl)))))) (neg h 1 1 20 104 rfl)) (neg h 1 1 36 88 rfl)) s2872))))) s3377) rfl
  have s3407 := weaken (e:=0x20002000000001) (f:=0x4000000000000000000000000000000)
    (res 126 (res 90 s3243 (res 36 s3159 (res 123 s3405 (res 1 s3327 (res 74 s3234 (res 106 (res 21 s3237 (res 32 s3231 (res 54 (res 73 s3299 (res 72 (res 93 s3181 (neg h 1 1 20 72 rfl)) (neg h 0 72 1 50 rfl))) s3398))) (neg h 2 74 16 32 rfl))))))) s3377) rfl
  have s3408 := weaken (e:=1) (f:=0x24000000000000000000000000000000)
    (res 126 (res 89 s3394 (res 1 s3327 (res 37 (res 36 s3159 (res 53 s3407 (res 73 (res 17 (res 46 (res 54 s3299 (res 16 s3309 (res 81 s3317 (res 45 (res 32 (res 119 (res 117 (res 82 s3216 (res 114 s3213 (res 2 (pos h 0 0 117 2 rfl) (res 34 (pos h 0 32 85 2 rfl) (neg h 2 2 80 32 rfl))))) (neg h 1 81 36 8 rfl)) (neg h 0 16 65 38 rfl)) s3398) s3009)))) s3015) (neg h 1 17 36 72 rfl)) (neg h 1 1 52 72 rfl)))) (neg h 1 1 36 88 rfl)))) s3377) rfl
  have s3409 := weaken (e:=0x200000000001) (f:=0x4000000000000000000000000000000)
    (res 125 (res 89 s3394 (res 105 (res 54 s3397 (res 32 (res 34 s3203 (res 2 s3206 (res 82 s3216 (res 114 s3213 (neg h 2 2 80 32 rfl))))) s3401)) s3404)) s3408) rfl
  have s3410 := weaken (e:=1) (f:=0x4000000000000000000000000000000)
    (res 89 s3394 (res 125 (res 105 (res 22 s3296 (res 54 s3397 (res 45 s3409 (res 4 (res 36 (res 6 s3125 (res 38 s3122 (neg h 2 6 16 32 rfl))) s3009) s3010)))) s3404) s3408)) rfl
  have s3411 := weaken (e:=0x20000000000000000400000004000000) (f:=0x10000000100)
    (res 56 s3167 (res 24 s3170 (neg h 2 8 16 32 rfl))) rfl
  have s3413 := weaken (e:=0x101) (f:=0)
    (res 126 (res 122 (res 5 s3246 (res 1 s3327 (res 9 s3273 (res 13 s3192 (neg h 1 1 4 8 rfl))))) s3410) s3377) rfl
  have s3414 := weaken (e:=0x10000000000000000000001) (f:=0)
    (res 126 (res 122 (res 5 s3246 (res 1 s3327 (res 93 s3172 (res 89 s3253 (neg h 1 1 4 88 rfl))))) s3410) s3377) rfl
  have s3415 := weaken (e:=0x1000000000000000000000000000001) (f:=0)
    (res 126 (res 122 (res 5 s3246 (res 1 s3327 (res 125 s3166 (res 121 s3247 (neg h 1 1 4 120 rfl))))) s3410) s3377) rfl
  have s3416 := weaken (e:=1) (f:=0)
    (res 126 (res 1 s3327 (res 122 (res 5 s3246 (res 8 s3413 (res 88 s3414 (res 120 s3415 (res 40 (res 45 s3186 (res 41 s3267 (neg h 1 1 4 40 rfl))) (neg h 2 8 80 32 rfl)))))) s3410)) s3377) rfl
  have s3417 := weaken (e:=0) (f:=0x10000000000000000)
    (res 0 s3416 (ends hn)) rfl
  have s3418 := weaken (e:=0x20000000000000000) (f:=0)
    (res 64 (res 126 s3325 s3377) s3417) rfl
  have s3419 := weaken (e:=0x10000000000) (f:=34)
    (res 0 s3416 (res 62 (res 105 s3266 (res 58 (res 109 s3185 (neg h 1 1 4 104 rfl)) s3047)) s3074)) rfl
  have s3420 := weaken (e:=0x10000000000) (f:=0x102)
    (res 126 (res 0 s3416 (res 62 (res 5 (res 4 s3165 (res 12 (res 13 s3111 (res 50 (res 54 (res 58 (pos h 1 50 4 8 rfl) s3029) s3011) s3038)) (neg h 1 0 4 8 rfl))) s3419) s3074)) s3377) rfl
  have s3421 := weaken (e:=0x202) (f:=0x20002200000000000000000000000000)
    (res 65 s3418 (res 69 (res 77 (pos h 1 1 68 8 rfl) (res 85 (res 93 (pos h 1 1 84 8 rfl) (neg h 2 77 16 32 rfl)) (neg h 1 65 20 40 rfl))) (neg h 1 65 4 40 rfl))) rfl
  have s3422 := weaken (e:=0x202) (f:=0x2200000000000000000000000100)
    (res 65 s3418 (res 0 s3416 (res 69 (res 125 (res 57 (pos h 1 1 68 56 rfl) s3361) s3421) (neg h 1 65 4 40 rfl)))) rfl
  have s3423 := weaken (e:=0x10000000000) (f:=0x110)
    (res 64 (res 126 (res 0 s3416 (res 1 (res 41 s3267 (res 30 (res 12 (res 13 s3111 (res 109 s3107 (res 50 (res 54 (res 58 (res 62 (pos h 1 50 4 8 rfl) (res 9 (res 105 (res 125 s3397 (res 86 s3295 (res 123 (pos h 0 40 65 18 rfl) (res 29 (res 95 (res 90 (res 28 s3093 (res 24 (pos h 0 24 5 66 rfl) (neg h 1 0 4 24 rfl))) (neg h 0 8 33 82 rfl)) (neg h 0 4 9 82 rfl)) (neg h 2 13 16 96 rfl))))) s3422) s3056)) s3029) s3011) s3038))) (neg h 1 0 4 8 rfl)) s3055)) s3420)) s3377) s3417) rfl
  have s3424 := weaken (e:=0x200000000000000010000000000) (f:=0x100)
    (res 0 s3416 (res 65 s3418 (res 126 (res 41 s3267 (res 22 (res 4 (res 109 s3134 (res 30 (res 101 s3161 (res 33 (res 32 s3321 (res 54 (res 73 (res 5 s3165 (res 58 (res 125 s3397 (res 123 (pos h 0 40 65 18 rfl) (res 89 (res 90 (res 16 s3281 (res 121 (pos h 2 73 16 32 rfl) (res 18 (pos h 1 18 36 72 rfl) (neg h 0 16 105 2 rfl)))) (neg h 0 8 33 82 rfl)) (neg h 1 65 36 24 rfl)))) s3047)) (neg h 1 65 36 8 rfl)) s3063)) (neg h 1 33 68 8 rfl))) s3055)) s3423) s3064)) s3377))) rfl
  have s3425 := weaken (e:=0x10000000000) (f:=0x100)
    (res 126 (res 0 s3416 (res 65 s3418 (res 41 s3267 (res 22 (res 1 (res 4 (res 109 s3134 (res 105 s3424 (res 69 (res 9 s3422 (res 62 s3164 s3056)) (neg h 1 65 4 40 rfl)))) s3423) s3420) s3064)))) s3377) rfl
  have s3426 := weaken (e:=0x200040000000000012) (f:=0x20002000000000000000000000000000)
    (res 0 s3416 (res 77 s3137 (res 38 s2766 (res 93 (res 25 (pos h 1 1 68 24 rfl) s3062) (neg h 2 77 16 32 rfl))))) rfl
  have s3427 := weaken (e:=0x200040000000000012) (f:=0x2000000000000000000000000000)
    (res 126 (res 0 s3416 (res 68 s3163 (res 5 s3165 (res 58 (res 125 (res 124 s3085 (res 56 s3167 (neg h 1 0 68 56 rfl))) s3426) s3047)))) s3377) rfl
  have s3428 := weaken (e:=0x20000000000000200000010000000002) (f:=0)
    (res 126 (res 0 s3416 (res 64 (res 122 s3244 (res 8 (res 9 s3273 (res 54 (res 124 s3085 (res 42 s3176 (res 66 s3205 (res 52 s3113 (res 57 (pos h 1 1 68 56 rfl) (res 10 s3179 (res 72 (res 123 (res 90 s2844 (neg h 2 10 80 32 rfl)) (neg h 0 0 57 66 rfl)) (neg h 1 0 52 72 rfl)))))))) s3065)) s3425)) s3417)) s3377) rfl
  have s3430 := weaken (e:=0x10000000022) (f:=0x200000000000010)
    (res 126 (res 0 s3416 (res 8 (res 9 s3273 (res 54 (res 41 s3267 (res 22 (res 6 (res 25 (res 38 (pos h 2 6 16 32 rfl) (res 29 (pos h 1 1 4 24 rfl) s3008)) (neg h 2 9 16 32 rfl)) s3061) s3064)) s3065)) s3425)) s3377) rfl
  have s3431 := weaken (e:=0x2000000000010000000002) (f:=0x20002000000000004000000000000010)
    (res 126 (res 0 s3416 (res 8 (res 9 s3273 (res 54 (res 41 s3267 (res 22 (res 5 (res 57 (res 56 s3249 (res 61 (pos h 1 1 4 56 rfl) (res 58 (res 6 (res 77 s3191 (res 16 s3227 (res 38 (pos h 2 6 16 32 rfl) (res 93 (res 17 (res 25 (pos h 1 17 68 8 rfl) s3062) s3068) (neg h 2 77 16 32 rfl))))) s3007) s3021))) s3430) s3020) s3064)) s3065)) s3425)) s3377) rfl
  have s3432 := weaken (e:=0x10000000002) (f:=0x2200000000000000000000000000)
    (res 126 (res 0 s3416 (res 65 s3418 (res 8 (res 9 s3273 (res 54 (res 69 (res 4 s3427 (res 125 s3428 (res 85 (res 62 (res 73 s3272 (res 101 (res 117 (pos h 2 69 16 32 rfl) (neg h 1 65 52 8 rfl)) (neg h 1 65 36 8 rfl))) s3431) (neg h 1 65 20 40 rfl)))) (neg h 1 65 4 40 rfl)) s3065)) s3425))) s3377) rfl
  have s3433 := weaken (e:=0x2000000000000000010000000002) (f:=0)
    (res 126 (res 65 s3418 (res 0 s3416 (res 64 (res 8 (res 9 s3273 (res 54 (res 41 s3267 (res 22 (res 108 s3103 (res 36 s3131 (res 58 s3185 (res 4 s3134 (res 104 (res 72 (res 5 (res 123 (res 122 s3184 (res 57 (res 74 (pos h 0 8 49 66 rfl) s2845) s3430)) (neg h 0 0 65 58 rfl)) s3047) (neg h 1 0 36 72 rfl)) (neg h 1 0 4 104 rfl)))))) s3064)) s3065)) s3425) s3417))) s3377) rfl
  have s3434 := weaken (e:=0x10000000002) (f:=16)
    (res 0 s3416 (res 126 (res 109 s3433 (res 105 (res 62 s3266 (res 8 (res 30 s3269 (res 9 s3273 (res 54 (res 41 s3267 (res 22 (res 5 (res 37 (res 57 (res 36 s3159 (res 61 (pos h 1 1 4 56 rfl) (res 6 (res 38 (pos h 2 6 16 32 rfl) s3006) s3007))) s3430) s3019) s3020) s3064)) s3065))) s3425)) s3432)) s3377)) rfl
  have s3435 := weaken (e:=0x10000000002) (f:=0)
    (res 65 s3418 (res 126 (res 0 s3416 (res 8 (res 9 s3273 (res 54 (res 109 s3433 (res 105 (res 125 s3397 (res 4 (res 77 s3137 (res 69 s3427 (res 93 (res 73 (res 92 s3091 (res 20 s3119 (res 72 s3271 (neg h 1 0 20 72 rfl)))) (neg h 1 65 4 8 rfl)) (neg h 2 77 16 32 rfl)))) s3434)) s3432)) s3065)) s3425)) s3377)) rfl
  have s3436 := weaken (e:=0x20000000000000010000000000) (f:=0x20000000000000000000000000000000)
    (res 126 (res 0 s3416 (res 1 s3435 (res 62 (res 105 s3266 (res 5 (res 8 (res 9 s3273 (res 117 (res 21 (pos h 2 5 16 96 rfl) (neg h 1 1 20 104 rfl)) (neg h 1 1 116 8 rfl))) s3425) s3419)) s3074))) s3377) rfl
  have s3437 := weaken (e:=0x10000000000) (f:=0x2000000000000000000000000000)
    (res 126 (res 64 (res 1 s3435 (res 8 (res 9 s3273 (res 41 s3267 (res 69 (res 101 (res 122 s3244 (res 90 s3241 (res 125 (res 42 s3176 (res 10 s3179 (neg h 2 10 80 32 rfl))) s3436))) (neg h 1 1 100 8 rfl)) (neg h 1 1 68 40 rfl)))) s3425)) s3417) s3377) rfl
  have s3438 := weaken (e:=0x10000000000) (f:=0)
    (res 126 (res 65 s3418 (res 0 s3416 (res 64 (res 8 (res 9 s3273 (res 54 (res 1 s3435 (res 62 (res 5 (res 105 s3266 (res 4 s3165 (res 109 (res 108 s3103 (res 36 s3131 (res 26 s3188 (res 58 s3185 (res 104 (res 72 (res 91 (res 123 (res 122 s3184 (res 74 (res 121 (pos h 0 72 49 2 rfl) (res 25 (pos h 0 8 17 66 rfl) (neg h 2 9 16 96 rfl))) s2845)) (neg h 0 0 65 58 rfl)) (neg h 0 0 65 26 rfl)) (neg h 1 0 36 72 rfl)) (neg h 1 0 4 104 rfl)))))) s3437))) s3419) s3074)) s3065)) s3425) s3417))) s3377) rfl
  have s3439 := weaken (e:=0x20000000000400000000000000) (f:=0x1000000000000000000000000000)
    (res 126 (res 40 s3438 (res 100 s3157 (res 32 s3239 (neg h 1 32 68 8 rfl)))) s3377) rfl
  have s3440 := weaken (e:=0x2000000000000000000000000000) (f:=0x20000000000000000000000000000002)
    (res 64 (res 40 s3438 (res 0 s3416 (res 65 s3418 (res 126 (res 108 s3103 (res 62 (res 44 s3104 (res 4 (res 5 s3165 (res 58 (res 101 s3439 (res 82 s3214 (res 83 (res 68 (res 86 s3133 (res 87 (res 123 s3334 (res 122 (res 104 s3184 (res 22 s3134 (res 41 (res 69 s3163 (res 121 (res 120 s3247 (res 89 (res 88 s3253 (res 9 (pos h 2 9 80 32 rfl) (res 72 (res 77 s3190 (neg h 1 1 68 8 rfl)) (neg h 2 72 16 32 rfl)))) (neg h 1 65 36 24 rfl))) (neg h 1 1 4 120 rfl))) s3064))) (neg h 0 0 1 122 rfl))) (neg h 0 0 1 86 rfl))) (neg h 1 0 68 40 rfl)) (neg h 0 0 1 82 rfl)))) s3047)) (neg h 1 0 4 40 rfl))) s3074)) s3377)))) s3417) rfl
  have s3441 := weaken (e:=0x2000000000000000000000000000) (f:=2)
    (res 64 (res 40 s3438 (res 126 (res 0 s3416 (res 62 (res 108 s3103 (res 82 s3214 (res 44 s3104 (res 68 (res 83 (res 4 (res 69 s3163 (res 86 s3133 (res 5 s3165 (res 87 (res 58 (res 123 s3334 (res 101 s3439 (res 125 (res 85 s3365 (res 117 s2991 (neg h 2 69 16 32 rfl))) s3440))) s3047) (neg h 0 0 1 86 rfl))))) (neg h 1 0 4 40 rfl)) (neg h 0 0 1 82 rfl)) (neg h 1 0 68 40 rfl))))) s3074)) s3377)) s3417) rfl
  have s3442 := weaken (e:=0x20000000000000004400000000000000) (f:=0x20000000000000000000000100)
    (res 40 s3438 (res 0 s3416 (res 126 (res 124 s3085 (res 60 s3086 (res 56 s3167 (res 84 (res 116 (res 4 (res 85 s3145 (res 117 s3139 (res 69 s3164 (neg h 2 69 16 32 rfl)))) (neg h 1 0 4 56 rfl)) (neg h 1 0 116 8 rfl)) (neg h 1 0 84 40 rfl))))) s3377))) rfl
  have s3443 := weaken (e:=0) (f:=0x20000000000000000000000022)
    (res 126 (res 0 s3416 (res 109 s3441 (res 9 (res 8 s3273 (res 62 (res 58 (res 105 (res 125 s3442 (res 121 (res 25 (pos h 2 9 16 96 rfl) (neg h 1 1 100 24 rfl)) (neg h 1 1 4 120 rfl))) (neg h 1 1 4 104 rfl)) s3047) s3074)) (neg h 1 1 100 8 rfl)))) s3377) rfl
  have s3444 := weaken (e:=0) (f:=0x20000000000000000000000002)
    (res 126 (res 0 s3416 (res 109 s3441 (res 62 (res 9 (res 8 s3273 (res 5 (res 4 s3165 (res 12 (res 13 s3111 (res 50 (res 54 (res 58 (pos h 1 50 4 8 rfl) s3029) s3011) s3038)) (neg h 1 0 4 8 rfl))) s3443)) (neg h 1 1 100 8 rfl)) s3074))) s3377) rfl
  have s3445 := weaken (e:=0x4000000000000000) (f:=16)
    (res 126 (res 0 s3416 (res 40 s3438 (res 44 (res 45 s3105 (res 18 (res 58 (res 22 (pos h 1 18 4 40 rfl) s3010) s3027) s3037)) (neg h 1 0 4 40 rfl)))) s3377) rfl
  have s3446 := weaken (e:=0x20000000004000000000000000) (f:=0)
    (res 126 (res 40 s3438 (res 0 s3416 (res 36 s3158 (res 4 (res 5 s3165 (res 58 (res 32 s3239 (res 44 (res 54 (res 45 s3105 (res 50 (pos h 1 50 4 8 rfl) s3036)) s3398) (neg h 1 32 4 8 rfl))) s3047)) s3445)))) s3377) rfl
  have s3447 := weaken (e:=0) (f:=2)
    (res 0 s3416 (res 62 (res 101 s3446 s3444) s3074)) rfl
  have s3448 := weaken (e:=0x4400000000000000) (f:=0x2000000000000000000000000000)
    (res 65 s3418 (res 4 (res 69 s3164 (res 101 s3446 (res 73 (res 105 (res 8 s3272 (res 125 s3442 (res 121 (res 89 (pos h 2 73 16 32 rfl) (neg h 1 65 36 24 rfl)) (neg h 1 65 4 56 rfl)))) (neg h 1 65 4 40 rfl)) (neg h 1 65 36 8 rfl)))) s3445)) rfl
  have s3449 := weaken (e:=0x4400000000000000) (f:=0x100)
    (res 65 s3418 (res 0 s3416 (res 4 (res 109 (res 22 s3134 (res 41 (res 44 s3104 (res 69 s3164 (res 101 s3446 (res 36 (res 125 s3442 (res 54 s3131 (res 121 (res 89 (res 9 (pos h 2 9 80 32 rfl) s3065) (neg h 1 65 36 24 rfl)) (neg h 1 65 4 56 rfl)))) (neg h 1 0 36 8 rfl))))) s3064)) s3448) s3445))) rfl
  have s3450 := weaken (e:=0x4400000000000000) (f:=0)
    (res 65 s3418 (res 4 (res 69 s3164 (res 8 (res 73 s3272 (res 77 s3191 (neg h 1 65 4 8 rfl))) s3449)) s3445)) rfl
  have s3451 := weaken (e:=0x110) (f:=0x20200000000000000000)
    (res 126 (res 64 (res 0 s3416 (res 65 s3418 (res 9 s3273 (res 54 (res 73 (res 109 s2791 (res 118 s3298 (res 105 (res 30 s3269 (res 86 s3295 (res 125 s3397 (res 95 (res 93 (res 38 s2766 (res 6 (pos h 0 4 89 2 rfl) (neg h 2 6 80 32 rfl))) (neg h 2 77 16 32 rfl)) (neg h 0 0 65 30 rfl))))) (neg h 1 65 4 40 rfl)))) (neg h 1 65 4 8 rfl)) s3065)))) s3417) s3377) rfl
  have s3452 := weaken (e:=0x100) (f:=32)
    (res 40 s3438 (res 126 (res 0 s3416 (res 1 (res 58 (res 62 s3450 (res 4 (res 41 (res 9 s3273 (res 77 s3191 (res 54 (res 69 (res 109 (pos h 1 1 68 40 rfl) s3427) s3451) s3065))) s3054) s3020)) s3047) s3447)) s3377)) rfl
  have s3453 := weaken (e:=0x200000000000000000) (f:=32)
    (res 1 (res 64 (res 40 s3438 (res 126 (res 0 s3416 (res 58 (res 62 s3450 (res 8 s3452 (res 9 (res 4 (res 41 (res 68 s3163 (res 77 (pos h 1 1 68 8 rfl) (res 109 (pos h 1 1 68 40 rfl) (res 54 s3427 (res 105 (res 86 s3295 (res 95 (res 30 (pos h 0 4 65 26 rfl) (res 33 (res 32 s3321 (res 36 (res 37 s3159 (res 26 (res 125 s3411 (res 93 (res 92 s3091 (res 24 s3173 (neg h 1 0 68 24 rfl))) (neg h 2 77 16 32 rfl))) s3046)) s3398)) s3073)) (neg h 0 68 9 18 rfl))) s3422))))) s3054) s3020) s3056))) s3047)) s3377)) s3417) s3447) rfl
  have s3454 := weaken (e:=0) (f:=0x20002000000020000000000000000020)
    (res 0 s3416 (res 65 s3418 (res 126 (res 69 s3453 (res 105 (res 104 s3265 (res 8 s3452 (res 58 (res 121 (res 93 (res 120 s3247 (res 24 s3173 (neg h 2 8 16 96 rfl))) (neg h 2 77 16 32 rfl)) (neg h 1 65 4 56 rfl)) s3047))) (neg h 1 65 4 40 rfl))) s3377))) rfl
  have s3455 := weaken (e:=0) (f:=0x2000000020000000000000000020)
    (res 0 s3416 (res 65 s3418 (res 1 (res 40 s3438 (res 69 s3453 (res 73 (res 8 s3452 (res 58 (res 62 s3450 (res 105 (res 125 (res 53 (pos h 1 1 52 72 rfl) (res 26 s3411 (res 16 (res 18 s3197 (res 54 s3397 (neg h 1 18 36 8 rfl))) s3040))) s3454) (neg h 1 65 4 40 rfl))) s3047)) (neg h 1 65 4 8 rfl)))) s3447))) rfl
  have s3456 := weaken (e:=0) (f:=0x20000000000000000020)
    (res 1 (res 0 s3416 (res 40 s3438 (res 65 s3418 (res 69 s3453 (res 58 (res 62 s3450 (res 8 s3452 (res 9 (res 41 (res 73 (res 109 (res 101 (pos h 1 1 100 8 rfl) (res 37 (pos h 1 1 36 72 rfl) (res 26 (res 125 s3411 (res 121 (res 89 (pos h 2 9 80 32 rfl) (neg h 1 65 36 24 rfl)) (neg h 1 65 4 56 rfl))) s3046))) s3455) (neg h 1 65 4 8 rfl)) s3054) s3056))) s3047))))) s3447) rfl
  have s3457 := weaken (e:=0) (f:=0x20000020000000000000000000000020)
    (res 40 s3438 (res 0 s3416 (res 65 s3418 (res 69 s3453 (res 58 (res 62 s3450 (res 8 s3452 (res 9 (res 41 (res 121 (res 89 (pos h 2 9 80 32 rfl) (neg h 1 65 36 24 rfl)) (neg h 1 65 4 56 rfl)) s3054) s3056))) s3047))))) rfl
  have s3458 := weaken (e:=0) (f:=0x20000000000000000000000020)
    (res 1 (res 0 s3416 (res 69 s3453 (res 58 (res 62 s3450 (res 8 s3452 (res 9 (res 4 (res 125 (res 117 (pos h 1 1 116 8 rfl) (res 85 s3365 (neg h 2 69 16 32 rfl))) s3457) s3020) s3056))) s3047))) s3447) rfl
  have s3459 := weaken (e:=0) (f:=32)
    (res 126 (res 65 s3418 (res 0 s3416 (res 64 (res 8 s3452 (res 77 (res 76 s3109 (res 54 s2792 (res 68 (res 119 (res 101 (res 90 s3241 (res 82 (pos h 0 64 37 18 rfl) (res 94 s3160 (res 86 (pos h 0 68 33 18 rfl) (neg h 1 82 4 8 rfl))))) s3458) (neg h 0 0 65 54 rfl)) (neg h 1 0 68 8 rfl)))) s3456)) s3417))) s3377) rfl
  have s3460 := weaken (e:=16) (f:=0)
    (res 5 (res 126 s3165 s3377) s3459) rfl
  have s3461 := weaken (e:=0) (f:=0x100000000000)
    (res 4 s3460 (res 0 s3416 (res 40 s3438 (neg h 1 0 4 40 rfl)))) rfl
  have s3462 := weaken (e:=0x4000000000000000) (f:=0)
    (res 4 s3460 s3445) rfl
  have s3463 := weaken (e:=0x200000000000) (f:=0)
    (res 44 (res 126 s3105 s3377) s3461) rfl
  have s3464 := weaken (e:=0) (f:=0x20000000000)
    (res 62 s3462 (res 40 s3438 s3054)) rfl
  have s3465 := weaken (e:=0) (f:=0x40000)
    (res 45 s3463 (res 0 s3416 s3037)) rfl
  have s3466 := weaken (e:=0) (f:=0x400000000000000)
    (res 45 s3463 (res 40 s3438 s3027)) rfl
  have s3467 := weaken (e:=0) (f:=0x400000)
    (res 45 s3463 (res 4 s3460 s3010)) rfl
  have s3468 := weaken (e:=0x4000000000000000000000) (f:=0)
    (res 18 (res 58 (res 126 (pos h 1 18 68 40 rfl) s3377) s3466) s3465) rfl
  have s3469 := weaken (e:=0x4000000000000000000000000000000) (f:=0)
    (res 22 (res 18 (res 126 (pos h 1 18 4 104 rfl) s3377) s3465) s3467) rfl
  have s3471 := weaken (e:=0) (f:=0x400000000000000200)
    (res 4 s3460 (res 45 s3463 (res 86 s3468 (res 0 s3416 (res 111 (res 95 (res 79 s3355 (neg h 0 0 9 70 rfl)) (neg h 0 0 9 86 rfl)) (neg h 0 4 41 66 rfl)))))) rfl
  have s3472 := weaken (e:=0) (f:=0x400000000000000000)
    (res 45 s3463 (res 1 (res 5 (res 86 s3468 (res 4 s3460 (res 111 (res 9 (res 13 (pos h 1 1 4 8 rfl) (res 95 (res 79 s3355 (neg h 0 4 9 66 rfl)) (neg h 0 4 9 82 rfl))) s3471) (neg h 0 4 41 66 rfl)))) s3459) s3447)) rfl
  have s3473 := weaken (e:=0x2000000000000000000000000000000) (f:=0)
    (res 70 (res 64 s3286 s3417) s3472) rfl
  have s3474 := weaken (e:=4) (f:=0)
    (res 70 (res 58 (res 126 (pos h 1 2 68 56 rfl) s3377) s3466) s3472) rfl
  have s3475 := weaken (e:=0) (f:=0x8000000000000000000000000000000)
    (res 2 s3474 (res 0 s3416 (res 121 s3473 (neg h 0 0 121 2 rfl)))) rfl
  have s3476 := weaken (e:=0) (f:=0x2000000000000000)
    (res 2 s3474 (res 0 s3416 s3034)) rfl
  have s3477 := weaken (e:=0) (f:=0x80000000000000000)
    (res 2 s3474 (res 0 s3416 (res 65 s3418 (neg h 0 0 65 2 rfl)))) rfl
  have s3479 := weaken (e:=0x1000000000000000) (f:=0)
    (res 61 (res 126 s3087 s3377) s3476) rfl
  have s3481 := weaken (e:=0x200000) (f:=0)
    (res 61 (res 41 (res 1 (pos h 1 1 20 40 rfl) s3447) s3464) s3476) rfl
  have s3483 := weaken (e:=0x800000000000000000) (f:=0)
    (res 67 (res 123 s3352 s3475) s3477) rfl
  have s3484 := weaken (e:=0) (f:=0x100000)
    (res 60 s3479 (res 0 s3416 (res 40 s3438 (neg h 1 0 20 40 rfl)))) rfl
  have s3491 := weaken (e:=0) (f:=0x200000000000000000)
    (res 71 s3483 (res 2 s3474 (res 0 s3416 (neg h 0 0 69 2 rfl)))) rfl
  have s3492 := weaken (e:=0x20000000000000000000000000000000) (f:=0)
    (res 20 (res 22 s3116 s3467) s3484) rfl
  have s3495 := weaken (e:=0x2000000000000000000000000000) (f:=0)
    (res 69 (res 1 (res 41 (pos h 1 1 68 40 rfl) s3464) s3447) s3491) rfl
  have s3496 := weaken (e:=0x40000000000000000000000) (f:=0)
    (res 125 s3492 (res 64 (res 123 (res 121 s3473 s2849) s3475) s3417)) rfl
  have s3497 := weaken (e:=0) (f:=0x20000)
    (res 125 s3492 (res 121 s3473 (res 21 s3481 (neg h 1 17 4 104 rfl)))) rfl
  have s3499 := weaken (e:=0) (f:=0x8000000000000000000000000000)
    (res 109 s3495 (res 0 s3416 (res 2 s3474 (neg h 0 0 109 2 rfl)))) rfl
  have s3500 := weaken (e:=0x10000) (f:=0)
    (res 17 (res 126 s3309 s3377) s3497) rfl
  have s3501 := weaken (e:=0x200000000000000000000000000) (f:=0)
    (res 111 (res 64 (res 70 (pos h 0 64 41 6 rfl) s3472) s3417) s3499) rfl
  have s3502 := weaken (e:=0x400000000000000000000000000) (f:=0)
    (res 111 (res 64 (res 69 (pos h 0 64 5 42 rfl) s3491) s3417) s3499) rfl
  have s3503 := weaken (e:=0) (f:=0x800000000000000000000000)
    (res 16 s3500 (res 90 s3496 (res 21 s3481 (neg h 0 16 5 74 rfl)))) rfl
  have s3504 := weaken (e:=0) (f:=0x2000000000000000000000)
    (res 105 s3501 (res 125 s3492 (res 65 s3418 (neg h 1 65 20 40 rfl)))) rfl
  have s3507 := weaken (e:=0) (f:=0x4000000000000000000)
    (res 106 s3502 (res 90 s3496 (res 122 s3469 (neg h 2 74 16 32 rfl)))) rfl
  have s3513 := weaken (e:=0) (f:=0)
    (res 85 (res 74 (res 64 (res 95 (pos h 0 64 21 10 rfl) s3503) s3417) s3507) s3504) rfl
  exact impossible s3513

lemma complement_one {b u : ℕ} (h1 : b &&& u = 0) (h2 : u &&& 127 = u) :
    (127 ^^^ (b ||| u)) ||| u = 127 ^^^ b ∧ (127 ^^^ (b ||| u)) &&& u = 0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have a := congrArg (fun n : ℕ => n.testBit i) h1 <;>
    have e := congrArg (fun n : ℕ => n.testBit i) h2 <;>
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.zero_testBit] at * <;> grind

lemma Good.rev (h : Good p) : Good (fun i => p (127 ^^^ i)) := by
  intro k b u v hk c hb hx hy hz
  simp only [legal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hk,au⟩,av⟩,uv⟩,pu⟩,pv⟩,mu⟩,mv⟩ := hk
  have xu : (b ||| v) &&& u = 0 := by rw [Nat.and_or_distrib_right,au,Nat.and_comm v,uv]; simp
  have xv : (b ||| u) &&& v = 0 := by rw [Nat.and_or_distrib_right,av,uv]; simp
  have cu := complement_one xu mu
  rw [Nat.or_assoc b v u,Nat.or_comm v u,← Nat.or_assoc] at cu
  have cv := complement_one xv mv
  have h' : legal k (127 ^^^ (b ||| u ||| v)) u v = true := by
    simp only [legal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hk,cu.2⟩,cv.2⟩,uv⟩,pu⟩,pv⟩,mu⟩,mv⟩
  apply h _ _ _ _ h' c hz
  · rwa [cu.1]
  · rwa [cv.1]
  · rwa [cu.1,(complement_one av mv).1]

lemma full_change (h : Good p) (he : p 63 ≠ p 127) :
    p 0 = p 63 ∧ p 64 = p 63 := by
  cases ha : p 63 <;> cases hb : p 127
  · exact (he (ha.trans hb.symm)).elim
  · simpa using endpoint h.neg (by simp [ha]) (by simp [hb])
  · exact endpoint h ha hb
  · exact (he (ha.trans hb.symm)).elim

lemma empty_change (h : Good p) (he : p 0 ≠ p 64) : p 63 ≠ p 0 := by
  have hh : p 64 ≠ p 0 := he.symm
  have hx : p 63 = p 64 := (full_change h.rev hh).2
  exact fun heq => hh (hx.symm.trans heq)

/-- The last bit selects an arbitrary subset of the last block. -/
def word (z : Finset ℕ) (m : ℕ) : Finset ℕ :=
  ((range 6).filter (fun i => m.testBit i = true)) ∪ (if m.testBit 6 then z else ∅)

lemma mem_word {x m : ℕ} {z : Finset ℕ} :
    x ∈ word z m ↔ (x < 6 ∧ m.testBit x = true) ∨ (m.testBit 6 = true ∧ x ∈ z) := by
  cases h : m.testBit 6 <;> simp [word,h]

lemma words (z : Finset ℕ) (b u : ℕ) : word z (b ||| u) = word z b ∪ word z u := by
  ext x
  simp only [mem_union,mem_word,Nat.testBit_or,Bool.or_eq_true]
  tauto

lemma separate {z : Finset ℕ} (hz : ∀ x ∈ z, 6 ≤ x)
    {b u : ℕ} (h : b &&& u = 0) : Disjoint (word z b) (word z u) := by
  have apart (i : ℕ) (h1 : b.testBit i = true) (h2 : u.testBit i = true) : False := by
    have e := congrArg (fun n : ℕ => n.testBit i) h
    simp [Nat.testBit_and,h1,h2] at e
  apply disjoint_left.mpr
  intro x hx hy
  rcases mem_word.mp hx with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases mem_word.mp hy with ⟨h3,h4⟩|⟨h3,h4⟩
  · exact apart _ h2 h4
  · exact h1.not_ge (hz x h4)
  · exact h3.not_ge (hz x h2)
  · exact apart _ h1 h3

lemma least {z : Finset ℕ} (hz : ∀ x ∈ z, 6 ≤ x) {u i t : ℕ} (hi : i < t)
    (ht : t ≤ 6) (h : u &&& (2^t-1) = 2^i) :
    i ∈ word z u ∧ ∀ y ∈ word z u, i ≤ y := by
  have eq (j : ℕ) (hj : j < t) : u.testBit j = decide (i = j) := by
    have e := congrArg (fun n : ℕ => n.testBit j) h
    simpa only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hj,
      Bool.and_true,Nat.testBit_two_pow] using e
  refine ⟨mem_word.mpr (Or.inl ⟨hi.trans_le ht, by simp [eq i hi]⟩),?_⟩
  intro y hy
  rcases mem_word.mp hy with ⟨_,hu⟩|⟨_,h1⟩
  · by_contra! hlt
    rw [eq y (hlt.trans hi),decide_eq_true_eq] at hu
    omega
  · exact (hi.le.trans ht).trans (hz y h1)

lemma options {ι : Type} (D : ι → Finset ℕ) {u v : Finset ℕ}
    (h : ∀ x, D x = u ∨ D x = v) (s : Finset ι) :
    s.biUnion D = ∅ ∨ s.biUnion D = u ∨ s.biUnion D = v ∨ s.biUnion D = u ∪ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [biUnion_insert]
    rcases h i with he|he <;> rw [he] <;> rcases ih with e|e|e|e <;>
      rw [e] <;> simp [union_left_comm,union_comm]

lemma pattern {a : ℕ → ℕ} (shape : ∀ k < 3, block a k = {2*k,2*k+1})
    (hi : 6 ≤ start a 4) {f : Finset ℕ → Bool} (hf : OnPrefix a 4 f)
    {z : Finset ℕ} (hz : ∀ x ∈ z, 6 ≤ x) (sub : z ⊆ range (start a 4)) :
    Good (fun m => f (word z m)) := by
  intro k b u v h c hb hx hy hxy
  simp only [legal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk,au⟩,av⟩,uv⟩,pu⟩,pv⟩,_⟩,_⟩ := h
  have supp (m : ℕ) : word z m ⊆ range (start a 4) := by
    intro x hx
    rcases mem_word.mp hx with ⟨hx,_⟩|⟨_,hx⟩
    · exact mem_range.mpr (hx.trans_le hi)
    · exact sub hx
  let D (x : ↥(block a k)) := if x.val = 2*k then word z u else word z v
  have hv (x : ↥(block a k)) : x.val = 2*k ∨ x.val = 2*k+1 := by
    simpa [shape _ hk] using x.property
  have pairs : Pairwise (fun x y => Disjoint (D x) (D y)) := by
    intro x y h
    have ne : x.val ≠ y.val := fun he => h (Subtype.ext he)
    rcases hv x with hh|hh <;> rcases hv y with hh'|hh' <;>
      simp [D,hh,hh',separate hz uv,(separate hz uv).symm] <;> omega
  have anchored : Anchored (block a k) D := by
    refine ⟨pairs,fun x => ?_⟩
    rcases hv x with he|he
    · simp only [D,he,if_true]
      exact least hz (by omega) (by omega) pu
    · simp only [D,he,if_neg (show 2*k+1 ≠ 2*k by omega)]
      exact least hz (by omega) (by omega) pv
  have hD (x) : D x = word z u ∨ D x = word z v := by unfold D; split <;> simp
  apply hf k (by omega) (word z b) D (supp b)
    (fun x => by rcases hD x with h|h <;> rw [h] <;> exact supp _)
    (fun x => by rcases hD x with h|h <;> rw [h]; exact separate hz au; exact separate hz av)
    anchored
  intro s
  simp only [words] at hx hy hxy
  rcases options D hD s with h|h|h|h <;> rw [h] <;> simp [← union_assoc,hb,hx,hy,hxy]

lemma last_change {a : ℕ → ℕ} (h3 : start a 3 = 6) (hi : 6 ≤ start a 4)
    {f : Finset ℕ → Bool} (hf : OnPrefix a 4 f) (b : Finset ℕ) (hb : b ⊆ range 6) :
    ∃ z, (∀ x ∈ z, 6 ≤ x) ∧ z ⊆ range (start a 4) ∧ f b ≠ f (b ∪ z) := by
  let D (x : ↥(block a 3)) := ({x.val} : Finset ℕ)
  have hD : Anchored (block a 3) D := by
    refine ⟨fun i j hij => ?_,?_⟩
    · simpa [D] using (show i.val ≠ j.val from fun e => hij (Subtype.ext e))
    simp [D]
  have hv (x : ↥(block a 3)) : 6 ≤ x.val ∧ x.val < start a 4 := by
    simpa only [block,mem_Ico,h3] using x.property
  have hs (x) : D x ⊆ range (start a 4) :=
    singleton_subset_iff.mpr (mem_range.mpr (hv x).2)
  have hd (x) : Disjoint b (D x) :=
    disjoint_singleton_right.mpr fun h => (mem_range.mp (hb h)).not_ge (hv x).1
  obtain ⟨s,he⟩ := not_forall.mp (hf 3 (by decide) b D (hb.trans (range_mono hi)) hs hd hD)
  refine ⟨s.biUnion D,?_,?_,fun e => he e.symm⟩
  · intro y hy
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hy
    rw [mem_singleton.mp h]
    exact (hv x).1
  intro y hy
  obtain ⟨x,_,h⟩ := mem_biUnion.mp hy
  exact hs x h

lemma word_ends (z : Finset ℕ) :
    word z 0 = ∅ ∧ word z 64 = z ∧ word z 63 = range 6 ∧ word z 127 = range 6 ∪ z := by
  have a : (range 6).filter (fun i => (64 : ℕ).testBit i = true) = ∅ := by decide
  have b : (range 6).filter (fun i => (63 : ℕ).testBit i = true) = range 6 := by decide
  have c : (range 6).filter (fun i => (127 : ℕ).testBit i = true) = range 6 := by decide
  simp [word,a,b,c,show (64 : ℕ).testBit 6 = true by decide,
    show (63 : ℕ).testBit 6 = false by decide,show (127 : ℕ).testBit 6 = true by decide]

theorem no_four (n : ℕ) (hn : 0 < n) : ¬hasColoring ![2,2,2,n] := by
  intro hh
  let a : ℕ → ℕ := fun i => if i = 3 then n else 2
  have ha (i : ℕ) : 0 < a i := by unfold a; split <;> omega
  have he : (fun i : Fin (3+1) => a i.val) = ![2,2,2,n] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨f,hf⟩ := prefix_witness ha 3 (by rw [he]; exact hh)
  have h3 : start a 3 = 6 := by simp [start,sum_range_succ,a]
  have hi : 6 ≤ start a 4 := by rw [← h3]; exact (start_strict ha).monotone (by decide)
  have shape (k : ℕ) (hk : k < 3) : block a k = {2*k,2*k+1} := by
    have eh : ∀ j < 4, start a j = 2*j := by
      intro j hj
      interval_cases j <;> simp [start,sum_range_succ,a]
    ext x
    simp only [block,mem_Ico,eh k (by omega),eh (k+1) (by omega),mem_insert,mem_singleton]
    omega
  obtain ⟨x,hx,sx,ex⟩ := last_change h3 hi hf ∅ (empty_subset _)
  obtain ⟨y,hy,sy,ey⟩ := last_change h3 hi hf (range 6) Subset.rfl
  rw [empty_union] at ex
  have lo : f (range 6) ≠ f ∅ := by
    have h := pattern shape hi hf hx sx
    obtain ⟨h0,h64,h63,_⟩ := word_ends x
    simpa only [h0,h63] using empty_change h (by simpa only [h0,h64] using ex)
  have up : f ∅ = f (range 6) := by
    have h := pattern shape hi hf hy sy
    obtain ⟨h0,_,h63,h127⟩ := word_ends y
    simpa only [h0,h63] using (full_change h (by simpa only [h63,h127] using ey)).1
  exact lo up.symm

end BlockColor.Starter

namespace BlockColor.Starter

open Finset

variable {A : Finset ℤ} {b : Finset ℤ} {B : ↥A → Finset ℤ}

def term (E x : Finset ℤ) : ZMod 2 := if E ⊆ x then 1 else 0

def row (b : Finset ℤ) (B : ↥A → Finset ℤ) (s : Finset ↥A) (E : Finset ℤ) : ZMod 2 :=
  if E ⊆ b ∪ s.biUnion B ∧ ∀ i ∈ s, ¬Disjoint E (B i) then 1 else 0

lemma pivot {E : Finset ℤ} (he : E ⊆ A) (hp : E.Nonempty)
    (h : ∀ x, x.val ∈ B x) (b : Finset ℤ) :
    ∃ s : Finset ↥A, s.Nonempty ∧ s.card = E.card ∧ row b B s E = 1 := by
  let s : Finset ↥A := univ.filter fun i => i.val ∈ E
  have e : s.image Subtype.val = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    intro hx
    exact mem_image.mpr ⟨⟨x,he hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have c : s.card = E.card := (card_image_of_injective s Subtype.val_injective).symm.trans
    (congrArg card e)
  refine ⟨s,card_pos.mp (c.symm ▸ card_pos.mpr hp),c,if_pos ⟨?_,?_⟩⟩
  · intro x hx
    let i : ↥A := ⟨x,he hx⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,h i⟩)
  intro i hi hd
  exact disjoint_left.mp hd (mem_filter.mp hi).2 (h i)

lemma small (pairs : Pairwise (fun i j => Disjoint (B i) (B j)))
    {s : Finset ↥A} {E : Finset ℤ} (hc : E.card < s.card) :
    row b B s E = 0 := by
  apply if_neg
  intro hh
  have exists_hit (i : ↥s) : ∃ x ∈ E, x ∈ B i.val :=
    not_disjoint_iff.mp (hh.2 i i.property)
  choose r hr hb using exists_hit
  have hinj : Function.Injective r := by
    intro i j h
    by_contra ne
    exact disjoint_left.mp (pairs (fun e => ne (Subtype.ext e))) (hb i) (h.symm ▸ hb j)
  have hle : (univ.image r).card ≤ E.card := card_le_card
    (image_subset_iff.mpr fun i _ => hr i)
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe] at hle
  exact hc.not_ge hle

lemma behind {s : Finset ↥A} (hs : s.Nonempty) {E : Finset ℤ}
    (before : ∀ x ∈ E, ∀ y ∈ A, x < y) (h : ∀ i, IsLeast (↑(B i) : Set ℤ) i.val) :
    row b B s E = 0 := by
  apply if_neg
  intro hh
  obtain ⟨i,hi⟩ := hs
  exact hh.2 i hi (disjoint_left.mpr fun x hx hy =>
    (before x hx i.val i.property).not_ge ((h i).2 hy))

lemma single_row (b : Finset ℤ) (B : ↥A → Finset ℤ) (i : ↥A) (x : ℤ) :
    row b B {i} {x} = if x ∈ B i then 1 else 0 := by
  by_cases hx : x ∈ B i <;> simp [row,hx]

lemma detects (p : Finset ℤ → ZMod 2) (b : Finset ℤ) (B : ↥A → Finset ℤ)
    (s : Finset ↥A) (hs : s.Nonempty)
    (h : ∑ t ∈ s.powerset, p (b ∪ t.biUnion B) = 1) :
    ∃ I J : Finset ↥A,
      decide (p (b ∪ I.biUnion B) = 0) ≠ decide (p (b ∪ J.biUnion B) = 0) := by
  have inj : ∀ a d : ZMod 2, decide (a = 0) = decide (d = 0) → a = d := by decide
  by_contra! same
  have he (t : Finset ↥A) : p (b ∪ t.biUnion B) = p (b ∪ (∅ : Finset ↥A).biUnion B) :=
    inj _ _ (same t ∅)
  obtain ⟨i,hi⟩ := hs
  have z := Incidence.sum_off s i hi (fun _ => p (b ∪ (∅ : Finset ↥A).biUnion B)) (fun _ => rfl)
  have e : (∑ t ∈ s.powerset, p (b ∪ t.biUnion B)) = 0 :=
    (sum_congr rfl fun t _ => he t).trans z
  exact one_ne_zero (h.symm.trans e)

/-- A degree-ordered construction, with two independent linear pivots in
the third block and just one in the fourth block. -/
theorem four_yes {a : Fin 4 → ℕ} (h0 : 3 ≤ a 0) (h1 : 2 ≤ a 1)
    (h2 : 2 ≤ a 2) (h3 : 1 ≤ a 3) : hasColoring a := by
  classical
  intro A hc ho
  obtain ⟨E,hE,hEc⟩ := exists_subset_card_eq (show 2 ≤ (A 1).card by rw [hc]; exact h1)
  obtain ⟨g,hg,j,hj,hne⟩ := one_lt_card.mp (show 1 < (A 2).card by rw [hc]; exact h2)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A 3).card by rw [hc]; exact h3)
  let p := fun x => term (A 0) x + term E x + term {g} x + term {j} x + term {z} x
  refine ⟨fun x => decide (p x = 0),?_⟩
  intro k b B _ _ hd pairs heads
  have pivotMem (i) : i.val ∈ B i := (heads i).2.1
  have earlier (l : Fin 4) (hl : l < k) {T : Finset ℤ} (ht : T ⊆ A l)
      {s : Finset ↥(A k)} (hs : s.Nonempty) : row b B s T = 0 :=
    behind hs (fun x hx => ho l k hl x (ht hx)) fun i => (heads i).2
  have useFace (s : Finset ↥(A k)) (hs : s.Nonempty)
      (e : row b B s (A 0) + row b B s E + row b B s {g} +
        row b B s {j} + row b B s {z} = 1) :
      ∃ I J : Finset ↥(A k),
        decide (p (b ∪ I.biUnion B) = 0) ≠ decide (p (b ∪ J.biUnion B) = 0) := by
    apply detects p b B s hs
    have ev (T : Finset ℤ) : ∑ t ∈ s.powerset, term T (b ∪ t.biUnion B) = row b B s T :=
      by
        unfold term row
        rw [Incidence.face_sum _ _ B hd pairs s]
        by_cases h : T ⊆ b ∪ s.biUnion B ∧ ∀ i ∈ s, ¬Disjoint T (B i)
        · rw [if_pos h,if_pos h]
        · rw [if_neg h,if_neg h]
    simpa only [p,sum_add_distrib,ev] using e
  fin_cases k
  · have big : 3 ≤ (A 0).card := by rw [hc]; exact h0
    obtain ⟨s,hs,cs,eq⟩ := pivot (E:=A 0) Subset.rfl (card_pos.mp (by omega)) pivotMem b
    apply useFace s hs
    rw [eq,small pairs (by omega : E.card < s.card),
      small pairs (by rw [card_singleton]; omega : ({g} : Finset ℤ).card < s.card),
      small pairs (by rw [card_singleton]; omega : ({j} : Finset ℤ).card < s.card),
      small pairs (by rw [card_singleton]; omega : ({z} : Finset ℤ).card < s.card)]
    simp
  · obtain ⟨s,hs,cs,eq⟩ := pivot hE (card_pos.mp (by omega)) pivotMem b
    apply useFace s hs
    rw [earlier 0 (by decide) Subset.rfl hs,eq,
      small pairs (by rw [card_singleton]; omega : ({g} : Finset ℤ).card < s.card),
      small pairs (by rw [card_singleton]; omega : ({j} : Finset ℤ).card < s.card),
      small pairs (by rw [card_singleton]; omega : ({z} : Finset ℤ).card < s.card)]
    simp
  · let i : ↥(A 2) := ⟨g,hg⟩
    let l : ↥(A 2) := ⟨j,hj⟩
    have ne : i ≠ l := fun h => hne (congrArg Subtype.val h)
    have sep := disjoint_left.mp (pairs ne)
    have gi : g ∈ B i := pivotMem i
    have jl : j ∈ B l := pivotMem l
    by_cases zi : z ∈ B i
    · have hs := singleton_nonempty l
      apply useFace _ hs
      rw [earlier 0 (by decide) Subset.rfl hs,earlier 1 (by decide) hE hs]
      simp [single_row,jl,show g ∉ B l from sep gi,show z ∉ B l from sep zi]
    · have hs := singleton_nonempty i
      apply useFace _ hs
      rw [earlier 0 (by decide) Subset.rfl hs,earlier 1 (by decide) hE hs]
      simp [single_row,gi,show j ∉ B i from fun h => sep h jl,zi]
  · let i : ↥(A 3) := ⟨z,hz⟩
    have hs := singleton_nonempty i
    apply useFace _ hs
    rw [earlier 0 (by decide) Subset.rfl hs,earlier 1 (by decide) hE hs,
      earlier 2 (by decide) (singleton_subset_iff.mpr hg) hs,
      earlier 2 (by decide) (singleton_subset_iff.mpr hj) hs]
    simp [single_row,show z ∈ B i from pivotMem i]

theorem three_four_times : hasColoring ![3,3,3,3] :=
  four_yes (by decide) (by decide) (by decide) (by decide)

end BlockColor.Starter
