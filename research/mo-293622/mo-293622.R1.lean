import OMAStatements.S_mo_293622

/-!
# A finite incidence criterion for the block coloring question

Credit: @mohui666

For each admissible cube choose a nonempty face through its base point.
The row of that face is indexed by monomials E. It contains E exactly if
E is covered by the face and meets each of its moving directions.
The combinatorial task is to choose the faces with no odd dependency
among their rows. Shapes may vary with the length within coordinatewise
caps. Only the canonical finite set of labelled positions is used.

H2 is the independent linear alternative over the two-element field.
We compute each face sum, construct the Boolean coloring, and pass from
the variable finite shapes to one sequence for arbitrary integer blocks.
-/

namespace OMA.R_mo_293622_R1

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


theorem main : H1 → H2 → type_of% @OMA.S_mo_293622.main := by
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

end OMA.R_mo_293622_R1
