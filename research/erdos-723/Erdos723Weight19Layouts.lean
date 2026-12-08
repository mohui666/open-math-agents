import Mathlib

/-! # Order-ten projective planes and the 66 weight-19 A1 charts

For the upstream catalogue (R1.H2.R2.H4.R1.H2.R2), the public theorems
`OrderTen.reject_triangle_keys` and `OrderTen.reject_pencil_keys` rule out
15 and 2 keys, respectively, taking the full incidence matrix as input.
`OrderTenWitnesses.completions` certifies the 51 explicit internal A2 solutions.
Five charts force a row-code word of weight 16. The exterior matching lemma gives
a necessary test on each three-secant completion.
Indices in comments are one-based positions in the registry; support points and
five-secants use zero-based labels. Reference: Bright et al., arXiv:2012.04715.
-/

open Finset
namespace OrderTen

section TriangleBounds

variable (w : Fin 19 → Nat) (B : Fin 37 → Finset (Fin 19))
variable (size : ∀ b, (B b).card = 3)
variable (cover : ∀ p q, p ≠ q → w p &&& w q = 0 → ∃! b, p ∈ B b ∧ q ∈ B b)
variable (legal : ∀ b p q, p ≠ q → p ∈ B b → q ∈ B b → w p &&& w q = 0)

include size cover

/-- Each of the 37 triples covers at most two edges across any cut. -/
theorem cut_bound (U : Finset (Fin 19)) :
    (((U ×ˢ (univ \ U)).filter fun e => w e.1 &&& w e.2 = 0).card) ≤ 74 := by
  let crosses (b : Fin 37) := (B b ∩ U) ×ˢ (B b \ U)
  have sub : ((U ×ˢ (univ \ U)).filter fun e => w e.1 &&& w e.2 = 0) ⊆ univ.biUnion crosses := by
    intro e he
    obtain ⟨he, hbits⟩ := mem_filter.mp he
    obtain ⟨hp, hq⟩ := mem_product.mp he
    have hout := (mem_sdiff.mp hq).2
    have ne : e.1 ≠ e.2 := fun eq => hout (eq ▸ hp)
    obtain ⟨b, ⟨hb, hc⟩, _⟩ := cover _ _ ne hbits
    exact mem_biUnion.mpr ⟨b, mem_univ _, mem_product.mpr ⟨mem_inter.mpr ⟨hb,hp⟩,
      mem_sdiff.mpr ⟨hc,hout⟩⟩⟩
  have bound (b : Fin 37) : (crosses b).card ≤ 2 := by
    have total := card_sdiff_add_card_inter (B b) U
    rw [size] at total
    change ((B b ∩ U) ×ˢ (B b \ U)).card ≤ 2
    rw [card_product]
    have cases : (B b ∩ U).card = 0 ∨ (B b ∩ U).card = 1 ∨
        (B b ∩ U).card = 2 ∨ (B b ∩ U).card = 3 := by omega
    rcases cases with h | h | h | h <;> rw [h] <;> omega
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 2 (fun b _ => bound b)).trans (by decide))

include legal

/-- In the pencil at p, each neighbor has a unique partner on its triple. -/
theorem partner_bound (p : Fin 19) (X Y : Finset (Fin 19))
    (edges : ∀ x ∈ X, p ≠ x ∧ w p &&& w x = 0)
    (partners : ∀ x ∈ X, ∀ y, y ≠ p → y ≠ x → w p &&& w y = 0 → w x &&& w y = 0 → y ∈ Y) :
    X.card ≤ Y.card := by
  classical
  have select (x : ↥X) : ∃ (b : Fin 37) (y : Fin 19), y ≠ p ∧ y ≠ x.val ∧ y ∈ Y ∧
      B b = {p,x.val,y} := by
    obtain ⟨ne, bits⟩ := edges _ x.property
    obtain ⟨b, ⟨bp,bx⟩, _⟩ := cover _ _ ne bits
    have small : ({p,x.val} : Finset (Fin 19)).card < (B b).card := by simp [ne, size]
    obtain ⟨y, byb, out⟩ := exists_mem_notMem_of_card_lt_card small
    simp only [mem_insert, mem_singleton, not_or] at out
    have good := partners _ x.property y out.1 out.2
      (legal b _ _ (Ne.symm out.1) bp byb) (legal b _ _ (Ne.symm out.2) bx byb)
    refine ⟨b, y, out.1, out.2, good, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · exact insert_subset bp (insert_subset bx (singleton_subset_iff.mpr byb))
    · rw [size, card_insert_of_notMem (by simpa using And.intro ne (Ne.symm out.1)),
        card_insert_of_notMem (by simpa using Ne.symm out.2), card_singleton]
  choose block mate hp hx hy hblock using select
  apply card_le_card_of_injective (f := fun x : ↥X => (⟨mate x, hy x⟩ : ↥Y))
  intro x z same
  have eq : mate x = mate z := congrArg Subtype.val same
  have bx : p ∈ B (block x) ∧ mate x ∈ B (block x) := by simp [hblock]
  have bz : p ∈ B (block z) ∧ mate x ∈ B (block z) := by rw [eq]; simp [hblock]
  have bits := legal _ _ _ (hp x).symm bx.1 bx.2
  have line := (cover _ _ (hp x).symm bits).unique bx bz
  have mem : x.val ∈ B (block z) := line ▸ (by simp [hblock] : x.val ∈ B (block x))
  rw [hblock] at mem
  simp only [mem_insert, mem_singleton] at mem
  exact Subtype.ext ((mem.resolve_left (edges _ x.property).1.symm).resolve_right
    (fun h => hx x (eq.trans h.symm)))

end TriangleBounds
/-- Columns containing at least two heavy lines occur at most once. The
singleton multiplicities then follow from row sums, and the zero multiplicity
from the total of nineteen columns. -/
theorem relabel_columns (A D : Fin 19 → Finset (Fin 6))
    (large : (univ.filter fun j => 2 ≤ (A j).card).image A =
             (univ.filter fun j => 2 ≤ (D j).card).image D)
    (injA : ∀ i j, 2 ≤ (A i).card → A i = A j → i = j)
    (injD : ∀ i j, 2 ≤ (D i).card → D i = D j → i = j)
    (rows : ∀ a, (univ.filter fun j => a ∈ A j).card = (univ.filter fun j => a ∈ D j).card) :
    ∃ e : Equiv.Perm (Fin 19), ∀ j, A (e j) = D j := by
  classical
  let N (C : Fin 19 → Finset (Fin 6)) (v : Finset (Fin 6)) := (univ.filter fun j => C j = v).card
  have largeCount (v : Finset (Fin 6)) (hv : 2 ≤ v.card) : N A v = N D v := by
    have value (C : Fin 19 → Finset (Fin 6))
        (inj : ∀ i j, 2 ≤ (C i).card → C i = C j → i = j) :
        N C v = if v ∈ (univ.filter fun j => 2 ≤ (C j).card).image C then 1 else 0 := by
      have bound : N C v ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        have a := (mem_filter.mp hi).2
        have b := (mem_filter.mp hj).2
        exact inj i j (a.symm ▸ hv) (a.trans b.symm)
      split_ifs with h
      · obtain ⟨i, _, eq⟩ := mem_image.mp h
        have pos : 0 < N C v := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,eq⟩⟩
        omega
      · apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have eq := (mem_filter.mp hi).2
        exact h (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hv⟩,eq⟩)
    rw [value A injA, value D injD, large]
  have nonemptyCount (v : Finset (Fin 6)) (hv : v.Nonempty) : N A v = N D v := by
    by_cases big : 2 ≤ v.card
    · exact largeCount v big
    obtain ⟨a, ha⟩ := hv
    have single : v = {a} := eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx =>
      card_le_one_iff.mp (by omega : v.card ≤ 1) hx ha⟩
    subst v
    let containing := univ.filter fun s : Finset (Fin 6) => a ∈ s
    have inside : {a} ∈ containing := by simp [containing]
    have sumEq : ∑ s ∈ containing, N A s = ∑ s ∈ containing, N D s := by
      simpa [N, containing, sum_card_fiberwise_eq_card_filter] using rows a
    have rest : ∑ s ∈ containing.erase {a}, N A s = ∑ s ∈ containing.erase {a}, N D s := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨ne,mem⟩ := mem_erase.mp hs
      have h := (mem_filter.mp mem).2
      apply largeCount
      by_contra! small
      exact ne (eq_singleton_iff_unique_mem.mpr ⟨h, fun x hx => card_le_one_iff.mp (by omega) hx h⟩)
    have sA := sum_erase_add containing (N A) inside
    have sD := sum_erase_add containing (N D) inside
    omega
  have counts (v : Finset (Fin 6)) : N A v = N D v := by
    rcases v.eq_empty_or_nonempty with rfl | hv
    · have totals (C : Fin 19 → Finset (Fin 6)) : ∑ s, N C s = 19 := by
        simp [N, sum_card_fiberwise_eq_card_filter]
      have rest : ∑ s ∈ univ.erase ∅, N A s = ∑ s ∈ univ.erase ∅, N D s := by
        apply sum_congr rfl
        intro s hs
        exact nonemptyCount s (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
      have sA := sum_erase_add univ (N A) (mem_univ (∅ : Finset (Fin 6)))
      have sD := sum_erase_add univ (N D) (mem_univ (∅ : Finset (Fin 6)))
      have := totals A
      have := totals D
      omega
    · exact nonemptyCount v hv
  let fiber (v : Finset (Fin 6)) : {j // D j = v} ≃ {j // A j = v} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using (counts v).symm)
  let e := (Equiv.sigmaFiberEquiv D).symm.trans
    ((Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaFiberEquiv A))
  exact ⟨e, fun j => (fiber (D j) ⟨j,rfl⟩).property⟩

/-- Match the registry's unlabelled set of shared columns with an explicitly
labelled 19-point chart. Relabeling preserves the graph of uncovered pairs. -/
theorem align_chart (C : Fin 19 → Finset (Fin 6)) (e : Equiv.Perm (Fin 6))
    (k : Nat) (W : List Nat)
    (row5 : ∀ i, (univ.filter fun j => i ∈ C j).card = 5)
    (meet : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1)
    (key : ((univ.filter fun j => 2 ≤ (C j).card).image C) =
      (univ.filter fun m : Fin 64 => k.testBit m.val).image
        (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (cert : let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
      (univ.filter fun j => 2 ≤ (D j).card).image D =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => univ.filter fun i : Fin 6 => m.val.testBit i.val) ∧
      (∀ i, (univ.filter fun j => i ∈ D j).card = 5) ∧
      (∀ i j, 2 ≤ (D i).card → D i = D j → i = j) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔ Disjoint (D p) (D q)) :
    ∃ f : Equiv.Perm (Fin 19), (∀ p i, e i ∈ C (f p) ↔ (W.getD p.val 0).testBit i.val = true) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔
      Disjoint (C (f p)) (C (f q)) := by
  classical
  let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
  let A := fun p : Fin 19 => (C p).image e.symm
  obtain ⟨bigD, rowsD, injD, disjD⟩ := cert
  have sizeA (p : Fin 19) : (A p).card = (C p).card := card_image_of_injective _ e.symm.injective
  have bigA : (univ.filter fun p => 2 ≤ (A p).card).image A =
      ((univ.filter fun p => 2 ≤ (C p).card).image C).image (fun T => T.image e.symm) := by
    simp only [sizeA, image_image, A, Function.comp_def]
  have big : (univ.filter fun j => 2 ≤ (A j).card).image A =
      (univ.filter fun j => 2 ≤ (D j).card).image D := by
    rw [bigA, key, bigD, image_image]
    apply image_congr
    intro m _
    simp [image_image, Function.comp_def]
  have injA (i j : Fin 19) (hi : 2 ≤ (A i).card) (eq : A i = A j) : i = j := by
    by_contra ne
    have ec : C i = C j := image_injective e.symm.injective eq
    have h := meet i j ne
    rw [← ec, inter_self] at h
    rw [sizeA] at hi
    omega
  have memA (a : Fin 6) (p : Fin 19) : a ∈ A p ↔ e a ∈ C p := by
    constructor
    · intro ha
      obtain ⟨z,hz,eq⟩ := mem_image.mp ha
      simpa [← eq] using hz
    · intro ha
      exact mem_image.mpr ⟨e a, ha, e.symm_apply_apply a⟩
  have rows (a : Fin 6) : (univ.filter fun j => a ∈ A j).card = (univ.filter fun j => a ∈ D j).card := by
    rw [rowsD, ← row5 (e a)]
    simp only [memA]
  obtain ⟨f,hf⟩ := relabel_columns A D big injA injD rows
  refine ⟨f, ?_, fun p q => (disjD p q).trans ?_⟩
  · intro p i
    rw [← memA i (f p), hf p]
    simp [D]
  change Disjoint (D p) (D q) ↔ _
  rw [← hf, ← hf]
  exact disjoint_image e.symm.injective

/-- Restrict all lines to the 19 marked points. The pairs missed by the six
five-secants must be covered exactly once by the 37 three-secants. -/
theorem extract_triangles (w : Fin 19 → Nat) (K : Fin 111 → Finset (Fin 19))
    (sizes : ∀ l, (K l).card = 1 ∨ (K l).card = 3 ∨ (K l).card = 5)
    (count : (univ.filter fun l => (K l).card = 3).card = 37)
    (join : ∀ p q : Fin 19, p ≠ q → ∃! l, p ∈ K l ∧ q ∈ K l)
    (gap : ∀ p q, w p &&& w q = 0 ↔ ∀ l, (K l).card = 5 → ¬ (p ∈ K l ∧ q ∈ K l)) :
    ∃ B : Fin 37 → Finset (Fin 19), (∀ b, (B b).card = 3) ∧
      (∀ p q, p ≠ q → w p &&& w q = 0 → ∃! b, p ∈ B b ∧ q ∈ B b) ∧
      ∀ b p q, p ≠ q → p ∈ B b → q ∈ B b → w p &&& w q = 0 := by
  classical
  let T := univ.filter fun l => (K l).card = 3
  let e : Fin 37 ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact count)).symm
  have three (b : Fin 37) : (K (e b).val).card = 3 := (mem_filter.mp (e b).property).2
  refine ⟨fun b => K (e b).val, three, ?_, ?_⟩
  · intro p q ne h
    obtain ⟨l, ⟨hp,hq⟩, only⟩ := join p q ne
    have size : (K l).card = 3 := by
      rcases sizes l with one | yes | five
      · exact (ne (card_le_one.mp one.le p hp q hq)).elim
      · exact yes
      · exact ((gap p q).mp h l five ⟨hp,hq⟩).elim
    let t : ↥T := ⟨l, mem_filter.mpr ⟨mem_univ _, size⟩⟩
    refine ⟨e.symm t, by simpa [t] using And.intro hp hq, ?_⟩
    intro b hb
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (only _ hb)
  · intro b p q ne hp hq
    apply (gap p q).mpr
    intro l hl both
    have same := (join p q ne).unique (show p ∈ K (e b).val ∧ q ∈ K (e b).val from ⟨hp,hq⟩) both
    have := three b
    rw [same, hl] at this
    contradiction

private theorem covers_finset {m n : Nat} (s : Fin m ↪ Fin n) (S : Finset (Fin n))
    (size : S.card = m) (incl : ∀ j, s j ∈ S) : univ.image s = S := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr (fun j _ => incl j)
  · simp [card_image_of_injective _ s.injective, size]

private theorem count_section (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (s : Fin 19 ↪ Fin 111) (size : S.card = 19) (incl : ∀ j, s j ∈ S) (l : Fin 111) :
    (univ.filter fun j => I l (s j) = true).card = (S.filter fun p => I l p = true).card := by
  rw [← covers_finset s S size incl, filter_image, card_image_of_injective _ s.injective]

/-- Convert the registry's incidence profile, including arbitrary labels on rows
and support points, to a triangle decomposition of a fixed labelled graph. -/
theorem triangles_of_profile (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (sizes : ∀ l, let z := (S.filter fun p => I l p = true).card; z = 1 ∨ z = 3 ∨ z = 5)
    (threes : (univ.filter fun l => (S.filter fun p => I l p = true).card = 3).card = 37)
    (fives : (univ.filter fun l => (S.filter fun p => I l p = true).card = 5).card = 6)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (k : Nat) (W : List Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (cert : let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
      (univ.filter fun j => 2 ≤ (D j).card).image D =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => univ.filter fun i : Fin 6 => m.val.testBit i.val) ∧
      (∀ i, (univ.filter fun j => i ∈ D j).card = 5) ∧
      (∀ i j, 2 ≤ (D i).card → D i = D j → i = j) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔ Disjoint (D p) (D q)) :
    let w := fun p : Fin 19 => W.getD p.val 0
    ∃ B : Fin 37 → Finset (Fin 19), (∀ b, (B b).card = 3) ∧
      (∀ p q, p ≠ q → w p &&& w q = 0 → ∃! b, p ∈ B b ∧ q ∈ B b) ∧
      ∀ b p q, p ≠ q → p ∈ B b → q ∈ B b → w p &&& w q = 0 := by
  classical
  let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
  have row5 (i : Fin 6) : (univ.filter fun j => i ∈ C j).card = 5 := by
    simpa [C] using (count_section I S s size incl (a i)).trans (ha i)
  have meet (p q : Fin 19) (ne : p ≠ q) : (C p ∩ C q).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have atBoth (z : Fin 6) (hz : z ∈ C p ∩ C q) : I (a z) (s p) = true ∧ I (a z) (s q) = true := by
      simpa [C] using hz
    exact a.injective ((join _ _ (fun eq => ne (s.injective eq))).unique (atBoth i hi) (atBoth j hj))
  obtain ⟨f, _, gap⟩ := align_chart C e k W row5 meet rep cert
  let u : Fin 19 ↪ Fin 111 := f.toEmbedding.trans s
  let K := fun l : Fin 111 => univ.filter fun p : Fin 19 => I l (u p) = true
  have ks (l : Fin 111) : (K l).card = (S.filter fun p => I l p = true).card :=
    count_section I S u size (fun j => incl (f j)) l
  have heavy := covers_finset a (univ.filter fun l => (S.filter fun p => I l p = true).card = 5)
    fives (fun i => mem_filter.mpr ⟨mem_univ _,ha i⟩)
  apply extract_triangles _ K (fun l => by rw [ks]; exact sizes l) (by simpa only [ks] using threes)
  · intro p q ne
    simpa [K] using join (u p) (u q) (fun eq => ne (u.injective eq))
  · intro p q
    rw [gap, disjoint_left]
    constructor
    · intro nogroup l hl both
      have hm : l ∈ univ.image a := by rw [heavy]; exact mem_filter.mpr ⟨mem_univ _, (ks l) ▸ hl⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      exact nogroup (a := i) (by simpa [K,C,u] using both.1) (by simpa [K,C,u] using both.2)
    · intro nogroup i ip iq
      exact nogroup (a i) ((ks _).trans (ha i)) ⟨by simpa [K,C,u] using ip, by simpa [K,C,u] using iq⟩

/-- Listed in the registry's A1 order. Each row lists the six-bit column
masks of the 19 support points after relabeling. -/
theorem excluded_layouts (W : List Nat) (listed : W ∈ ([
      [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 40, 2, 4, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 48, 4, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 52, 4, 8, 8, 16, 16, 32, 32, 0],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 36, 48, 2, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 52, 2, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 17, 18, 28, 33, 34, 4, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 17, 18, 28, 33, 36, 2, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 17, 18, 33, 36, 56, 2, 4, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 17, 18, 33, 60, 2, 4, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 17, 28, 33, 50, 2, 4, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 20, 24, 36, 40, 49, 1, 2, 2, 4, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 20, 24, 44, 49, 1, 2, 2, 4, 8, 16, 16, 32, 32, 32],
      [3, 5, 9, 14, 18, 20, 24, 34, 49, 1, 2, 4, 4, 8, 8, 16, 32, 32, 32],
      [3, 5, 9, 14, 18, 20, 34, 36, 56, 1, 1, 2, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 9, 14, 18, 20, 34, 40, 49, 1, 2, 4, 4, 8, 8, 16, 16, 32, 32]] : List (List Nat))) :
    let w := fun p : Fin 19 => W.getD p.val 0
    ¬ ∃ B : Fin 37 → Finset (Fin 19), (∀ b, (B b).card = 3) ∧
      (∀ p q, p ≠ q → w p &&& w q = 0 → ∃! b, p ∈ B b ∧ q ∈ B b) ∧
      ∀ b p q, p ≠ q → p ∈ B b → q ∈ B b → w p &&& w q = 0 := by
  dsimp only
  rintro ⟨B, size, cover, legal⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- Registry entry 12, 0x10200161668.
  · exact absurd (cut_bound _ B size cover {0, 1, 2, 6, 7, 8, 11, 12, 14, 15}) (by decide)
  -- Registry entry 17, 0x1000600061668.
  · exact absurd (cut_bound _ B size cover {0, 1, 2, 3, 4, 5, 11, 12, 13, 14}) (by decide)
  -- Registry entry 18, 0x10000600061668.
  · have bound := partner_bound _ B size cover legal 10 {3, 4} {18} (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 19, 0x1001200061668.
  · exact absurd (cut_bound _ B size cover {0, 1, 2, 3, 4, 5, 11, 12, 13, 14}) (by decide)
  -- Registry entry 21, 0x10000200061668.
  · have bound := partner_bound _ B size cover legal 4 {9} ∅ (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 24, 0x610060668.
  · have bound := partner_bound _ B size cover legal 7 {8} ∅ (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 25, 0x1210060668.
  · have bound := partner_bound _ B size cover legal 7 {8, 16, 17} {0, 10} (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 32, 0x100001200060668.
  · have bound := partner_bound _ B size cover legal 2 {9} ∅ (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 33, 0x1000000200060668.
  · have bound := partner_bound _ B size cover legal 0 {8} ∅ (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 46, 0x4000210020668.
  · have bound := partner_bound _ B size cover legal 6 {7, 16, 17} {0, 9} (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 50, 0x2011001100668.
  · have bound := partner_bound _ B size cover legal 9 {2, 4, 11} {13, 14} (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 51, 0x2100001100668.
  · have bound := partner_bound _ B size cover legal 8 {2, 4, 10} {12, 13} (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 60, 0x2000401144228.
  · have bound := partner_bound _ B size cover legal 3 {8} ∅ (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 61, 0x100001400144228.
  · have bound := partner_bound _ B size cover legal 8 {0, 1, 9} {11, 12} (by decide) (by decide)
    exact absurd bound (by decide)
  -- Registry entry 62, 0x2010400144228.
  · have bound := partner_bound _ B size cover legal 3 {8} ∅ (by decide) (by decide)
    exact absurd bound (by decide)

/-- These shared-column keys admit no weight-19 plane incidence profile, for any
choice of the six labels or any embedding of the nineteen support points. -/
theorem reject_triangle_keys
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (sizes : ∀ l, let z := (S.filter fun p => I l p = true).card; z = 1 ∨ z = 3 ∨ z = 5)
    (threes : (univ.filter fun l => (S.filter fun p => I l p = true).card = 3).card = 37)
    (fives : (univ.filter fun l => (S.filter fun p => I l p = true).card = 5).card = 6)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (k : Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (bad : k ∈ ([0x10200161668, 0x1000600061668, 0x10000600061668, 0x1001200061668, 0x10000200061668, 0x610060668, 0x1210060668, 0x100001200060668, 0x1000000200060668, 0x4000210020668, 0x2011001100668, 0x2100001100668, 0x2000401144228, 0x100001400144228, 0x2010400144228] : List Nat)) : False := by
  obtain ⟨W,listed,hcert⟩ : ∃ W ∈ ([
      [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 40, 2, 4, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 48, 4, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 52, 4, 8, 8, 16, 16, 32, 32, 0],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 36, 48, 2, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 12, 17, 18, 33, 52, 2, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 17, 18, 28, 33, 34, 4, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 17, 18, 28, 33, 36, 2, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 17, 18, 33, 36, 56, 2, 4, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 17, 18, 33, 60, 2, 4, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 17, 28, 33, 50, 2, 4, 4, 8, 8, 16, 16, 32, 32, 32],
      [3, 5, 6, 9, 10, 20, 24, 36, 40, 49, 1, 2, 2, 4, 8, 16, 16, 32, 32],
      [3, 5, 6, 9, 10, 20, 24, 44, 49, 1, 2, 2, 4, 8, 16, 16, 32, 32, 32],
      [3, 5, 9, 14, 18, 20, 24, 34, 49, 1, 2, 4, 4, 8, 8, 16, 32, 32, 32],
      [3, 5, 9, 14, 18, 20, 34, 36, 56, 1, 1, 2, 4, 8, 8, 16, 16, 32, 32],
      [3, 5, 9, 14, 18, 20, 34, 40, 49, 1, 2, 4, 4, 8, 8, 16, 16, 32, 32]] : List (List Nat)),
      let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
      (univ.filter fun j => 2 ≤ (D j).card).image D =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => univ.filter fun i : Fin 6 => m.val.testBit i.val) ∧
      (∀ i, (univ.filter fun j => i ∈ D j).card = 5) ∧
      (∀ i j, 2 ≤ (D i).card → D i = D j → i = j) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔ Disjoint (D p) (D q) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 40, 2, 4, 8, 16, 16, 32, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 48, 4, 4, 8, 8, 16, 16, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 52, 4, 8, 8, 16, 16, 32, 32, 0], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 33, 36, 48, 2, 4, 8, 8, 16, 16, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 12, 17, 18, 33, 52, 2, 4, 8, 8, 16, 16, 32, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 17, 18, 28, 33, 34, 4, 4, 8, 8, 16, 16, 32, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 17, 18, 28, 33, 36, 2, 4, 8, 8, 16, 16, 32, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 17, 18, 33, 36, 56, 2, 4, 4, 8, 8, 16, 16, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 17, 18, 33, 60, 2, 4, 4, 8, 8, 16, 16, 32, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 17, 28, 33, 50, 2, 4, 4, 8, 8, 16, 16, 32, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 20, 24, 36, 40, 49, 1, 2, 2, 4, 8, 16, 16, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 6, 9, 10, 20, 24, 44, 49, 1, 2, 2, 4, 8, 16, 16, 32, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 9, 14, 18, 20, 24, 34, 49, 1, 2, 4, 4, 8, 8, 16, 32, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 9, 14, 18, 20, 34, 36, 56, 1, 1, 2, 4, 8, 8, 16, 16, 32, 32], by decide, by decide⟩
    · exact ⟨[3, 5, 9, 14, 18, 20, 34, 40, 49, 1, 2, 4, 4, 8, 8, 16, 16, 32, 32], by decide, by decide⟩
  exact excluded_layouts W listed (triangles_of_profile I S a s size incl join sizes threes fives ha k W e rep hcert)

/-- An interior point off all five-secants lies on only two lines other
than its nine three-secants. Three pairwise intersecting missing pairs of
five-secants would require three such lines through that point. -/
theorem pencil_obstruction (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (p : Fin 111) (hp : p ∈ S)
    (cols : ∀ x, (univ.filter fun l => I l x = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! x, I l x = true ∧ I m x = true)
    (cp : ∀ x y, x ≠ y → ∃! l, I l x = true ∧ I l y = true)
    (ha : ∀ i, (S.filter fun z => I (a i) z = true).card = 5)
    (empty : ∀ l, (S.filter fun z => I l z = true).card = 5 → I l p ≠ true)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4)
    (E : Fin 3 → Finset (Fin 6)) (two : ∀ t, (E t).card = 2) (distinct : Function.Injective E)
    (overlap : ∀ t u, t ≠ u → ∃ i, i ∈ E t ∧ i ∈ E u)
    (missing : ∀ t x, x ∈ S → ¬ ∀ i ∈ E t, I (a i) x = true) : False := by
  classical
  let through (j : Nat) (x : Fin 111) := univ.filter fun l => (S.filter fun z => I l z = true).card = j ∧ I l x = true
  have intersection (t : Fin 3) : ∃ x : Fin 111, x ∉ S ∧ through 5 x = (E t).image a ∧ through 3 x = ∅ := by
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (two t)
    obtain ⟨x, ⟨ix,jx⟩, _⟩ := rp (a i) (a j) (fun h => ne (a.injective h))
    have allOn : ∀ k ∈ E t, I (a k) x = true := by
      intro k hk
      rw [eq, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have out : x ∉ S := fun inside => missing t x inside allOn
    have sub : (E t).image a ⊆ through 5 x := by
      rintro l hl
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
      exact mem_filter.mpr ⟨mem_univ _,ha k,allOn k hk⟩
    have sz : ((E t).image a).card = 2 := (card_image_of_injective _ a.injective).trans (two t)
    have hd : (through 3 x).card + 2*(through 5 x).card = 4 := by simpa [through, out] using degree x
    have bound := card_le_card sub
    exact ⟨x,out,(eq_of_subset_of_card_le sub (by omega)).symm, card_eq_zero.mp (by omega)⟩
  choose q outside heavy noMed using intersection
  have qinj : Function.Injective q := by
    intro t u h
    exact distinct (image_injective a.injective ((heavy t).symm.trans ((congrArg (through 5) h).trans (heavy u))))
  choose c hits using fun t => (cp p (q t) (fun h => outside t (h ▸ hp))).exists
  have heavyHit {t : Fin 3} {i : Fin 6} (hi : i ∈ E t) : I (a i) (q t) = true := by
    have h : a i ∈ through 5 (q t) := by rw [heavy]; exact mem_image_of_mem _ hi
    exact (mem_filter.mp h).2.2
  have cinj : Function.Injective c := by
    intro t u h
    by_contra ne
    obtain ⟨i,it,iu⟩ := overlap t u ne
    have cu : I (c t) (q u) = true := h ▸ (hits u).2
    have same := (cp _ _ (fun eq => ne (qinj eq))).unique
      (show I (c t) (q t) = true ∧ I (c t) (q u) = true from ⟨(hits t).2,cu⟩)
      (show I (a i) (q t) = true ∧ I (a i) (q u) = true from ⟨heavyHit it,heavyHit iu⟩)
    exact empty (a i) (ha i) (same ▸ (hits t).1)
  have none : through 5 p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact empty l (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2
  have nine : (through 3 p).card = 9 := by
    have h : (through 3 p).card + 2*(through 5 p).card = 9 := by simpa [through, hp] using degree p
    simpa [none] using h
  let pencil := univ.filter fun l => I l p = true
  have sub : through 3 p ⊆ pencil := fun l hl => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2.2⟩
  have send : univ.image c ⊆ pencil \ through 3 p := by
    rintro l hl
    obtain ⟨t,_,rfl⟩ := mem_image.mp hl
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hits t).1⟩, ?_⟩
    intro med
    have hm : c t ∈ through 3 (q t) := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp med).2.1, (hits t).2⟩
    rw [noMed] at hm
    exact notMem_empty _ hm
  have small := card_le_card send
  rw [card_image_of_injective _ cinj, card_univ, Fintype.card_fin, card_sdiff_of_subset sub, nine] at small
  have full : pencil.card = 11 := cols p
  omega

/-- Read a missing-pair certificate on a normalized chart in the original incidence matrix. -/
theorem pencil_of_profile
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (cols : ∀ x, (univ.filter fun l => I l x = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! x, I l x = true ∧ I m x = true)
    (fives : (univ.filter fun l => (S.filter fun p => I l p = true).card = 5).card = 6)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4)
    (k : Nat) (W : List Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (cert : let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
      (univ.filter fun j => 2 ≤ (D j).card).image D =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => univ.filter fun i : Fin 6 => m.val.testBit i.val) ∧
      (∀ i, (univ.filter fun j => i ∈ D j).card = 5) ∧
      (∀ i j, 2 ≤ (D i).card → D i = D j → i = j) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔ Disjoint (D p) (D q))
    (E : Fin 3 → Finset (Fin 6)) (two : ∀ t, (E t).card = 2) (distinct : Function.Injective E)
    (overlap : ∀ t u, t ≠ u → ∃ i, i ∈ E t ∧ i ∈ E u)
    (zero : W.getD 18 0 = 0)
    (missing : ∀ t (p : Fin 19), ¬ ∀ i ∈ E t, (W.getD p.val 0).testBit i.val = true) : False := by
  classical
  let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
  have row5 (i : Fin 6) : (univ.filter fun j => i ∈ C j).card = 5 := by
    simpa [C] using (count_section I S s size incl (a i)).trans (ha i)
  have meet (p q : Fin 19) (ne : p ≠ q) : (C p ∩ C q).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have atBoth (z : Fin 6) (hz : z ∈ C p ∩ C q) : I (a z) (s p) = true ∧ I (a z) (s q) = true := by
      simpa [C] using hz
    exact a.injective ((join _ _ (fun eq => ne (s.injective eq))).unique (atBoth i hi) (atBoth j hj))
  obtain ⟨f, labels, _⟩ := align_chart C e k W row5 meet rep cert
  let b : Fin 6 ↪ Fin 111 := e.toEmbedding.trans a
  let u : Fin 19 ↪ Fin 111 := f.toEmbedding.trans s
  have inc (j : Fin 19) (i : Fin 6) : I (b i) (u j) = true ↔ (W.getD j.val 0).testBit i.val = true := by
    simpa [b,u,C] using labels j i
  have hb (i : Fin 6) : (S.filter fun z => I (b i) z = true).card = 5 := ha (e i)
  have allHeavy := covers_finset b (univ.filter fun l => (S.filter fun z => I l z = true).card = 5)
    fives (fun i => mem_filter.mpr ⟨mem_univ _,hb i⟩)
  apply pencil_obstruction I S b (u 18) (incl _) cols rp join hb _ degree E two distinct overlap
  · intro t x hx allOn
    have hu : x ∈ univ.image u := by rw [covers_finset u S size (fun j => incl (f j))]; exact hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact missing t j (fun i hi => (inc j i).mp (allOn i hi))
  · intro l h5 h
    have hl : l ∈ univ.image b := by rw [allHeavy]; exact mem_filter.mpr ⟨mem_univ _,h5⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    have wrong := (inc 18 i).mp h
    change (W.getD 18 0).testBit i.val = true at wrong
    rw [zero] at wrong
    simp at wrong

/-- The star (entry 2) and triangle (entry 7) of missing pairs in the registry order. -/
theorem reject_pencil_keys
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (cols : ∀ x, (univ.filter fun l => I l x = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! x, I l x = true ∧ I m x = true)
    (fives : (univ.filter fun l => (S.filter fun p => I l p = true).card = 5).card = 6)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4)
    (k : Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (bad : k ∈ ([0x601161668, 0x1600161668] : List Nat)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with rfl | rfl
  · apply pencil_of_profile I S a s size incl join cols rp fives ha degree _ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 4, 8, 16, 32, 32, 32, 0] e rep (by decide) ![{2,5}, {3,5}, {4,5}]
    · decide
    · intro t u eq
      fin_cases t <;> fin_cases u <;> first | rfl | exact (absurd eq (by decide))
    · decide
    · decide
    · decide
  · apply pencil_of_profile I S a s size incl join cols rp fives ha degree _ [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 8, 8, 16, 16, 32, 32, 0] e rep (by decide) ![{3,4}, {3,5}, {4,5}]
    · decide
    · intro t u eq
      fin_cases t <;> fin_cases u <;> first | rfl | exact (absurd eq (by decide))
    · decide
    · decide
    · decide

open scoped symmDiff

/-- Four sets with no triple intersections obey a pointwise parity count. -/
theorem support_xor_three {n : Nat} (S A B C : Finset (Fin n))
    (s19 : S.card = 19) (a11 : A.card = 11) (b11 : B.card = 11) (c11 : C.card = 11)
    (sa : (S ∩ A).card = 5) (sb : (S ∩ B).card = 5) (sc : (S ∩ C).card = 5)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (bc : (B ∩ C).card = 1)
    (few : ∀ p : Fin n,
      (p ∈ S → p ∈ A → p ∉ B) ∧ (p ∈ S → p ∈ A → p ∉ C) ∧
      (p ∈ S → p ∈ B → p ∉ C) ∧ (p ∈ A → p ∈ B → p ∉ C)) :
    (A ∆ (B ∆ (C ∆ S))).card = 16 := by
  let v (T : Finset (Fin n)) (p : Fin n) : Nat := if p ∈ T then 1 else 0
  have count (T : Finset (Fin n)) : ∑ p, v T p = T.card := by simp [v]
  have eq (p : Fin n) :
      v (A ∆ (B ∆ (C ∆ S))) p + 2*(v (S ∩ A) p + v (S ∩ B) p + v (S ∩ C) p +
        v (A ∩ B) p + v (A ∩ C) p + v (B ∩ C) p) = v S p + v A p + v B p + v C p := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := few p
    by_cases hs : p ∈ S <;> by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> by_cases hc : p ∈ C <;>
      simp_all [v, Finset.mem_symmDiff]
  have total := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun p _ => eq p)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, count, s19, a11, b11, c11, sa, sb, sc,
    ab, ac, bc] at total
  omega

/-- Three five-secants with their three pairwise intersections outside S give a
weight-16 symmetric difference with S. This implication still applies when the
three rows or the support are relabelled. -/
theorem weight16_of_missing_triangle (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 3 ↪ Fin 111) (size : S.card = 19)
    (rows : ∀ l, (univ.filter fun p => I l p = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (ha : ∀ t, (S.filter fun p => I (a t) p = true).card = 5)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4)
    (missing : ∀ i j, i ≠ j → ∀ p ∈ S, I (a i) p = true → I (a j) p ≠ true) :
    let line := fun t : Fin 3 => univ.filter fun p => I (a t) p = true
    (line 0 ∆ (line 1 ∆ (line 2 ∆ S))).card = 16 := by
  classical
  let line := fun t : Fin 3 => univ.filter fun p => I (a t) p = true
  have hp {t p} : p ∈ line t ↔ I (a t) p = true := by simp [line]
  have row (t) : (line t).card = 11 := rows _
  have sec (t) : (S ∩ line t).card = 5 := by
    have eq : S ∩ line t = S.filter fun p => I (a t) p = true := by ext p; simp [hp]
    exact eq ▸ ha t
  have pair (i j) (ne : i ≠ j) : (line i ∩ line j).card = 1 := by
    obtain ⟨p,on,unique⟩ := rp (a i) (a j) (fun h => ne (a.injective h))
    apply card_eq_one.mpr
    refine ⟨p, ?_⟩
    ext q
    simp only [mem_inter,hp,mem_singleton]
    exact ⟨fun h => unique q h,fun h => h ▸ on⟩
  apply support_xor_three S (line 0) (line 1) (line 2) size (row 0) (row 1) (row 2)
    (sec 0) (sec 1) (sec 2) (pair 0 1 (by decide)) (pair 0 2 (by decide)) (pair 1 2 (by decide))
  intro p
  simp only [hp]
  refine ⟨fun hs => missing 0 1 (by decide) p hs,fun hs => missing 0 2 (by decide) p hs,
    fun hs => missing 1 2 (by decide) p hs, ?_⟩
  intro h₀ h₁ h₂
  have out : p ∉ S := fun hs => missing 0 1 (by decide) p hs h₀ h₁
  let heavy := univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l p = true
  have sub : univ.image a ⊆ heavy := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    apply mem_filter.mpr
    refine ⟨mem_univ _,ha i,?_⟩
    fin_cases i <;> assumption
  have lower := card_le_card sub
  rw [card_image_of_injective _ a.injective, card_univ, Fintype.card_fin] at lower
  have upper := degree p
  rw [if_neg out] at upper
  dsimp [heavy] at lower
  omega

/-- The binary row code consists of symmetric differences of lists of rows.
Prepending three rows implements addition of their binary incidence vectors. -/
theorem row_code_contains_weight16 {n : Nat} (row : Fin n → Finset (Fin n)) (S : Finset (Fin n))
    (support : ∃ L : List (Fin n), L.foldr (fun i T => row i ∆ T) ∅ = S)
    (a b c : Fin n) (weight : (row a ∆ (row b ∆ (row c ∆ S))).card = 16) :
    ∃ L : List (Fin n), (L.foldr (fun i T => row i ∆ T) ∅).card = 16 := by
  obtain ⟨L,rfl⟩ := support
  exact ⟨a :: b :: c :: L,weight⟩

/-- Lift three missing heavy-row pairs from a labelled certificate to the full plane. -/
theorem weight16_of_chart
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (rows : ∀ l, (univ.filter fun p => I l p = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4)
    (k : Nat) (W : List Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (cert : let D := fun p : Fin 19 => univ.filter fun i : Fin 6 => (W.getD p.val 0).testBit i.val
      (univ.filter fun j => 2 ≤ (D j).card).image D =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => univ.filter fun i : Fin 6 => m.val.testBit i.val) ∧
      (∀ i, (univ.filter fun j => i ∈ D j).card = 5) ∧
      (∀ i j, 2 ≤ (D i).card → D i = D j → i = j) ∧
      ∀ p q, W.getD p.val 0 &&& W.getD q.val 0 = 0 ↔ Disjoint (D p) (D q))
    (E : Fin 3 ↪ Fin 6)
    (bits : ∀ i j, i ≠ j → ∀ p : Fin 19,
      (W.getD p.val 0).testBit (E i).val = true → (W.getD p.val 0).testBit (E j).val ≠ true) :
    let line := fun l : Fin 111 => univ.filter fun p => I l p = true
    ∃ i j l : Fin 111, (line i ∆ (line j ∆ (line l ∆ S))).card = 16 := by
  classical
  let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
  have row5 (i : Fin 6) : (univ.filter fun j => i ∈ C j).card = 5 := by
    simpa [C] using (count_section I S s size incl (a i)).trans (ha i)
  have meet (p q : Fin 19) (ne : p ≠ q) : (C p ∩ C q).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have atBoth (z : Fin 6) (hz : z ∈ C p ∩ C q) : I (a z) (s p) = true ∧ I (a z) (s q) = true := by
      simpa [C] using hz
    exact a.injective ((join _ _ (fun eq => ne (s.injective eq))).unique (atBoth i hi) (atBoth j hj))
  obtain ⟨f,labels,_⟩ := align_chart C e k W row5 meet rep cert
  let b : Fin 3 ↪ Fin 111 := E.trans (e.toEmbedding.trans a)
  let u : Fin 19 ↪ Fin 111 := f.toEmbedding.trans s
  have inc (p : Fin 19) (i : Fin 3) : I (b i) (u p) = true ↔ (W.getD p.val 0).testBit (E i).val = true := by
    simpa [C,b,u] using labels p (E i)
  refine ⟨b 0,b 1,b 2,weight16_of_missing_triangle I S b size rows rp (fun i => ha _) degree ?_⟩
  intro i j ne x hx ix jx
  have hx' : x ∈ univ.image u := by rw [covers_finset u S size (fun z => incl (f z))]; exact hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx'
  exact bits i j ne p ((inc p i).mp ix) ((inc p j).mp jx)

/-- Registry entries 6, 7, 31, 34 and 57 force a support of weight 16
obtained by adding three five-secants to S in the binary row code. -/
theorem weight16_keys
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111)
    (size : S.card = 19) (incl : ∀ j, s j ∈ S)
    (join : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true)
    (rows : ∀ l, (univ.filter fun p => I l p = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (ha : ∀ i, (S.filter fun p => I (a i) p = true).card = 5)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4)
    (k : Nat) (e : Equiv.Perm (Fin 6))
    (rep : let C := fun j : Fin 19 => univ.filter fun i => I (a i) (s j) = true
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        (univ.filter fun m : Fin 64 => k.testBit m.val).image
          (fun m => (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e))
    (listed : k ∈ ([0x600161668, 0x1600161668, 0x1011200060668, 0x100201120668, 0x11401144228] : List Nat)) :
    let line := fun l : Fin 111 => univ.filter fun p => I l p = true
    ∃ i j l : Fin 111, (line i ∆ (line j ∆ (line l ∆ S))).card = 16 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · let v : Fin 3 → Fin 6 := ![3, 4, 5]
    let E : Fin 3 ↪ Fin 6 := ⟨v, by
      intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd eq (by decide)⟩
    exact weight16_of_chart I S a s size incl join rows rp ha degree _ [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 4, 8, 8, 16, 16, 32, 32, 32] e rep (by decide) E (by decide)
  · let v : Fin 3 → Fin 6 := ![3, 4, 5]
    let E : Fin 3 ↪ Fin 6 := ⟨v, by
      intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd eq (by decide)⟩
    exact weight16_of_chart I S a s size incl join rows rp ha degree _ [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 8, 8, 16, 16, 32, 32, 0] e rep (by decide) E (by decide)
  · let v : Fin 3 → Fin 6 := ![2, 3, 4]
    let E : Fin 3 ↪ Fin 6 := ⟨v, by
      intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd eq (by decide)⟩
    exact weight16_of_chart I S a s size incl join rows rp ha degree _ [3, 5, 6, 9, 10, 17, 18, 33, 36, 40, 48, 2, 4, 4, 8, 8, 16, 16, 32] e rep (by decide) E (by decide)
  · let v : Fin 3 → Fin 6 := ![1, 4, 5]
    let E : Fin 3 ↪ Fin 6 := ⟨v, by
      intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd eq (by decide)⟩
    exact weight16_of_chart I S a s size incl join rows rp ha degree _ [3, 5, 6, 9, 10, 17, 20, 24, 33, 44, 2, 2, 4, 8, 16, 16, 32, 32, 32] e rep (by decide) E (by decide)
  · let v : Fin 3 → Fin 6 := ![0, 4, 5]
    let E : Fin 3 ↪ Fin 6 := ⟨v, by
      intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd eq (by decide)⟩
    exact weight16_of_chart I S a s size incl join rows rp ha degree _ [3, 5, 9, 14, 18, 20, 24, 34, 36, 40, 1, 1, 2, 4, 8, 16, 16, 32, 32] e rep (by decide) E (by decide)

/-- At an exterior point on a five-secant and a three-secant, the profile
forces exactly one five-secant and two three-secants. Pairing the latter at
their intersection with the fixed five-secant gives a fixed-point-free involution
of the three-secants that miss it inside the support. -/
theorem exterior_matching (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (h : Fin 111)
    (rp : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (heavy : (S.filter fun z => I h z = true).card = 5)
    (degree : ∀ x,
      (univ.filter fun l => (S.filter fun z => I l z = true).card = 3 ∧ I l x = true).card +
      2*(univ.filter fun l => (S.filter fun z => I l z = true).card = 5 ∧ I l x = true).card =
        if x ∈ S then 9 else 4) :
    let T := fun l : Fin 111 => S.filter fun z => I l z = true
    let J := {l : Fin 111 // (T l).card = 3 ∧ Disjoint (T l) (T h)}
    ∃ f : J → J, (∀ t, f (f t) = t) ∧ (∀ t, f t ≠ t) ∧
      ∀ t, Disjoint (T t.val) (T (f t).val) := by
  classical
  let T := fun l : Fin 111 => S.filter fun z => I l z = true
  let J := {l : Fin 111 // (T l).card = 3 ∧ Disjoint (T l) (T h)}
  let R := fun t u : J => t ≠ u ∧ ∃ x, x ∉ S ∧ I h x = true ∧ I t.val x = true ∧ I u.val x = true
  have heavy' : (T h).card = 5 := heavy
  have different (t : J) : h ≠ t.val := by
    intro eq
    have sz := t.property.1
    rw [← eq] at sz
    omega
  have separate {l m x : Fin 111} (ne : l ≠ m) (outside : x ∉ S) (lx : I l x = true) (mx : I m x = true) :
      Disjoint (T l) (T m) := by
    apply disjoint_left.mpr
    intro p ip jp
    have eq := (rp l m ne).unique (show I l p = true ∧ I m p = true from ⟨(mem_filter.mp ip).2,(mem_filter.mp jp).2⟩) ⟨lx,mx⟩
    exact outside (eq ▸ (mem_filter.mp ip).1)
  have paired (t : J) : ∃! u : J, R t u := by
    obtain ⟨x,⟨hx,tx⟩,_⟩ := rp h t.val (different t)
    have outside : x ∉ S := fun hs => disjoint_left.mp t.property.2 (mem_filter.mpr ⟨hs,tx⟩) (mem_filter.mpr ⟨hs,hx⟩)
    let M := univ.filter fun m => (T m).card = 3 ∧ I m x = true
    let H := univ.filter fun m => (T m).card = 5 ∧ I m x = true
    have hH : h ∈ H := mem_filter.mpr ⟨mem_univ _,heavy',hx⟩
    have tM : t.val ∈ M := mem_filter.mpr ⟨mem_univ _,t.property.1,tx⟩
    have bound : M.card + 2 * H.card = 4 := by simpa [M,H,T,outside] using degree x
    have mp := card_pos.mpr ⟨_,tM⟩
    have hp := card_pos.mpr ⟨_,hH⟩
    have one : (M.erase t.val).card = 1 := by rw [card_erase_of_mem tM]; omega
    obtain ⟨v,ev⟩ := card_eq_one.mp one
    have ve : v ∈ M.erase t.val := ev ▸ mem_singleton_self v
    have vt := (mem_erase.mp ve).1
    obtain ⟨v3,vx⟩ := (mem_filter.mp (mem_erase.mp ve).2).2
    have vh : v ≠ h := by intro eq; rw [eq] at v3; omega
    let u : J := ⟨v,v3,separate vh outside vx hx⟩
    refine ⟨u, ⟨fun eq => vt (congrArg Subtype.val eq).symm, x, outside, hx, tx, vx⟩, ?_⟩
    intro b hb
    obtain ⟨ne,y,_,hy,ty,by'⟩ := hb
    have eq := (rp h t.val (different t)).unique (show I h y = true ∧ I t.val y = true from ⟨hy,ty⟩) ⟨hx,tx⟩
    have bm : b.val ∈ M.erase t.val := mem_erase.mpr
      ⟨fun z => ne (Subtype.ext z.symm), mem_filter.mpr ⟨mem_univ _,b.property.1, eq ▸ by'⟩⟩
    apply Subtype.ext
    exact mem_singleton.mp (ev ▸ bm)
  choose f hf using fun t => (paired t).exists
  refine ⟨f, ?_, fun t => (hf t).1.symm, ?_⟩
  · intro t
    obtain ⟨ne,x,out,hx,tx,fx⟩ := hf t
    exact (paired (f t)).unique (hf (f t)) ⟨ne.symm,x,out,hx,fx,tx⟩
  · intro t
    obtain ⟨ne,x,out,_,tx,fx⟩ := hf t
    exact separate (fun eq => ne (Subtype.ext eq)) out tx fx

/-- Converting a toggled incidence support back to the binary row sum used by the upstream
weight-16 statement. Each toggle adds one coefficient modulo two. -/
theorem binary_weight16_of_support {n : Nat} (I : Fin n → Fin n → Bool) (S : Finset (Fin n))
    (a : Fin n → ZMod 2)
    (support : S = univ.filter fun p => (∑ l, a l * (if I l p = true then 1 else 0)) ≠ 0)
    (i j k : Fin n)
    (weight : let line := fun l => univ.filter fun p => I l p = true
      (line i ∆ (line j ∆ (line k ∆ S))).card = 16) :
    ∃ b : Fin n → ZMod 2, hammingNorm (fun p => ∑ l, b l * (if I l p = true then 1 else 0)) = 16 := by
  let entry (l p : Fin n) : ZMod 2 := if I l p = true then 1 else 0
  let val (b : Fin n → ZMod 2) (p : Fin n) := ∑ l, b l * entry l p
  let supp (b : Fin n → ZMod 2) := univ.filter fun p => val b p ≠ 0
  let line (l : Fin n) := univ.filter fun p => I l p = true
  let toggle (b : Fin n → ZMod 2) (r : Fin n) := fun l => b l + (if r = l then 1 else 0)
  have toggle_val (b : Fin n → ZMod 2) (r p : Fin n) :
      val (toggle b r) p = val b p + entry r p := by
    simp [val, toggle, add_mul, Finset.sum_add_distrib, ite_mul]
  have toggle_supp (b : Fin n → ZMod 2) (r : Fin n) : supp (toggle b r) = line r ∆ supp b := by
    ext p
    simp only [supp, line, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_symmDiff, toggle_val]
    generalize val b p = x
    have two : (1 : ZMod 2) + 1 = 0 := rfl
    have splitx : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases splitx with hx | hx <;> cases h : I r p <;> simp [entry, h, hx, two]
  refine ⟨toggle (toggle (toggle a k) j) i, ?_⟩
  change (supp (toggle (toggle (toggle a k) j) i)).card = 16
  change S = supp a at support
  rw [toggle_supp, toggle_supp, toggle_supp, ← support]
  exact weight

end OrderTen

/-! Positive A2 witnesses for the 51 surviving A1 representatives in the
order used by the Left to Solve reduction. A packed row is 361*p + 19*q + r
with 0 ≤ p < q < r < 19. The equality of sorted edge lists checks coverage,
multiplicity and disjointness simultaneously. -/
namespace OrderTenWitnesses

def columnMasks (key : Nat) : List Nat :=
  let shared := (List.range 64).filter fun m => key.testBit m
  shared ++ (List.range 6).flatMap fun i =>
    List.replicate (5 - shared.countP (fun m => m.testBit i)) (2^i)

def uncovered (key : Nat) : List Nat :=
  let w := columnMasks key
  (List.range 19).flatMap fun p =>
    ((List.range 19).filter fun q => p < q && (w.getD p 0 &&& w.getD q 0 == 0)).map fun q => 19*p+q

private def insertEdge (e : Nat) : List Nat → List Nat
  | [] => [e]
  | x :: xs => if e ≤ x then e :: x :: xs else x :: insertEdge e xs

def isCompletion (key : Nat) (rows : List Nat) : Bool :=
  let points := rows.map fun n => (n/361, n/19%19, n%19)
  rows.length == 37 && (points.all fun (p,q,r) => p < q && q < r && r < 19) &&
    ((points.flatMap fun (p,q,r) => [19*p+q, 19*p+r, 19*q+r]).foldr insertEdge [] == uncovered key)

private def group1 : List (Nat × List Nat) :=
  [(0x201161668, [112, 167, 189, 241, 282, 455, 511, 548, 584, 623, 797, 851, 910, 926, 985, 1231, 1251, 1309, 1325, 1574, 1606, 1687, 1727, 1937, 1954, 2006, 2086, 2388, 2411, 2730, 2773, 3115, 3152, 3451, 3473, 4215, 4977]),
   (0x601161668, [111, 169, 186, 246, 261, 452, 510, 549, 584, 626, 796, 854, 909, 925, 1003, 1234, 1246, 1326, 1365, 1575, 1606, 1686, 1766, 1934, 1955, 2009, 2032, 2388, 2410, 2729, 2789, 3151, 3191, 3457, 3470, 4596, 5395]),
   (0x1601161668, [109, 170, 187, 241, 302, 453, 511, 547, 584, 626, 797, 852, 903, 986, 1003, 1231, 1251, 1309, 1325, 1570, 1611, 1652, 1727, 1930, 1948, 2108, 2126, 2428, 2507, 2773, 2790, 3095, 3110, 3476, 3494, 3871, 5376]),
   (0x11601161668, [112, 168, 183, 265, 281, 455, 509, 543, 622, 682, 793, 849, 908, 928, 1063, 1234, 1246, 1327, 1385, 1575, 1606, 1686, 1745, 1934, 1948, 2032, 2087, 2391, 2412, 2772, 2790, 3152, 3191, 3456, 3571, 3894, 4254]),
   (0x1011601161668, [109, 165, 186, 246, 321, 455, 507, 543, 644, 662, 793, 851, 911, 929, 985, 1233, 1250, 1310, 1327, 1570, 1613, 1649, 1726, 1935, 1948, 2029, 2146, 2392, 2431, 2770, 2849, 3096, 3113, 3455, 3494, 4995, 5357]),
   (0x600161668, [112, 168, 227, 243, 261, 455, 506, 564, 643, 663, 796, 849, 908, 966, 1006, 1234, 1245, 1306, 1384, 1574, 1605, 1668, 1727, 1937, 1954, 1990, 2010, 2367, 2411, 2711, 2753, 3134, 3152, 3470, 3852, 4234, 4996])]

private theorem group1_ok : group1.all (fun z => isCompletion z.1 z.2) = true := by
  decide +kernel

private def group2 : List (Nat × List Nat) :=
  [(0x1600161668, [111, 170, 224, 242, 264, 452, 511, 565, 605, 626, 794, 852, 911, 967, 983, 1232, 1252, 1291, 1306, 1575, 1612, 1629, 1671, 1937, 1947, 2010, 2088, 2369, 2387, 2749, 2773, 3072, 3090, 3492, 4994, 5376, 5756]),
   (0x100001600161668, [109, 165, 226, 246, 301, 453, 509, 565, 606, 626, 794, 854, 906, 966, 1005, 1233, 1253, 1289, 1306, 1575, 1611, 1629, 1671, 1934, 1954, 1993, 2013, 2369, 2391, 2716, 2749, 3075, 3095, 4975, 4995, 5357, 6117]),
   (0x10600161668, [113, 163, 244, 261, 302, 453, 511, 566, 584, 626, 793, 852, 911, 946, 986, 1234, 1252, 1285, 1384, 1570, 1605, 1727, 1747, 1936, 1954, 1991, 2009, 2369, 2393, 2711, 2748, 3096, 3151, 3491, 4594, 4673, 5376]),
   (0x1010600161668, [113, 169, 224, 242, 263, 454, 505, 566, 607, 643, 791, 854, 907, 948, 1023, 1229, 1251, 1291, 1385, 1574, 1605, 1685, 1747, 1929, 1954, 1991, 2050, 2388, 2449, 2715, 2811, 3092, 3115, 3514, 3874, 4974, 6117]),
   (0x100000600161668, [109, 167, 221, 265, 321, 452, 507, 565, 587, 683, 796, 852, 906, 949, 1003, 1231, 1251, 1285, 1367, 1576, 1605, 1688, 1727, 1934, 1954, 1993, 2013, 2373, 2407, 2716, 2772, 3091, 3229, 3491, 4635, 4975, 4995]),
   (0x1010200161668, [113, 169, 205, 223, 263, 454, 510, 563, 588, 642, 790, 846, 911, 1005, 1023, 1233, 1247, 1345, 1405, 1576, 1612, 1630, 1666, 1935, 1947, 2026, 2107, 2411, 2427, 2730, 2811, 3073, 3096, 3490, 4614, 4635, 5034])]

private theorem group2_ok : group2.all (fun z => isCompletion z.1 z.2) = true := by
  decide +kernel

private def group3 : List (Nat × List Nat) :=
  [(0x100000200161668, [113, 167, 202, 264, 282, 451, 511, 562, 623, 683, 796, 851, 907, 930, 985, 1231, 1253, 1306, 1327, 1574, 1613, 1633, 1687, 1936, 1954, 1987, 2086, 2388, 2412, 2710, 2792, 3072, 3113, 4216, 4274, 4593, 5395]),
   (0x1010000161668, [113, 169, 186, 204, 263, 455, 503, 563, 644, 662, 789, 854, 904, 1004, 1024, 1232, 1253, 1328, 1345, 1575, 1612, 1647, 1668, 1935, 1955, 2006, 2048, 2350, 2408, 2754, 2788, 3071, 3111, 4215, 4235, 4597, 5357]),
   (0x100000000161668, [113, 167, 183, 263, 283, 453, 512, 543, 625, 642, 797, 853, 903, 984, 1004, 1231, 1251, 1309, 1325, 1576, 1613, 1648, 1687, 1934, 1954, 2012, 2028, 2391, 2407, 2730, 2772, 3096, 3110, 3834, 3854, 4217, 4977]),
   (0x100001200061668, [112, 186, 202, 263, 284, 452, 511, 562, 622, 683, 796, 852, 888, 930, 984, 1234, 1268, 1308, 1326, 1575, 1608, 1633, 1726, 1937, 1946, 2028, 2106, 2348, 2407, 2711, 2771, 3112, 3153, 4217, 4235, 4615, 5756]),
   (0x1011000061668, [105, 167, 187, 264, 284, 447, 512, 544, 642, 682, 789, 845, 949, 1004, 1024, 1224, 1328, 1346, 1386, 1575, 1612, 1668, 1709, 1937, 1955, 2030, 2048, 2332, 2407, 2709, 2788, 3109, 3511, 3832, 3852, 4254, 4654]),
   (0x100001000061668, [112, 167, 183, 263, 284, 454, 512, 543, 622, 662, 797, 849, 903, 1004, 1024, 1224, 1308, 1326, 1366, 1574, 1610, 1649, 1690, 1937, 1954, 2009, 2029, 2329, 2411, 2734, 2768, 3091, 3837, 3854, 4213, 4235, 4996])]

private theorem group3_ok : group3.all (fun z => isCompletion z.1 z.2) = true := by
  decide +kernel

private def group4 : List (Nat × List Nat) :=
  [(0x11210060668, [150, 185, 205, 244, 265, 452, 492, 565, 588, 624, 797, 827, 887, 1005, 1023, 1213, 1269, 1309, 1325, 1555, 1610, 1633, 1689, 1987, 2051, 2069, 2330, 2350, 2374, 2697, 2752, 3112, 3831, 4232, 4594, 5376, 5756]),
   (0x1011210060668, [150, 185, 208, 222, 301, 453, 493, 566, 582, 644, 797, 833, 889, 929, 945, 1206, 1309, 1326, 1346, 1556, 1609, 1630, 1671, 1994, 2007, 2066, 2335, 2369, 2448, 2697, 2771, 3130, 3494, 4597, 4995, 5357, 6117]),
   (0x11010060668, [151, 167, 183, 263, 283, 453, 493, 547, 587, 622, 796, 826, 925, 1006, 1023, 1213, 1249, 1307, 1329, 1547, 1652, 1686, 1746, 2032, 2049, 2069, 2331, 2347, 2411, 2734, 2752, 3089, 3472, 3853, 3892, 4212, 4996]),
   (0x1011010060668, [149, 167, 189, 204, 264, 447, 484, 606, 642, 683, 795, 835, 908, 923, 1005, 1214, 1247, 1291, 1345, 1556, 1607, 1709, 1745, 1971, 1988, 2068, 2336, 2391, 2427, 2753, 2773, 3471, 3851, 4214, 4255, 4614, 5756]),
   (0x1000000600060668, [189, 204, 224, 244, 264, 454, 491, 528, 603, 626, 795, 830, 873, 965, 1005, 1215, 1249, 1288, 1309, 1557, 1592, 1650, 1667, 1969, 2012, 2030, 2309, 2388, 2411, 2748, 2788, 3091, 3115, 3856, 4994, 5376, 5756]),
   (0x1011200060668, [167, 188, 204, 246, 263, 455, 484, 562, 644, 662, 796, 835, 869, 909, 927, 1205, 1286, 1310, 1327, 1552, 1593, 1613, 1646, 1971, 1988, 2029, 2311, 2427, 2469, 2753, 2789, 3113, 3471, 4213, 4634, 5034, 5376])]

private theorem group4_ok : group4.all (fun z => isCompletion z.1 z.2) = true := by
  decide +kernel

private def group5 : List (Nat × List Nat) :=
  [(0x100201120668, [127, 150, 185, 246, 301, 453, 512, 565, 583, 663, 796, 830, 871, 889, 1006, 1213, 1288, 1310, 1325, 1557, 1575, 1610, 1687, 1986, 2031, 2049, 2329, 2374, 2689, 2748, 3129, 3473, 3855, 3873, 4253, 4976, 4996]),
   (0x4100201120668, [127, 148, 189, 245, 282, 452, 512, 564, 586, 644, 793, 832, 871, 891, 987, 1213, 1290, 1310, 1326, 1557, 1575, 1610, 1688, 1993, 2026, 2068, 2336, 2390, 2691, 2753, 3110, 3472, 3856, 4593, 4995, 5357, 6117]),
   (0x11401120668, [124, 150, 187, 261, 303, 455, 502, 567, 603, 663, 797, 827, 866, 1003, 1043, 1209, 1251, 1269, 1347, 1548, 1575, 1669, 1706, 1970, 2051, 2088, 2332, 2393, 2710, 2792, 3112, 3472, 3832, 3853, 4216, 4595, 5376]),
   (0x1011401120668, [131, 142, 204, 227, 301, 448, 511, 528, 567, 626, 795, 827, 873, 946, 967, 1205, 1272, 1305, 1366, 1556, 1576, 1627, 1726, 1975, 1991, 2066, 2369, 2409, 2693, 2768, 3132, 3512, 3856, 4213, 4995, 5357, 6117]),
   (0x100401120668, [131, 149, 186, 241, 284, 451, 511, 528, 588, 624, 793, 833, 873, 925, 1024, 1205, 1309, 1329, 1384, 1557, 1574, 1651, 1687, 1970, 1987, 2050, 2374, 2388, 2689, 2748, 3130, 3453, 3834, 3854, 4253, 4976, 4996]),
   (0x1100401120668, [128, 149, 186, 203, 341, 452, 511, 527, 569, 605, 795, 834, 866, 926, 1025, 1205, 1285, 1348, 1385, 1555, 1576, 1645, 1708, 1975, 1988, 2066, 2391, 2411, 2692, 2773, 3112, 3476, 4212, 4254, 4613, 4994, 5376])]

private theorem group5_ok : group5.all (fun z => isCompletion z.1 z.2) = true := by
  decide +kernel

private def group6 : List (Nat × List Nat) :=
  [(0x4100001120668, [132, 150, 166, 244, 262, 455, 510, 545, 587, 642, 797, 834, 870, 928, 983, 1214, 1266, 1307, 1365, 1554, 1574, 1648, 1689, 1975, 2030, 2046, 2371, 2388, 2729, 2754, 3089, 3457, 3874, 4213, 4635, 5015, 5395]),
   (0x4010200120668, [122, 226, 241, 282, 303, 453, 523, 546, 626, 663, 796, 835, 869, 889, 985, 1207, 1266, 1307, 1405, 1556, 1565, 1671, 1687, 1969, 2008, 2028, 2430, 2450, 2728, 2771, 2789, 3113, 3471, 3856, 3891, 3931, 4615]),
   (0x4100200120668, [126, 167, 225, 261, 341, 454, 544, 564, 645, 662, 794, 829, 873, 985, 1005, 1214, 1265, 1291, 1365, 1555, 1576, 1592, 1667, 1975, 2012, 2027, 2312, 2372, 2728, 2769, 3092, 3514, 3853, 4216, 4274, 4654, 4995]),
   (0x100001400120668, [131, 168, 183, 265, 281, 455, 508, 543, 623, 682, 796, 831, 903, 985, 1025, 1215, 1232, 1246, 1326, 1556, 1568, 1611, 1688, 1950, 1970, 2032, 2312, 2389, 2732, 3092, 3835, 3856, 3874, 4212, 4273, 4615, 5376]),
   (0x1100400120668, [132, 167, 185, 245, 263, 446, 507, 586, 644, 664, 797, 831, 903, 984, 1043, 1214, 1232, 1265, 1326, 1557, 1568, 1688, 1746, 1950, 1968, 2069, 2313, 2388, 2732, 3094, 3490, 3836, 3852, 3875, 4217, 4252, 5376]),
   (0x4100000120668, [126, 147, 227, 263, 302, 454, 526, 569, 603, 662, 794, 834, 906, 968, 1004, 1214, 1246, 1289, 1367, 1557, 1574, 1629, 1668, 1948, 2027, 2049, 2355, 2369, 2713, 3071, 3456, 3474, 3833, 3853, 4216, 4976, 4996])]

private theorem group6_ok : group6.all (fun z => isCompletion z.1 z.2) = true := by
  decide +kernel

private def group7 : List (Nat × List Nat) :=
  [(0x1011010020668, [132, 149, 165, 185, 302, 454, 529, 544, 585, 645, 797, 834, 889, 903, 1004, 1228, 1265, 1345, 1404, 1546, 1628, 1650, 1747, 1969, 2032, 2066, 2368, 2392, 2732, 2750, 3089, 3875, 3893, 4234, 4596, 4613, 4654]),
   (0x4011010020668, [131, 148, 166, 246, 263, 451, 531, 545, 587, 662, 794, 825, 929, 987, 1004, 1230, 1272, 1308, 1328, 1556, 1595, 1649, 1688, 1949, 2046, 2127, 2372, 2393, 2730, 3089, 3131, 3451, 3894, 4213, 4233, 4976, 5756]),
   (0x4001010020668, [131, 146, 224, 244, 284, 453, 526, 565, 607, 663, 797, 834, 908, 964, 985, 1230, 1246, 1290, 1384, 1557, 1592, 1632, 1667, 1950, 2008, 2030, 2355, 2372, 2708, 3071, 3471, 3531, 3837, 3853, 4216, 4976, 4996]),
   (0x10040201020268, [113, 166, 224, 245, 263, 466, 509, 546, 626, 682, 795, 812, 834, 849, 1025, 1244, 1290, 1310, 1326, 1588, 1632, 1652, 1685, 1931, 1987, 2353, 2371, 2389, 2771, 3091, 3495, 3511, 3835, 3852, 4235, 5356, 5376]),
   (0x10010404020268, [145, 166, 225, 264, 303, 474, 490, 510, 564, 644, 797, 815, 864, 985, 1003, 1209, 1245, 1307, 1404, 1571, 1588, 1652, 1686, 1987, 2050, 2353, 2389, 2732, 3072, 3453, 3495, 3551, 3836, 3854, 4236, 4594, 5376]),
   (0x2041001040268, [107, 129, 223, 265, 321, 455, 466, 509, 624, 644, 794, 835, 888, 909, 986, 1170, 1213, 1290, 1329, 1572, 1628, 1689, 1928, 2031, 2369, 2710, 2752, 3089, 3129, 3453, 3476, 3551, 3854, 3913, 4233, 4613, 5376])]

private theorem group7_ok : group7.all (fun z => isCompletion z.1 z.2) = true := by
  decide +kernel

private def group8 : List (Nat × List Nat) :=
  [(0x2041010040268, [113, 128, 225, 243, 264, 453, 509, 569, 606, 622, 795, 886, 908, 987, 1005, 1177, 1212, 1287, 1309, 1571, 1632, 1665, 1992, 2012, 2347, 2412, 2716, 2750, 3091, 3115, 3471, 3491, 3834, 3854, 4994, 5376, 5756]),
   (0x2040010040268, [112, 206, 223, 246, 262, 454, 489, 548, 604, 626, 796, 867, 889, 985, 1006, 1169, 1265, 1365, 1386, 1609, 1671, 1688, 1973, 1994, 2329, 2371, 2708, 2749, 3071, 3096, 3171, 3510, 3551, 3852, 3874, 4216, 4272]),
   (0x11401144228, [104, 131, 166, 263, 303, 451, 493, 510, 547, 606, 815, 824, 890, 968, 984, 1288, 1310, 1404, 1606, 1626, 1709, 2013, 2031, 2047, 2312, 2329, 2368, 2731, 2751, 3131, 3455, 3490, 3874, 4215, 4232, 5356, 5376]),
   (0x2011401144228, [113, 130, 167, 184, 283, 451, 493, 511, 547, 605, 811, 833, 873, 891, 965, 1290, 1310, 1384, 1614, 1632, 1669, 1952, 1987, 2050, 2312, 2330, 2392, 2751, 3111, 3495, 3852, 3875, 4212, 4975, 4995, 5357, 6117]),
   (0x2001401144228, [108, 122, 242, 301, 341, 450, 482, 585, 644, 683, 814, 834, 867, 885, 1025, 1272, 1289, 1385, 1606, 1689, 1728, 1956, 2006, 2087, 2374, 2392, 2410, 2731, 2789, 3153, 3169, 3472, 3490, 3853, 3874, 4217, 4234]),
   (0x1011440020228, [131, 145, 166, 265, 301, 473, 510, 528, 569, 584, 830, 852, 886, 929, 949, 1192, 1208, 1226, 1329, 1345, 1633, 1991, 2049, 2351, 2371, 2711, 2753, 3070, 3091, 3455, 3494, 3852, 4214, 4234, 4976, 5376, 5756])]

private theorem group8_ok : group8.all (fun z => isCompletion z.1 z.2) = true := by
  decide +kernel

private def group9 : List (Nat × List Nat) :=
  [(0x2400001140228, [94, 112, 224, 241, 282, 432, 474, 549, 566, 624, 795, 815, 908, 924, 949, 1252, 1305, 1329, 1609, 1631, 1648, 1969, 1987, 2011, 2333, 2710, 2730, 2750, 3073, 3096, 3113, 3514, 3836, 4615, 4633, 4995, 5357]),
   (0x2041010040228, [93, 109, 225, 246, 262, 432, 491, 549, 564, 664, 784, 908, 930, 948, 966, 1252, 1310, 1324, 1606, 1633, 1972, 1989, 2011, 2329, 2409, 2710, 2731, 2749, 3075, 3130, 3153, 3472, 3834, 3855, 5014, 5356, 5376]),
   (0x1024004201008, [35, 128, 226, 241, 303, 483, 512, 549, 566, 907, 929, 987, 1233, 1246, 1329, 1591, 1612, 1706, 1992, 2007, 2029, 2310, 2349, 2369, 2711, 2733, 2770, 3074, 3096, 3130, 3152, 3476, 3833, 4234, 4653, 5356, 5376])]

private theorem group9_ok : group9.all (fun z => isCompletion z.1 z.2) = true := by
  decide +kernel

private def witnesses :=
  group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9

/-- Every listed key has an explicit 37-row A2 completion. The checker tests the
sorted list of all 111 edges (with multiplicity) against the required edges. -/
theorem completions (k : Nat) (listed : k ∈ ([0x201161668, 0x601161668, 0x1601161668, 0x11601161668, 0x1011601161668, 0x600161668, 0x1600161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x1010200161668, 0x100000200161668, 0x1010000161668, 0x100000000161668, 0x100001200061668, 0x1011000061668, 0x100001000061668, 0x11210060668, 0x1011210060668, 0x11010060668, 0x1011010060668, 0x1000000600060668, 0x1011200060668, 0x100201120668, 0x4100201120668, 0x11401120668, 0x1011401120668, 0x100401120668, 0x1100401120668, 0x4100001120668, 0x4010200120668, 0x4100200120668, 0x100001400120668, 0x1100400120668, 0x4100000120668, 0x1011010020668, 0x4011010020668, 0x4001010020668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2041010040268, 0x2040010040268, 0x11401144228, 0x2011401144228, 0x2001401144228, 0x1011440020228, 0x2400001140228, 0x2041010040228, 0x1024004201008] : List Nat)) :
    ∃ rows : List Nat, isCompletion k rows = true := by
  have keys : witnesses.map Prod.fst = [0x201161668, 0x601161668, 0x1601161668, 0x11601161668, 0x1011601161668, 0x600161668, 0x1600161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x1010200161668, 0x100000200161668, 0x1010000161668, 0x100000000161668, 0x100001200061668, 0x1011000061668, 0x100001000061668, 0x11210060668, 0x1011210060668, 0x11010060668, 0x1011010060668, 0x1000000600060668, 0x1011200060668, 0x100201120668, 0x4100201120668, 0x11401120668, 0x1011401120668, 0x100401120668, 0x1100401120668, 0x4100001120668, 0x4010200120668, 0x4100200120668, 0x100001400120668, 0x1100400120668, 0x4100000120668, 0x1011010020668, 0x4011010020668, 0x4001010020668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2041010040268, 0x2040010040268, 0x11401144228, 0x2011401144228, 0x2001401144228, 0x1011440020228, 0x2400001140228, 0x2041010040228, 0x1024004201008] := by decide +kernel
  have allGood : witnesses.all (fun z => isCompletion z.1 z.2) = true := by
    simp only [witnesses, List.all_append, group1_ok, group2_ok, group3_ok, group4_ok, group5_ok, group6_ok, group7_ok, group8_ok, group9_ok, Bool.and_self]
  rw [← keys] at listed
  obtain ⟨⟨j,rows⟩,hm,rfl⟩ := List.mem_map.mp listed
  exact ⟨rows,List.all_eq_true.mp allGood _ hm⟩

end OrderTenWitnesses
