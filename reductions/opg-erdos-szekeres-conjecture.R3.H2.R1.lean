import OMAReductions.R_opg_erdos_szekeres_conjecture_R3

-- Reduction opg-erdos-szekeres-conjecture.R3.H2.R1
-- Credit: @mohui666

/-!
# Two ends of a convex chain

The split bound follows the rank-ideal method of Baek and Balko,
The Erdős–Szekeres Conjecture Revisited (SoCG 2025). A subset code
also records the exact width and the sum of the two endpoint ranks.

For each ordered set of signed triples satisfying the packet axiom,
rank_certificate_iff characterizes the absence of a long positive chain
and of a polygon by local bounded ranks indexed by the first vertex
and final edge. The geometric reduction projects away one extreme point.
H1 excludes a finite table on 32 vertices. H2 excludes a critical
extension for every larger exponent. Both remain conjectural. In
particular no realizability test is imposed on the packets.
-/

namespace OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R1

open Finset
open OMA.S_opg_erdos_szekeres_conjecture

lemma profile_separation {m : ℕ} (r b : Fin m → Fin m → ℕ)
    (h : ∀ i j k, i < j → j < k → r i j < r j k ∨ b i j < b j k)
    {i j : Fin m} (hij : i < j) :
    ¬ ∃ t, t < i ∧ r i j ≤ r t i ∧ b i j ≤ b t i := by
  rintro ⟨t, hti, hr, hb⟩
  exact (h t i j hti hij).elim (not_lt.mpr hr) (not_lt.mpr hb)

private lemma code_ext (f g : ℕ → ℕ) {p q : ℕ}
    (hf : ∀ a b, a < b → b < p → f a < f b)
    (hg : ∀ a b, a < b → b < q → g a < g b)
    (he : (range p).image f = (range q).image g) :
    p = q ∧ ∀ a < p, f a = g a := by
  have card (a : ℕ → ℕ) (n : ℕ) (ha : ∀ i j, i < j → j < n → a i < a j) :
      ((range n).image a).card = n := by
    have hm : StrictMonoOn a (↑(range n) : Set ℕ) :=
      fun _ _ j hj h => ha _ j h (mem_range.mp hj)
    rw [card_image_of_injOn hm.injOn, card_range]
  have cp := card f p hf
  have cq := card g q hg
  have eq : p = q := cp.symm.trans ((congrArg Finset.card he).trans cq)
  subst q
  have ef : (fun i : Fin p => f i) = ((range p).image f).orderEmbOfFin cp :=
    orderEmbOfFin_unique cp (fun i => mem_image_of_mem _ (mem_range.mpr i.isLt))
      (fun i j hij => hf i j hij j.isLt)
  have eg : (fun i : Fin p => g i) = ((range p).image f).orderEmbOfFin cp :=
    orderEmbOfFin_unique cp (fun i => by
      rw [he]
      exact mem_image_of_mem _ (mem_range.mpr i.isLt))
      (fun i j hij => hg i j hij j.isLt)
  exact ⟨rfl, fun a ha => congrFun (ef.trans eg.symm) ⟨a,ha⟩⟩

/- Label every vertex by a distinct subset of natural numbers. Its size
is one plus the maximum incoming red rank (zero for the first vertex).
Fitting the label into k slots is equivalent to the strict split bound. -/
set_option maxHeartbeats 1000000 in
lemma profile_codes {m : ℕ} (r b : Fin m → Fin m → ℕ)
    (h : ∀ i j l, i < j → j < l → r i j < r j l ∨ b i j < b j l) :
    ∃ w : Fin m → Finset ℕ, Function.Injective w ∧
      (∀ j, (w j).card = (Iio j).sup (fun i => r i j + 1)) ∧
      ∀ j k, w j ⊆ range k ↔ ∀ i l, i < j → l < j → r i j + b l j < k := by
  let p (j : Fin m) := (Iio j).sup (fun i => r i j + 1)
  let A (j : Fin m) (t : ℕ) := (Iio j).filter (fun i => t ≤ r i j)
  let y (j : Fin m) (t : ℕ) := (A j t).sup (fun i => b i j)
  let f (j : Fin m) (a : ℕ) := a + y j (p j - 1 - a)
  let w (j : Fin m) := (range (p j)).image (f j)
  have hp {i j : Fin m} (ij : i < j) : r i j + 1 ≤ p j :=
    le_sup (f := fun t => r t j + 1) (mem_Iio.mpr ij)
  have realize (j : Fin m) (t : ℕ) (ht : t < p j) :
      ∃ l, l < j ∧ t ≤ r l j ∧ y j t = b l j := by
    have ne : (A j t).Nonempty := by
      by_contra hn
      have hl : p j ≤ t := by
        refine Finset.sup_le fun i hi => ?_
        by_contra! hti
        exact hn ⟨i, mem_filter.mpr ⟨hi, by omega⟩⟩
      omega
    obtain ⟨l,hl,he⟩ := exists_mem_eq_sup _ ne (fun i => b i j)
    obtain ⟨hl1,hl2⟩ := mem_filter.mp hl
    exact ⟨l,mem_Iio.mp hl1,hl2,he⟩
  have hm (j : Fin m) : ∀ a c, a < c → c < p j → f j a < f j c := by
    intro a c hac hc
    have le : y j (p j - 1 - a) ≤ y j (p j - 1 - c) := by
      refine Finset.sup_le fun i hi => le_sup (f := fun t => b t j) ?_
      obtain ⟨hi,hr⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,by omega⟩
    unfold f
    omega
  have hi (i j : Fin m) (ij : i < j) : w i ≠ w j := by
    intro eq
    obtain ⟨e,ee⟩ := code_ext _ _ (hm i) (hm j) eq
    let a := p j - 1 - r i j
    have hr := hp ij
    have ha : a < p i := by dsimp [a]; omega
    have hh := ee a ha
    unfold f at hh
    have et : p j - 1 - a = r i j := by dsimp [a]; omega
    rw [e,et] at hh
    have low : b i j ≤ y j (r i j) :=
      le_sup (f := fun t => b t j) (mem_filter.mpr ⟨mem_Iio.mpr ij, le_rfl⟩)
    obtain ⟨l,hl,hlr,hlb⟩ := realize i (r i j) (by omega)
    exact profile_separation r b h ij ⟨l,hl,hlr,by omega⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j eq
    exact le_antisymm (le_of_not_gt (fun gt => hi j i gt eq.symm))
      (le_of_not_gt (fun gt => hi i j gt eq))
  · intro j
    have hs : StrictMonoOn (f j) (↑(range (p j)) : Set ℕ) :=
      fun a _ c hc lt => hm j a c lt (mem_range.mp hc)
    exact (card_image_of_injOn hs.injOn).trans (card_range _)
  · intro j k
    constructor
    · intro sub i l ij lj
      have hr := hp ij
      have he := mem_range.mp (sub (mem_image_of_mem (f j)
        (mem_range.mpr (show p j - 1 < p j by omega))))
      unfold f at he
      rw [Nat.sub_self] at he
      have hb : b l j ≤ y j 0 :=
        le_sup (f := fun t => b t j) (mem_filter.mpr ⟨mem_Iio.mpr lj, Nat.zero_le _⟩)
      omega
    · intro bound z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      have ha' := mem_range.mp ha
      obtain ⟨i,hi,hr,_⟩ := realize j (p j - 1) (by omega)
      obtain ⟨l,hl,_,hb⟩ := realize j (p j - 1 - a) (by omega)
      specialize bound i l hi hl
      apply mem_range.mpr
      unfold f
      omega

lemma endpoint_bound {m k : ℕ} (r b : Fin m → Fin m → ℕ)
    (h : ∀ i j l, i < j → j < l → r i j < r j l ∨ b i j < b j l)
    (cap : ∀ i j l, i < l → j < l → r i l + b j l < k) :
    m ≤ 2 ^ k := by
  obtain ⟨w,hw,_,slot⟩ := profile_codes r b h
  have sub : univ.image w ⊆ (range k).powerset := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr ((slot j k).mpr (fun i l => cap i l j))
  simpa only [card_image_of_injective _ hw, card_univ, Fintype.card_fin, card_powerset,
    card_range] using card_le_card sub


/-- Width-wise bound, valid simultaneously at every threshold. -/
lemma width_capacity {m : ℕ} (r b : Fin m → Fin m → ℕ)
    (h : ∀ i j l, i < j → j < l → r i j < r j l ∨ b i j < b j l)
    (s : Finset (Fin m)) (t p : ℕ)
    (width : ∀ j ∈ s, (Iio j).sup (fun i => r i j + 1) = p)
    (short : ∀ j ∈ s, ∀ i l, i < j → l < j → r i j + b l j < t) :
    s.card ≤ t.choose p := by
  obtain ⟨w,hw,card,slot⟩ := profile_codes r b h
  have sub : s.image w ⊆ (range t).powersetCard p := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact mem_powersetCard.mpr ⟨(slot j t).mpr (short j hj),(card j).trans (width j hj)⟩
  simpa only [card_image_of_injective _ hw, card_powersetCard, card_range] using card_le_card sub

/- After removing one extreme point, a true chain of k+1 vertices
would already finish the problem. This deletes the full k-slot word.
On exactly 2^k vertices a split must therefore occur, and if only one
vertex is long, every proper word occurs at a short vertex. -/
set_option maxHeartbeats 600000 in
lemma missing_word {m k : ℕ} (size : m = 2 ^ k) (r b : Fin m → Fin m → ℕ)
    (h : ∀ i j l, i < j → j < l → r i j < r j l ∨ b i j < b j l)
    (hk : 0 < k) (small : ∀ i j, i < j → r i j + 1 < k) :
    ∃ i l j, i < j ∧ l < j ∧ k ≤ r i j + b l j := by
  obtain ⟨w,hw,card,slot⟩ := profile_codes r b h
  by_contra! cap
  have sub : univ.image w ⊆ (range k).powerset := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr ((slot j k).mpr (fun i l ij lj => cap i l j ij lj))
  have eq : univ.image w = (range k).powerset := by
    apply eq_of_subset_of_card_le sub
    simp only [card_image_of_injective _ hw, card_univ, Fintype.card_fin, card_powerset,
      card_range, size, le_refl]
  have full : range k ∈ univ.image w := by rw [eq]; exact mem_powerset.mpr Subset.rfl
  obtain ⟨j,_,hj⟩ := mem_image.mp full
  have ht : (Iio j).sup (fun i => r i j + 1) ≤ k - 1 := by
    refine Finset.sup_le fun i hi => ?_
    have := small i j (mem_Iio.mp hi)
    omega
  rw [← card,hj,card_range] at ht
  omega

/- Ranks count edges, with zero reserved for an impossible state.
Take the maximum over the first vertex, then subtract the last edge. -/
set_option maxHeartbeats 1000000 in
lemma force_split {k m : ℕ} (hk : 1 ≤ k) (size : m = 2 ^ k)
    (col : Fin m → Fin m → Fin m → Bool)
    (f : Bool → Fin m → Fin m → Fin m → ℕ)
    (base : ∀ s i j, i < j → 1 ≤ f s i i j)
    (grow : ∀ a i j l, a ≤ i → i < j → j < l →
      0 < f (col i j l) a i j → f (col i j l) a i j < f (col i j l) a j l)
    (small : ∀ a i j, a ≤ i → i < j → f true a i j < k)
    (pair : ∀ a i t j, a ≤ i → a ≤ t → i < j → t < j →
      f true a i j + f false a t j ≤ k + 1) :
    ∃ a b i t j, a ≤ i ∧ b ≤ t ∧ i < j ∧ t < j ∧ a ≠ b ∧
      k + 2 ≤ f true a i j + f false b t j := by
  let u (s : Bool) (i j : Fin m) := (Iic i).sup (fun a => f s a i j)
  let r (s : Bool) (i j : Fin m) := u s i j - 1
  have get (s : Bool) (i j : Fin m) : ∃ a, a ≤ i ∧ u s i j = f s a i j := by
    obtain ⟨a,ha,e⟩ := exists_mem_eq_sup (Iic i) ⟨i,mem_Iic.mpr le_rfl⟩ (fun a => f s a i j)
    exact ⟨a,mem_Iic.mp ha,e⟩
  have pos (s : Bool) {i j : Fin m} (hij : i < j) : 1 ≤ u s i j :=
    (base s i j hij).trans (le_sup (f := fun a => f s a i j) (mem_Iic.mpr le_rfl))
  have step (i j l : Fin m) (ij : i < j) (jl : j < l) :
      r true i j < r true j l ∨ r false i j < r false j l := by
    let s := col i j l
    have inc : r s i j < r s j l := by
      obtain ⟨a,ha,e⟩ := get s i j
      have hp := pos s ij
      have he : f s a i j < f s a j l := grow a i j l ha ij jl (e ▸ hp)
      have bound : f s a j l ≤ u s j l :=
        le_sup (f := fun z => f s z j l) (mem_Iic.mpr (ha.trans ij.le))
      unfold r
      omega
    cases hs : s
    · exact Or.inr (hs ▸ inc)
    · exact Or.inl (hs ▸ inc)
  have cut (i j : Fin m) (ij : i < j) : r true i j + 1 < k := by
    obtain ⟨a,ha,e⟩ := get true i j
    have := small a i j ha ij
    have := pos true ij
    unfold r
    omega
  obtain ⟨i,t,j,ij,tj,big⟩ := missing_word size _ _ step hk cut
  obtain ⟨a,ha,ea⟩ := get true i j
  obtain ⟨b,hb,eb⟩ := get false t j
  have high : k + 2 ≤ f true a i j + f false b t j := by
    have h₁ := pos true ij
    have h₂ := pos false tj
    unfold r at big
    omega
  refine ⟨a,b,i,t,j,ha,hb,ij,tj,?_,high⟩
  intro eq
  subst b
  have := pair a i t j ha hb ij tj
  omega

/- Exact equality profile. If 2^k - 1 vertices are short and red ranks
are small, there are exactly binomial(k,p) of each width p below k.
This applies to the 31 surviving endpoints if only one of 32 is long. -/
set_option maxHeartbeats 850000 in
lemma saturated_widths {m k : ℕ} (hk : 0 < k)
    (r b : Fin m → Fin m → ℕ)
    (h : ∀ i j l, i < j → j < l → r i j < r j l ∨ b i j < b j l)
    (s : Finset (Fin m)) (size : s.card + 1 = 2^k)
    (small : ∀ j ∈ s, ∀ i, i < j → r i j + 1 < k)
    (short : ∀ j ∈ s, ∀ i l, i < j → l < j → r i j + b l j < k)
    (p : ℕ) (hp : p < k) :
    (s.filter (fun j => (Iio j).sup (fun i => r i j + 1) = p)).card = k.choose p := by
  obtain ⟨w,hw,card,slot⟩ := profile_codes r b h
  have sub : s.image w ⊆ (range k).powerset.erase (range k) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    refine mem_erase.mpr ⟨?_,mem_powerset.mpr ((slot j k).mpr (short j hj))⟩
    have lt : (Iio j).sup (fun i => r i j + 1) ≤ k - 1 := by
      refine Finset.sup_le fun i hi => ?_
      have := small j hj i (mem_Iio.mp hi)
      omega
    rw [← card] at lt
    intro e
    rw [e,card_range] at lt
    omega
  have sat := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (mem_powerset.mpr (Subset.rfl : range k ⊆ range k)),
      card_powerset,card_range,card_image_of_injective _ hw,← size]
    omega)
  have image : (s.filter (fun j => (Iio j).sup (fun i => r i j + 1) = p)).image w =
      (range k).powersetCard p := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hj,cj⟩ := mem_filter.mp hj
      exact mem_powersetCard.mpr ⟨(slot j k).mpr (short j hj),(card _).trans cj⟩
    · intro hz
      obtain ⟨hz,c⟩ := mem_powersetCard.mp hz
      have ne : z ≠ range k := by
        intro e
        rw [e,card_range] at c
        omega
      have hit : z ∈ s.image w := by
        rw [sat]
        exact mem_erase.mpr ⟨ne,mem_powerset.mpr hz⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(card _).symm.trans c⟩,rfl⟩
  simpa only [card_image_of_injective _ hw,card_powersetCard,card_range] using
    congrArg Finset.card image

/-- The 32-point fan obstruction. All variables, including the edge
ranks, have finite domains. No realizability assumption is imposed. -/
def H1 : Prop :=
  let k : ℕ := 5
  ∀ (col : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k) → Bool)
    (w : Bool → Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k) → Fin (k + 1)),
    let r := fun s a i j => (w s a i j).val
    (∀ a b c d, a < b → b < c → c < d →
      (col a b c = col a b d ∧ col a b d = col a c d) ∨
      (col a b c = col a b d ∧ col a c d = col b c d) ∨
      (col a b d = col a c d ∧ col a c d = col b c d)) →
    (∀ s i j, i < j → 1 ≤ r s i i j) →
    (∀ a i j l, a ≤ i → i < j → j < l →
      0 < r (col i j l) a i j → r (col i j l) a i j < r (col i j l) a j l) →
    (∀ a i j, a ≤ i → i < j → r true a i j < k) →
    (∀ a i t j, a ≤ i → a ≤ t → i < j → t < j →
      r true a i j + r false a t j ≤ k + 1) →
    (∃ a b i t j, a ≤ i ∧ b ≤ t ∧ i < j ∧ t < j ∧ a ≠ b ∧
      k + 2 ≤ r true a i j + r false b t j) →
    False

/-- A critical extension obstruction. Every half-sized ordered restriction
must already attain either the short-side limit or the paired limit. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
  ∀ (col : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k) → Bool)
    (w : Bool → Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k) → Fin (k + 1)),
    let r := fun s a i j => (w s a i j).val
    (∀ a b c d, a < b → b < c → c < d →
      (col a b c = col a b d ∧ col a b d = col a c d) ∨
      (col a b c = col a b d ∧ col a c d = col b c d) ∨
      (col a b d = col a c d ∧ col a c d = col b c d)) →
    (∀ s i j, i < j → 1 ≤ r s i i j) →
    (∀ a i j l, a ≤ i → i < j → j < l →
      0 < r (col i j l) a i j → r (col i j l) a i j < r (col i j l) a j l) →
    (∀ a i j, a ≤ i → i < j → r true a i j < k) →
    (∀ a i t j, a ≤ i → a ≤ t → i < j → t < j →
      r true a i j + r false a t j ≤ k + 1) →
    (∃ a b i t j, a ≤ i ∧ b ≤ t ∧ i < j ∧ t < j ∧ a ≠ b ∧
      k + 2 ≤ r true a i j + r false b t j) →
    (∀ e : Fin (2 ^ (k - 1)) ↪o Fin (2 ^ k),
      (∃ a i j, a ≤ i ∧ i < j ∧ k - 1 ≤ r true (e a) (e i) (e j)) ∨
      (∃ a i t j, a ≤ i ∧ a ≤ t ∧ i < j ∧ t < j ∧
        k + 1 ≤ r true (e a) (e i) (e j) + r false (e a) (e t) (e j))) →
    False

set_option maxHeartbeats 1300000 in
lemma no_table (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 5 ≤ k)
    (col : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k) → Bool)
    (r : Bool → Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k) → ℕ)
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (col a b c = col a b d ∧ col a b d = col a c d) ∨
      (col a b c = col a b d ∧ col a c d = col b c d) ∨
      (col a b d = col a c d ∧ col a c d = col b c d))
    (bound : ∀ s a i j, r s a i j ≤ k)
    (base : ∀ s i j, i < j → 1 ≤ r s i i j)
    (grow : ∀ a i j l, a ≤ i → i < j → j < l →
      0 < r (col i j l) a i j → r (col i j l) a i j < r (col i j l) a j l)
    (small : ∀ a i j, a ≤ i → i < j → r true a i j < k)
    (pair : ∀ a i t j, a ≤ i → a ≤ t → i < j → t < j →
      r true a i j + r false a t j ≤ k + 1) : False := by
  induction k, hk using Nat.le_induction with
  | base =>
    let w := fun s a i j => (⟨r s a i j,Nat.lt_succ_of_le (bound s a i j)⟩ : Fin 6)
    exact h₁ col w packet base grow small pair
      (force_split (k := 5) (by decide) rfl col r base grow small pair)
  | succ k hk ih =>
    let w := fun s a i j => (⟨r s a i j,Nat.lt_succ_of_le (bound s a i j)⟩ : Fin (k + 2))
    apply h₂ (k+1) (by omega) col w packet base grow small pair
      (force_split (k := k+1) (by omega) rfl col r base grow small pair)
    intro e
    change (∃ a i j, a ≤ i ∧ i < j ∧ k ≤ r true (e a) (e i) (e j)) ∨
      (∃ a i t j, a ≤ i ∧ a ≤ t ∧ i < j ∧ t < j ∧
        k+2 ≤ r true (e a) (e i) (e j) + r false (e a) (e t) (e j))
    by_contra! bad
    obtain ⟨cup, both⟩ := bad
    let f (s : Bool) (a i j : Fin (2 ^ k)) :=
      if a ≤ i ∧ i < j then r s (e a) (e i) (e j) else 0
    apply ih (fun i j l => col (e i) (e j) (e l)) f
    · intro a b c d ab bc cd
      exact packet _ _ _ _ (e.strictMono ab) (e.strictMono bc) (e.strictMono cd)
    · intro s a i j
      by_cases p : a ≤ i ∧ i < j
      · simp only [f, if_pos p]
        cases s
        · have h := both a a i j le_rfl p.1 (p.1.trans_lt p.2) p.2
          have h' := base true _ _ (e.strictMono (p.1.trans_lt p.2))
          omega
        · exact (cup a i j p.1 p.2).le
      · simp [f,p]
    · intro s i j ij
      simpa only [f, if_pos (And.intro (le_refl i) ij)] using base s _ _ (e.strictMono ij)
    · intro a i j l ai ij jl
      simp only [f, if_pos (And.intro ai ij), if_pos (And.intro (ai.trans ij.le) jl)]
      exact grow _ _ _ _ (e.monotone ai) (e.strictMono ij) (e.strictMono jl)
    · intro a i j ai ij
      simpa only [f,if_pos (And.intro ai ij)] using cup a i j ai ij
    · intro a i t j ai at' ij tj
      simp only [f,if_pos (And.intro ai ij),if_pos (And.intro at' tj)]
      exact Nat.le_of_lt_succ (both a i t j ai at' ij tj)

section Chains

variable {m : ℕ} {col : Fin m → Fin m → Fin m → Bool}

/-- Opposite middle signs in a packet determine its outer signs. -/
private lemma switch_packet {u v w z : Bool} (diff : v ≠ w)
    (p : (u=v ∧ v=w) ∨ (u=v ∧ w=z) ∨ (v=w ∧ w=z)) :
    u = v ∧ w = z := by
  rcases p with h | h | h
  · exact (diff h.2).elim
  · exact h
  · exact (diff h.1).elim

private lemma one_side
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (col a b c = col a b d ∧ col a b d = col a c d) ∨
      (col a b c = col a b d ∧ col a c d = col b c d) ∨
      (col a b d = col a c d ∧ col a c d = col b c d))
    {C D : Finset (Fin m)} {a d : Fin m}
    (ca : a ∈ C) (cd : d ∈ C) (da : a ∈ D) (dd : d ∈ D)
    (ends : ∀ x ∈ C ∪ D, a ≤ x ∧ x ≤ d)
    {s t : Bool} (diff : s ≠ t)
    (mc : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z → col x y z = s)
    (md : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x < y → y < z → col x y z = t)
    {x y z : Fin m} (hx : x ∈ C ∪ D) (hy : y ∈ C) (hz : z ∈ C ∪ D)
    (xy : x < y) (yz : y < z) : col x y z = s := by
  have xlo := (ends x hx).1
  have zhi := (ends z hz).2
  have ay := xlo.trans_lt xy
  have yd := yz.trans_le zhi
  have middle := mc a ca y hy d cd ay yd
  by_cases xc : x ∈ C
  · by_cases zc : z ∈ C
    · exact mc x xc y hy z zc xy yz
    have zd := (mem_union.mp hz).resolve_left zc
    have zlt : z < d := lt_of_le_of_ne zhi (fun e => zc (e.symm ▸ cd))
    have right := md a da z zd d dd (ay.trans yz) zlt
    have xzd : col x z d = t := by
      rcases xlo.eq_or_lt with eq | ax
      · rwa [← eq]
      have left := mc a ca x xc d cd ax (xy.trans yd)
      have ne : col a x d ≠ col a z d := by rwa [left,right]
      exact (switch_packet ne (packet a x z d ax (xy.trans yz) zlt)).2.symm.trans right
    have xyd := mc x xc y hy d cd xy yd
    have ne : col x y d ≠ col x z d := by rwa [xyd,xzd]
    exact (switch_packet ne (packet x y z d xy yz zlt)).1.trans xyd
  · have xd := (mem_union.mp hx).resolve_left xc
    have ax : a < x := lt_of_le_of_ne xlo (fun e => xc (e ▸ ca))
    have left := md a da x xd d dd ax (xy.trans yd)
    have ayz : col a y z = s := by
      by_cases zc : z ∈ C
      · exact mc a ca y hy z zc ay yz
      have zd := (mem_union.mp hz).resolve_left zc
      have zlt : z < d := lt_of_le_of_ne zhi (fun e => zc (e.symm ▸ cd))
      have right := md a da z zd d dd (ay.trans yz) zlt
      have ne : col a y d ≠ col a z d := by rwa [middle,right]
      exact (switch_packet ne (packet a y z d ay yz zlt)).1.trans middle
    have axz : col a x z = t := by
      by_cases zd : z ∈ D
      · exact md a da x xd z zd ax (xy.trans yz)
      have zc := (mem_union.mp hz).resolve_right zd
      have zlt : z < d := lt_of_le_of_ne zhi (fun e => zd (e.symm ▸ dd))
      have right := mc a ca z zc d cd (ay.trans yz) zlt
      have ne : col a x d ≠ col a z d := by rw [left,right]; exact diff.symm
      exact (switch_packet ne (packet a x z d ax (xy.trans yz) zlt)).1.trans left
    have ne : col a x z ≠ col a y z := by rw [axz,ayz]; exact diff.symm
    exact (switch_packet ne (packet a x y z ax xy yz)).2.symm.trans ayz

/-- Share both endpoints. Then the intersection has exactly two members,
and the sign of every ordered triple depends only on its middle vertex. -/
lemma aligned_chains
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (col a b c = col a b d ∧ col a b d = col a c d) ∨
      (col a b c = col a b d ∧ col a c d = col b c d) ∨
      (col a b d = col a c d ∧ col a c d = col b c d))
    {C D : Finset (Fin m)} {a d : Fin m} (ad : a < d)
    (ca : a ∈ C) (cd : d ∈ C) (da : a ∈ D) (dd : d ∈ D)
    (ends : ∀ x ∈ C ∪ D, a ≤ x ∧ x ≤ d)
    (mc : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z → col x y z = true)
    (md : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x < y → y < z → col x y z = false) :
    (C ∪ D).card + 2 = C.card + D.card ∧
    ∃ v : Fin m → Bool, ∀ x ∈ C ∪ D, ∀ y ∈ C ∪ D, ∀ z ∈ C ∪ D,
      x < y → y < z → col x y z = v y := by
  have inter : C ∩ D = {a,d} := by
    ext y
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨yc,yd⟩
      obtain ⟨lo,hi⟩ := ends y (mem_union_left _ yc)
      rcases lo.eq_or_lt with e | ay
      · exact Or.inl e.symm
      rcases hi.eq_or_lt with e | yd'
      · exact Or.inr e
      have bad := (mc a ca y yc d cd ay yd').symm.trans (md a da y yd d dd ay yd')
      contradiction
    · rintro (rfl|rfl)
      · exact ⟨ca,da⟩
      · exact ⟨cd,dd⟩
  refine ⟨?_,fun y => decide (y ∈ C),?_⟩
  · have h := card_union_add_card_inter C D
    simpa [inter,ad.ne] using h
  intro x hx y hy z hz xy yz
  by_cases yc : y ∈ C
  · simp only [yc,decide_true]
    exact one_side packet ca cd da dd ends (by decide : true ≠ false) mc md hx yc hz xy yz
  · simp only [decide_eq_false yc]
    rw [union_comm] at hx hy hz ends
    exact one_side packet da dd ca cd ends (by decide : false ≠ true) md mc hx
      ((mem_union.mp hy).resolve_right yc) hz xy yz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a31121cb28d35138f13a4d01a677b36524c71bc1/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R2.H1.lean#L19-L66 (via LTS Wiki)
-- Adapted from SignotopeCupCap.cup_extend for either sign and an arbitrary last edge.
private lemma extend_chain
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (col a b c = col a b d ∧ col a b d = col a c d) ∨
      (col a b c = col a b d ∧ col a c d = col b c d) ∨
      (col a b d = col a c d ∧ col a c d = col b c d))
    {C : Finset (Fin m)} {i j l : Fin m} {s : Bool}
    (mc : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z → col x y z = s)
    (hi : i ∈ C) (hj : j ∈ C) (last : ∀ x ∈ C, x = j ∨ x ≤ i)
    (ij : i < j) (jl : j < l) (h : col i j l = s) :
    ∀ x ∈ insert l C, ∀ y ∈ insert l C, ∀ z ∈ insert l C, x < y → y < z → col x y z = s := by
  have trans {x y z t : Fin m} (xy : x < y) (yz : y < z) (zt : z < t)
      (e : col x y z = s) (e' : col y z t = s) : col x y t = s ∧ col x z t = s := by
    rcases packet x y z t xy yz zt with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
    · exact ⟨u.symm.trans e,v.symm.trans (u.symm.trans e)⟩
    · exact ⟨u.symm.trans e,v.trans e'⟩
    · exact ⟨u.trans (v.trans e'),v.trans e'⟩
  have one (x) (hx : x ∈ C) (xj : x < j) : col x j l = s := by
    rcases ((last x hx).resolve_left xj.ne).eq_or_lt with e | xi
    · rwa [e]
    exact (trans xi ij jl (mc _ hx _ hi _ hj xi ij) h).2
  have top (x) (hx : x ∈ insert l C) : x ≤ l := by
    rcases mem_insert.mp hx with rfl|hx
    · exact le_rfl
    rcases last x hx with rfl|xi
    · exact jl.le
    exact xi.trans (ij.trans jl).le
  intro x hx y hy z hz xy yz
  have xc := (mem_insert.mp hx).resolve_left (xy.trans_le (top _ hy)).ne
  have yc := (mem_insert.mp hy).resolve_left (yz.trans_le (top _ hz)).ne
  rcases mem_insert.mp hz with rfl | zc
  · rcases last y yc with rfl | yi
    · exact one x xc xy
    have yj := yi.trans_lt ij
    exact (trans xy yj jl (mc _ xc _ yc _ hj xy yj) (one y yc yj)).1
  exact mc _ xc _ yc _ zc xy yz

end Chains

/-- Any admissible rank table dominates every monochromatic chain.
No packet axiom is needed for this direction. -/
lemma chain_lower {m : ℕ} (col : Fin m → Fin m → Fin m → Bool)
    (f : Bool → Fin m → Fin m → Fin m → ℕ)
    (base : ∀ s i j, i < j → 1 ≤ f s i i j)
    (grow : ∀ a i j l, a ≤ i → i < j → j < l →
      0 < f (col i j l) a i j → f (col i j l) a i j < f (col i j l) a j l)
    (s : Bool) (C : Finset (Fin m)) :
    ∀ a j, a < j → a ∈ C → j ∈ C → (∀ x ∈ C, a ≤ x ∧ x ≤ j) →
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z → col x y z = s) →
      ∃ i ∈ C, a ≤ i ∧ i < j ∧ C.card ≤ f s a i j + 1 := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro a j aj ha hj ends mono
    let U := C.erase j
    have ha' : a ∈ U := mem_erase.mpr ⟨aj.ne,ha⟩
    let i := U.max' ⟨a,ha'⟩
    have hi : i ∈ U := U.max'_mem _
    have ij := lt_of_le_of_ne (ends _ (mem_erase.mp hi).2).2 (mem_erase.mp hi).1
    have ai : a ≤ i := U.le_max' _ ha'
    have card : U.card + 1 = C.card := card_erase_add_one hj
    refine ⟨i,(mem_erase.mp hi).2,ai,ij,?_⟩
    have sub : U ⊆ C := erase_subset _ _
    have limits (x) (hx : x ∈ U) : a ≤ x ∧ x ≤ i :=
      ⟨(ends _ (sub hx)).1,U.le_max' _ hx⟩
    rcases ai.eq_or_lt with eq|ai
    · have c : U.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        have := limits _ hx
        have := limits _ hy
        omega
      have start := base s a j aj
      rw [← eq]
      omega
    have two : 1 < U.card := one_lt_card.mpr ⟨a,ha',i,hi,ai.ne⟩
    obtain ⟨u,hu,au,ui,low⟩ := ih U (erase_ssubset hj) a i ai ha' hi limits
      (fun x hx y hy z hz => mono x (sub hx) y (sub hy) z (sub hz))
    have ext := grow a u i j au ui ij
    rw [mono _ (sub hu) _ (sub hi) _ hj ui ij] at ext
    have := ext (by omega)
    omega

/- For any number of vertices the bounded table is an exact certificate
of avoidance on a fixed signotope. Only the forward direction needs the
packet axiom. No realization or geometric point is used in this result. -/
set_option maxHeartbeats 2200000 in
lemma rank_certificate_iff (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (col : Fin m → Fin m → Fin m → Bool)
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (col a b c = col a b d ∧ col a b d = col a c d) ∨
      (col a b c = col a b d ∧ col a c d = col b c d) ∨
      (col a b d = col a c d ∧ col a c d = col b c d)) :
    (¬ ((∃ C : Finset (Fin m), k + 1 ≤ C.card ∧
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z → col x y z = true) ∨
    (∃ T : Finset (Fin m), k + 2 ≤ T.card ∧
      ∃ v : Fin m → Bool, ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        x < y → y < z → col x y z = v y))) ↔
    ∃ r : Bool → Fin m → Fin m → Fin m → ℕ,
      (∀ s a i j, r s a i j ≤ k) ∧
      (∀ s i j, i < j → 1 ≤ r s i i j) ∧
      (∀ a i j l, a ≤ i → i < j → j < l →
        0 < r (col i j l) a i j → r (col i j l) a i j < r (col i j l) a j l) ∧
      (∀ a i j, a ≤ i → i < j → r true a i j < k) ∧
      (∀ a i t j, a ≤ i → a ≤ t → i < j → t < j →
        r true a i j + r false a t j ≤ k + 1) := by
  classical
  constructor
  · intro neg
    have poly (T : Finset (Fin m)) (v : Fin m → Bool)
        (hp : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → col x y z = v y) :
        T.card ≤ k + 1 := by
      by_contra! e
      exact neg (Or.inr ⟨T,by omega,v,hp⟩)
    let valid (s : Bool) (a i j : Fin m) (C : Finset (Fin m)) :=
      a ≤ i ∧ i < j ∧ a ∈ C ∧ i ∈ C ∧ j ∈ C ∧
      (∀ x ∈ C, a ≤ x ∧ (x = j ∨ x ≤ i)) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z → col x y z = s)
    let pool (s : Bool) (a i j : Fin m) :=
      (univ : Finset (Finset (Fin m))).filter (valid s a i j)
    let r (s : Bool) (a i j : Fin m) := (pool s a i j).sup (fun C => C.card - 1)
    have lower {s a i j C} (v : valid s a i j C) : C.card - 1 ≤ r s a i j :=
      le_sup (f := fun T : Finset (Fin m) => T.card - 1)
        (mem_filter.mpr ⟨mem_univ _,v⟩)
    have get {s a i j} (pos : 0 < r s a i j) :
        ∃ C, valid s a i j C ∧ r s a i j = C.card - 1 := by
      have ne : (pool s a i j).Nonempty := by
        by_contra emp
        have e := not_nonempty_iff_eq_empty.mp emp
        simp [r,e] at pos
      obtain ⟨C,hC,e⟩ := exists_mem_eq_sup _ ne (fun C => C.card - 1)
      exact ⟨C,(mem_filter.mp hC).2,e⟩
    have bound (s a i j) : r s a i j ≤ k := by
      refine Finset.sup_le fun C hC => ?_
      obtain ⟨_,_,_,_,_,_,hc⟩ := (mem_filter.mp hC).2
      have := poly C (fun _ => s) hc
      omega
    refine ⟨r,bound,?_,?_,?_,?_⟩
    · intro s i j ij
      have v : valid s i i j {i,j} := by
        refine ⟨le_rfl,ij,by simp,by simp,by simp,?_,?_⟩
        · intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ⟨le_rfl,Or.inr le_rfl⟩
          · exact ⟨ij.le,Or.inl rfl⟩
        intro x hx y hy z hz xy yz
        simp only [mem_insert,mem_singleton] at hx hy hz
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> omega
      simpa [ij.ne] using lower v
    · intro a i j l ai ij jl pos
      obtain ⟨C,⟨_,_,ha,hi,hj,ends,mc⟩,eq⟩ := get pos
      have last (x) (hx : x ∈ C) := (ends x hx).2
      have high (x) (hx : x ∈ C) : x ≤ j :=
        (last x hx).elim (fun h => h.le) (fun h => h.trans ij.le)
      have vl : valid (col i j l) a j l (insert l C) := by
        refine ⟨ai.trans ij.le,jl,mem_insert_of_mem ha,mem_insert_of_mem hj,mem_insert_self _ _,
          ?_,extend_chain packet mc hi hj last ij jl rfl⟩
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨ai.trans (ij.trans jl).le,Or.inl rfl⟩
        exact ⟨(ends x hx).1,Or.inr (high x hx)⟩
      have h := lower vl
      rw [card_insert_of_notMem (show l ∉ C from fun h => (not_le.mpr jl) (high l h))] at h
      omega
    · intro a i j ai ij
      by_contra! large
      obtain ⟨C,⟨_,_,_,_,_,_,mc⟩,eq⟩ := get (show 0 < r true a i j by omega)
      exact neg (Or.inl ⟨C,by omega,mc⟩)
    · intro a i t j ai at' ij tj
      have bt := bound true a i j
      have bf := bound false a t j
      by_contra! large
      obtain ⟨C,⟨_,_,ca,_,cj,ec,mc⟩,c⟩ := get (show 0 < r true a i j by omega)
      obtain ⟨D,⟨_,_,da,_,dj,ed,md⟩,d⟩ := get (show 0 < r false a t j by omega)
      have ends (x) (hx : x ∈ C ∪ D) : a ≤ x ∧ x ≤ j := by
        rcases mem_union.mp hx with hc | hd
        · exact ⟨(ec x hc).1,(ec x hc).2.elim (fun h => h.le) (fun h => h.trans ij.le)⟩
        exact ⟨(ed x hd).1,(ed x hd).2.elim (fun h => h.le) (fun h => h.trans tj.le)⟩
      obtain ⟨card,v,p⟩ := aligned_chains packet (ai.trans_lt ij) ca cj da dj ends mc md
      have := poly _ v p
      omega
  · rintro ⟨r,_,base,grow,small,pair⟩ (⟨C,sz,mc⟩ | ⟨T,sz,v,mv⟩)
    · have ne : C.Nonempty := card_pos.mp (by omega)
      have lt : C.min' ne < C.max' ne := C.min'_lt_max'_of_card (by omega)
      obtain ⟨i,_,ai,ij,long⟩ := chain_lower col r base grow true C _ _ lt
        (C.min'_mem _) (C.max'_mem _) (fun x hx => ⟨C.min'_le x hx,C.le_max' x hx⟩) mc
      have := small _ _ _ ai ij
      omega
    have ne : T.Nonempty := card_pos.mp (by omega)
    let a := T.min' ne
    let j := T.max' ne
    have aj : a < j := T.min'_lt_max'_of_card (by omega)
    let C (s : Bool) := T.filter (fun u => u = a ∨ u = j ∨ v u = s)
    have ca (s) : a ∈ C s := mem_filter.mpr ⟨T.min'_mem ne,Or.inl rfl⟩
    have cj (s) : j ∈ C s := mem_filter.mpr ⟨T.max'_mem ne,Or.inr (Or.inl rfl)⟩
    have ends (s x) (hx : x ∈ C s) : a ≤ x ∧ x ≤ j :=
      ⟨T.min'_le _ (mem_filter.mp hx).1,T.le_max' _ (mem_filter.mp hx).1⟩
    have mono (s) : ∀ x ∈ C s, ∀ y ∈ C s, ∀ z ∈ C s, x < y → y < z → col x y z = s := by
      intro x hx y hy z hz xy yz
      obtain ⟨hy',h⟩ := mem_filter.mp hy
      rw [mv x (mem_filter.mp hx).1 y hy' z (mem_filter.mp hz).1 xy yz]
      exact (h.resolve_left ((ends s x hx).1.trans_lt xy).ne').resolve_left
        (yz.trans_le (ends s z hz).2).ne
    obtain ⟨i,_,ai,ij,lo⟩ := chain_lower col r base grow true (C true) a j aj (ca _) (cj _)
      (ends _) (mono _)
    obtain ⟨t,_,at',tj,hi⟩ := chain_lower col r base grow false (C false) a j aj (ca _) (cj _)
      (ends _) (mono _)
    have un : C true ∪ C false = T := by
      ext x
      simp only [C,mem_union,mem_filter]
      cases v x <;> simp <;> tauto
    have sub : ({a,j} : Finset (Fin m)) ⊆ C true ∩ C false := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact mem_inter.mpr ⟨ca _,ca _⟩
      rw [mem_singleton.mp hx]
      exact mem_inter.mpr ⟨cj _,cj _⟩
    have two := card_le_card sub
    rw [card_insert_of_notMem (by simpa using aj.ne),card_singleton] at two
    have both := card_union_add_card_inter (C true) (C false)
    rw [un] at both
    have upper := pair a i t j ai at' ij tj
    omega

lemma fan_dichotomy (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 5 ≤ k)
    (col : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k) → Bool)
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (col a b c = col a b d ∧ col a b d = col a c d) ∨
      (col a b c = col a b d ∧ col a c d = col b c d) ∨
      (col a b d = col a c d ∧ col a c d = col b c d)) :
    (∃ C : Finset (Fin (2^k)), k + 1 ≤ C.card ∧
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z → col x y z = true) ∨
    (∃ T : Finset (Fin (2^k)), k + 2 ≤ T.card ∧
      ∃ v : Fin (2^k) → Bool, ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        x < y → y < z → col x y z = v y) := by
  by_contra neg
  obtain ⟨r,bound,base,grow,small,pair⟩ := (rank_certificate_iff k (by omega) _ col packet).mp neg
  exact no_table h₁ h₂ k hk col r packet bound base grow small pair

-- Coordinate, packet and supporting-line arguments adapted from
-- @zarnab222-dev (the coordinate choice there credits @Genbox).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a31121cb28d35138f13a4d01a677b36524c71bc1/reductions/Erdos107.erdos_107.R1.H1.R1.lean#L34-L63 (via LTS Wiki)
private theorem planar_coordinates (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ x y : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ, Set.InjOn x (X : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ p q r, (x q - x p)*(y r - y p) - (y q - y p)*(x r - x p) =
        (q 0-p 0)*(r 1-p 1) - (q 1-p 1)*(r 0-p 0) := by
  classical
  let bad := (X ×ˢ X).image fun uv : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) =>
    (uv.2 0 - uv.1 0) / (uv.1 1 - uv.2 1)
  obtain ⟨t, ht⟩ := bad.exists_notMem
  let x : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1
  let y : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
  have hjoint (p q : EuclideanSpace ℝ (Fin 2)) (hx : x p = x q) (hy : y p = y q) : p = q := by
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 = q 1 at hy
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = q 0
      rw [hy] at hx
      exact add_right_cancel hx
    · exact hy
  refine ⟨x,y,?_,?_⟩
  case refine_2 =>
    intro p q r
    change ((q 0+t*q 1) - (p 0+t*p 1))*(r 1-p 1) -
      (q 1-p 1)*((r 0+t*r 1) - (p 0+t*p 1)) = _
    ring
  intro p hp q hq hx
  by_cases hy : y p = y q
  · exact hjoint p q hx hy
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 ≠ q 1 at hy
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    nlinarith only [hx]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a31121cb28d35138f13a4d01a677b36524c71bc1/reductions/Erdos107.erdos_107.R1.H1.R1.lean#L149-L180 (via LTS Wiki)
private theorem between_sign {u v w a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (eq : c*v=a*u+b*w) (same : 0<u ↔ 0<w) : 0<u ↔ 0<v := by
  by_cases h : 0<u
  · have hw := same.mp h
    have hv : 0<v := by
      by_contra! hv
      linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hv, mul_pos ha h, mul_pos hb hw]
    simp [h,hv]
  · have hw : w ≤ 0 := le_of_not_gt fun hw => h (same.mpr hw)
    have hv : ¬0<v := by
      intro hv
      linarith [mul_pos hc hv, mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt h),
        mul_nonpos_of_nonneg_of_nonpos hb.le hw]
    simp [h,hv]

/-- In each of the four three-element subsequences of the orientation signs, matching
outside signs force the same middle sign. -/
private theorem signotope {P : Type*} (x y : P → ℝ) (D : P → P → P → ℝ) (deq : ∀ a b c, D a b c = (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)) (a b c d : P)
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d) :
    let A := 0 < D a b c
    let B := 0 < D a b d
    let C := 0 < D a c d
    let E := 0 < D b c d
    ((A ↔ C) → (A ↔ B)) ∧ ((A ↔ E) → (A ↔ B)) ∧
      ((A ↔ E) → (A ↔ C)) ∧ ((B ↔ E) → (B ↔ C)) := by
  dsimp only
  refine ⟨between_sign (a:=x d-x a) (b:=x b-x a) (c:=x c-x a) (by linarith) (by linarith) (by linarith) ?_,
    between_sign (a:=x d-x b) (b:=x b-x a) (c:=x c-x b) (by linarith) (by linarith) (by linarith) ?_,
    between_sign (a:=x d-x c) (b:=x c-x a) (c:=x c-x b) (by linarith) (by linarith) (by linarith) ?_,
    between_sign (a:=x d-x c) (b:=x d-x a) (c:=x d-x b) (by linarith) (by linarith) (by linarith) ?_⟩
  all_goals simp only [deq]; ring


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a31121cb28d35138f13a4d01a677b36524c71bc1/reductions/Erdos107.erdos_107.R1.H1.R1.lean#L591-L595 (via LTS Wiki)
private theorem word {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (g : ((A↔C) → (A↔B)) ∧ ((A↔D) → (A↔B)) ∧ ((A↔D) → (A↔C)) ∧ ((B↔D) → (B↔C))) :
    ((decide A=decide B ∧ decide B=decide C) ∨ (decide A=decide B ∧ decide C=decide D) ∨
      (decide B=decide C ∧ decide C=decide D)) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a31121cb28d35138f13a4d01a677b36524c71bc1/reductions/Erdos107.erdos_107.R1.H1.R1.lean#L181-L240 (via LTS Wiki)
private theorem boundary_extreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E →ₗ[ℝ] ℝ) (S : Set E) (u v : E) (hne : u ≠ v) (tie : F u = F v)
    (above : ∀ t ∈ S, t ≠ u → t ≠ v → F u < F t) :
    u ∉ convexHull ℝ (S \ {u}) := by
  let T := {t : E | F u < F t ∨ t = v}
  have cv : Convex ℝ T := by
    intro p hp q hq α β hα hβ hsum
    change F u < F p ∨ p = v at hp
    change F u < F q ∨ q = v at hq
    change F u < F (α • p + β • q) ∨ α • p + β • q = v
    rcases eq_or_lt_of_le hα with he | hα'
    · have ht : β=1 := by linarith
      simpa [← he, ht] using hq
    rcases eq_or_lt_of_le hβ with he | hβ'
    · have ht : α=1 := by linarith
      simpa [← he, ht] using hp
    have iden : α*F u + β*F u = F u := by rw [← add_mul,hsum,one_mul]
    simp only [map_add,map_smul,smul_eq_mul]
    rcases hp with hp | rfl <;> rcases hq with hq | rfl
    · exact Or.inl (by linarith [mul_lt_mul_of_pos_left hp hα', mul_lt_mul_of_pos_left hq hβ'])
    · exact Or.inl (by rw [← tie]; linarith [mul_lt_mul_of_pos_left hp hα'])
    · exact Or.inl (by rw [← tie]; linarith [mul_lt_mul_of_pos_left hq hβ'])
    · exact Or.inr (by rw [← add_smul,hsum,one_smul])
  have sub : S \ {u} ⊆ T := by
    intro t ht
    by_cases h : t=v
    · exact Or.inr h
    · exact Or.inl (above t ht.1 ht.2 h)
  intro h
  exact (convexHull_min sub cv h).elim (lt_irrefl _) hne

private theorem edge_extreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E →ₗ[ℝ] ℝ) (D : E → E → E → ℝ) (deq : ∀ a b c, D a b c = (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)) (S : Set E) (u v p q : E)
    (cover : ∀ t ∈ S, t=u ∨ t=v ∨ t=p ∨ t=q) (hne : u≠v)
    (hp : D u v p ≠ 0) (hq : D u v q ≠ 0)
    (same : 0<D u v p ↔ 0<D u v q) :
    u ∉ convexHull ℝ (S \ {u}) ∧ v ∉ convexHull ℝ (S \ {v}) := by
  let L : E →ₗ[ℝ] ℝ := (x v-x u) • y - (y v-y u) • x
  have val (t : E) : L t - L u = D u v t := by simp [L,deq]; ring
  have tie : L u = L v := by have h := val v; simp [deq] at h; linarith
  have oneSide : ∃ F : E →ₗ[ℝ] ℝ, F u = F v ∧ F u < F p ∧ F u < F q := by
    by_cases pos : 0 < D u v p
    · exact ⟨L,tie,by linarith [val p],by linarith [val q, same.mp pos]⟩
    · have hn := lt_of_le_of_ne (le_of_not_gt pos) hp
      have hn' := lt_of_le_of_ne (le_of_not_gt (fun h => pos (same.mpr h))) hq
      refine ⟨-L,by simp [tie], ?_, ?_⟩
      · simp only [LinearMap.neg_apply, neg_lt_neg_iff]
        linarith [val p]
      · simp only [LinearMap.neg_apply, neg_lt_neg_iff]
        linarith [val q]
  obtain ⟨F,he,hp',hq'⟩ := oneSide
  have side (t : E) (ht : t ∈ S) (nu : t≠u) (nv : t≠v) : F u < F t := by
    rcases cover t ht with h | h | h | h
    · exact (nu h).elim
    · exact (nv h).elim
    · simpa only [h] using hp'
    · simpa only [h] using hq'
  exact ⟨boundary_extreme F S u v hne he side, boundary_extreme F S v u hne.symm he.symm
    (fun t ht nv nu => he ▸ side t ht nu nv)⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a31121cb28d35138f13a4d01a677b36524c71bc1/reductions/Erdos107.erdos_107.R1.H1.R1.lean#L241-L256 (via LTS Wiki)
/-- Two supporting lines through the first and last pairs expose all four vertices. -/
private theorem convex_of_signs (x y : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ) (D : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ) (deq : ∀ a b c, D a b c = (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)) (a b c d : (EuclideanSpace ℝ (Fin 2))) (hab : a≠b) (hcd : c≠d)
    (hA : D a b c ≠ 0) (hB : D a b d ≠ 0)
    (hC : D a c d ≠ 0) (hE : D b c d ≠ 0)
    (left : 0<D a b c ↔ 0<D a b d)
    (right : 0<D a c d ↔ 0<D b c d) :
    ∀ t ∈ ({a,b,c,d} : Set (EuclideanSpace ℝ (Fin 2))),
      t ∉ convexHull ℝ (({a,b,c,d} : Set (EuclideanSpace ℝ (Fin 2))) \ {t}) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {a,b,c,d}
  have cover (t : (EuclideanSpace ℝ (Fin 2))) (ht : t∈S) : t=a ∨ t=b ∨ t=c ∨ t=d := by simpa [S] using ht
  have ab := edge_extreme x y D deq S a b c d cover hab hA hB left
  have cyc (t : (EuclideanSpace ℝ (Fin 2))) : D c d t = D t c d := by simp only [deq]; ring
  have cd := edge_extreme x y D deq S c d a b (fun t ht => by rcases cover t ht with h|h|h|h <;> tauto)
    hcd (by rwa [cyc]) (by rwa [cyc]) (by simpa only [cyc] using right)
  intro t ht
  rcases cover t ht with rfl|rfl|rfl|rfl
  exacts [ab.1,ab.2,cd.1,cd.2]

/- Sorting by slope about a leftmost point. The projective coordinates
(u,v) = (Y/X,1/X) preserve each sign since all denominators are positive. -/
set_option maxHeartbeats 800000 in
private lemma radial_packet {m : ℕ} (X Y : Fin m → ℝ)
    (pos : ∀ i, 0 < X i)
    (inc : StrictMono (fun i => Y i / X i))
    (D : Fin m → Fin m → Fin m → ℝ)
    (deq : ∀ a b c, D a b c = (X b-X a)*(Y c-Y a) - (Y b-Y a)*(X c-X a)) :
    let col := fun a b c => decide (0 < D a b c)
    ∀ a b c d, a < b → b < c → c < d →
      (col a b c = col a b d ∧ col a b d = col a c d) ∨
      (col a b c = col a b d ∧ col a c d = col b c d) ∨
      (col a b d = col a c d ∧ col a c d = col b c d) := by
  let u (i) := Y i / X i
  let v (i) := 1 / X i
  let E (i j l) := (u j - u i)*(v l - v i) - (v j - v i)*(u l - u i)
  have change_sign (i j l) : decide (0 < D i j l) = decide (0 < E i j l) := by
    have h1 := pos i
    have h2 := pos j
    have h3 := pos l
    have e : D i j l = X i * X j * X l * E i j l := by
      rw [deq]
      dsimp [E,u,v]
      field_simp
      ring
    have hp := mul_pos (mul_pos h1 h2) h3
    apply decide_eq_decide.mpr
    rw [e,mul_pos_iff_of_pos_left hp]
  intro col a b c d ab bc cd
  simp only [col,change_sign]
  exact word (signotope u v E (fun _ _ _ => rfl) a b c d (inc ab) (inc bc) (inc cd))

set_option maxHeartbeats 1000000 in
private lemma lift_fan (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 5 ≤ k)
    (h : Fin (2^k+1) → Fin (2^k+1) → Fin (2^k+1) → Bool)
    (apex : ∀ i j : Fin (2^k), i < j → h 0 i.succ j.succ = true)
    (packet : let col := fun i j l : Fin (2^k) => h i.succ j.succ l.succ
              ∀ a b c d, a < b → b < c → c < d →
                (col a b c = col a b d ∧ col a b d = col a c d) ∨
                (col a b c = col a b d ∧ col a c d = col b c d) ∨
                (col a b d = col a c d ∧ col a c d = col b c d)) :
    ∃ T : Finset (Fin (2^k+1)), T.card = k+2 ∧
      ∃ v : Fin (2^k+1) → Bool,
        ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → h x y z = v y := by
  let col := fun i j l : Fin (2^k) => h i.succ j.succ l.succ
  rcases fan_dichotomy h₁ h₂ k hk col packet with ⟨C,sz,mc⟩ | ⟨T,sz,v,mv⟩
  · obtain ⟨U,sub,card⟩ := exists_subset_card_eq sz
    let A := insert (0 : Fin (2^k+1)) (U.image Fin.succ)
    have mem {i : Fin (2^k)} (hi : i.succ ∈ A) : i ∈ C := by
      apply sub
      simpa [A] using hi
    refine ⟨A,?_,fun _ => true,?_⟩
    · simp [A,card_image_of_injective _ (Fin.succ_injective _),card]
    intro x hx y hy z hz xy yz
    cases z using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ yz).elim
    | succ z =>
      cases y using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ xy).elim
      | succ y =>
        cases x using Fin.cases with
        | zero => exact apex y z (Fin.succ_lt_succ_iff.mp yz)
        | succ x => exact mc x (mem hx) y (mem hy) z (mem hz) (Fin.succ_lt_succ_iff.mp xy) (Fin.succ_lt_succ_iff.mp yz)
  · obtain ⟨U,sub,card⟩ := exists_subset_card_eq sz
    refine ⟨U.image Fin.succ,?_,Fin.cons false v,?_⟩
    · rw [card_image_of_injective _ (Fin.succ_injective _),card]
    intro x hx y hy z hz xy yz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    rw [Fin.cons_succ]
    exact mv _ (sub hi) _ (sub hj) _ (sub hl) (Fin.succ_lt_succ_iff.mp xy) (Fin.succ_lt_succ_iff.mp yz)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a31121cb28d35138f13a4d01a677b36524c71bc1/reductions/Erdos107.erdos_107.R1.H1.R1.lean#L333-L375 (via LTS Wiki)
-- Adapted to InConvexPosition and the exact four-subset conclusion.
set_option maxHeartbeats 700000 in
private lemma all_quadruples {N : ℕ} (p : Fin N ↪ EuclideanSpace ℝ (Fin 2))
    (T : Finset (Fin N))
    (four : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
      ∀ t ∈ ({p a,p b,p c,p d} : Set (EuclideanSpace ℝ (Fin 2))),
        t ∉ convexHull ℝ (({p a,p b,p c,p d} : Set (EuclideanSpace ℝ (Fin 2))) \ {t})) :
    ∀ Q ⊆ T.map p, Q.card = 4 → InConvexPosition Q := by
  classical
  intro Q sub hQ
  let R := T.filter (fun i => p i ∈ Q)
  have imageR : R.map p = Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (sub hx)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  have sizeR : R.card = 4 := (card_map (s := R) p).symm.trans ((congrArg card imageR).trans hQ)
  let e := R.orderEmbOfFin sizeR
  have member (i : Fin 4) : e i ∈ T := (mem_filter.mp (R.orderEmbOfFin_mem sizeR i)).1
  have corners := four _ (member 0) _ (member 1) _ (member 2) _ (member 3)
    (e.strictMono (by decide : (0 : Fin 4)<1)) (e.strictMono (by decide : (1 : Fin 4)<2))
    (e.strictMono (by decide : (2 : Fin 4)<3))
  have listR : R = {e 0,e 1,e 2,e 3} := by
    calc
      R = univ.map e.toEmbedding := (R.map_orderEmbOfFin_univ sizeR).symm
      _ = _ := by
        rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
        simp
  have points : (Q : Set (EuclideanSpace ℝ (Fin 2))) = {p (e 0),p (e 1),p (e 2),p (e 3)} := by
    rw [← imageR,listR]
    simp
  intro t ht
  rw [coe_erase,points]
  exact corners t (points ▸ (show t ∈ (Q : Set (EuclideanSpace ℝ (Fin 2))) from ht))

/- The lattice promise is unnecessary. The argument works directly for
arbitrary real coordinates in general position. -/
set_option maxHeartbeats 2400000 in
theorem planar_consequence (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 5 ≤ k)
    (Z : Finset (EuclideanSpace ℝ (Fin 2))) (gp : IsGeneralPosition Z)
    (card : Z.card = 2^k + 1) :
    ∃ J ⊆ Z, J.card = k+2 ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U := by
  classical
  obtain ⟨x,y,hx,change⟩ := planar_coordinates Z
  let D (a b c : EuclideanSpace ℝ (Fin 2)) :=
    (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)
  have nonzero (a b c) (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z)
      (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : D a b c ≠ 0 := by
    intro he
    apply gp a ha b hb c hc ab bc ac
    apply LatticeOrderType.collinear_of_orient_zero ab
    exact (change a b c).symm.trans he
  obtain ⟨o,ho,left⟩ := Z.exists_min_image x (by rw [← card_pos,card]; exact Nat.succ_pos _)
  let S := Z.erase o
  let X (a : EuclideanSpace ℝ (Fin 2)) := x a - x o
  let Y (a : EuclideanSpace ℝ (Fin 2)) := y a - y o
  let slope (a : EuclideanSpace ℝ (Fin 2)) := Y a / X a
  have positive (a) (ha : a ∈ S) : 0 < X a := by
    obtain ⟨h,ha⟩ := mem_erase.mp ha
    exact sub_pos.mpr (lt_of_le_of_ne (left a ha) (fun e => h (hx ha ho e.symm)))
  have inj : Set.InjOn slope (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a ha b hb e
    by_contra ne
    apply nonzero o a b ho (mem_erase.mp ha).2 (mem_erase.mp hb).2
      (mem_erase.mp ha).1.symm ne (mem_erase.mp hb).1.symm
    have eq := (div_eq_div_iff (positive _ ha).ne' (positive _ hb).ne').mp e
    change X a * Y b - Y a * X b = 0
    rw [sub_eq_zero,mul_comm (X a)]
    exact eq.symm
  let keys := S.image slope
  have num : keys.card = 2^k := by
    unfold keys
    rw [card_image_of_injOn inj]
    unfold S
    rw [card_erase_of_mem ho,card,Nat.add_sub_cancel]
  let key := keys.orderIsoOfFin num
  have pre (i : Fin (2^k)) : ∃ v ∈ S, slope v = (key i).val :=
    mem_image.mp (key i).property
  choose q mem rep using pre
  have inc : StrictMono (fun i => slope (q i)) := by
    intro i j ij
    dsimp only
    rw [rep,rep]
    exact key.strictMono ij
  have distinct : o ∉ Set.range q := by
    rintro ⟨i,e⟩
    exact (mem_erase.mp (mem i)).1 e
  have iq : Function.Injective q := fun i j e => inc.injective (congrArg slope e)
  let p : Fin (2^k+1) ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨Fin.cons o q,Fin.cons_injective_of_injective distinct iq⟩
  have at0 : p 0 = o := by simp [p]
  have atq (i : Fin (2^k)) : p i.succ = q i := by simp [p]
  have inside (i) : p i ∈ Z := by
    cases i using Fin.cases with
    | zero => rwa [at0]
    | succ i => rw [atq]; exact (mem_erase.mp (mem i)).2
  let col (i j l) := decide (0 < D (p i) (p j) (p l))
  have apex (i j : Fin (2^k)) (ij : i < j) : col 0 i.succ j.succ = true := by
    unfold col
    rw [at0,atq,atq]
    apply decide_eq_true
    change 0 < X (q i) * Y (q j) - Y (q i) * X (q j)
    rw [sub_pos, mul_comm (X (q i))]
    exact (div_lt_div_iff₀ (positive _ (mem i)) (positive _ (mem j))).mp (inc ij)
  have packet := radial_packet (fun i => X (q i)) (fun i => Y (q i))
    (fun i => positive _ (mem i)) inc (fun i j l => D (q i) (q j) (q l)) (by
      intro i j l
      dsimp [D,X,Y]
      ring)
  obtain ⟨T,sz,v,mid⟩ := lift_fan h₁ h₂ k hk col apex (by simpa only [col,atq] using packet)
  refine ⟨T.map p,?_,(card_map (s := T) p).trans sz,all_quadruples p T ?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact inside i
  intro a ha b hb c hc d hd ab bc cd
  have nz (i j l) (ij : i < j) (jl : j < l) : D (p i) (p j) (p l) ≠ 0 :=
    nonzero _ _ _ (inside i) (inside j) (inside l) (p.injective.ne ij.ne)
      (p.injective.ne jl.ne) (p.injective.ne (ij.trans jl).ne)
  apply convex_of_signs x y D (fun _ _ _ => rfl) _ _ _ _ (p.injective.ne ab.ne)
    (p.injective.ne cd.ne) (nz _ _ _ ab bc) (nz _ _ _ ab (bc.trans cd))
    (nz _ _ _ (ab.trans bc) cd) (nz _ _ _ bc cd)
  · exact decide_eq_decide.mp
      ((mid a ha b hb c hc ab bc).trans (mid a ha b hb d hd ab (bc.trans cd)).symm)
  · exact decide_eq_decide.mp
      ((mid a ha c hc d hd (ab.trans bc) cd).trans (mid b hb c hc d hd bc cd).symm)

theorem main : H1 → H2 → OMA.R_opg_erdos_szekeres_conjecture_R3.H2 := by
  intro h₁ h₂ n hn Z gp _ card
  have h := planar_consequence h₁ h₂ (n-2) (by omega) Z gp card
  rwa [Nat.sub_add_cancel (show 2 ≤ n by omega)] at h

end OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R1
