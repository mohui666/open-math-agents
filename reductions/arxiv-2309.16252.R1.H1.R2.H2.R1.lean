import OMAReductions.R_arxiv_2309_16252_R1_H1_R2

-- Reduction arxiv-2309.16252.R1.H1.R2.H2.R1 of step arxiv-2309.16252.R1.H1.R2.H2
-- Credit: @mohui666

/-!
# A relative derived series test for Nikolov's conjecture

Take the intersection R of the kernels of all marked perfect simple
quotients of order at most l. From R iterate D ↦ [D,D] D^(l!) exactly
l times. Seek substitutions whose images generate modulo R and whose
relators land in the final layer. For each fixed d we ask for a common
rank n and a uniform upper bound on the reduced lengths of the words.
Even the words themselves may vary with l.

For one quotient Q, power |Q| already works. In a Frattini extension
with kernel K the floor of log₂ |K| layers suffice. Theorems word_test_iff
and diagonal_iff establish both directions for each fixed word system.

H1 is a consequence of Nikolov and Segal (arXiv:1102.3037, Theorem 1.1).
Take their K = G₀. Then Q = G/K is semisimple since G is perfect and
Q is semisimple-by-solvable. Lift d generators of Q inside the given
supplement. The theorem gives O(d³) conjugates per element. Each
lies in a conjugate of the supplement, so O(d⁴) conjugates suffice.
This literature input is a hypothesis here.

Theorem necessary proves H2 from the original conjecture without H1.
Theorem universal_iff gives the equivalence under H1. The unresolved
question is the uniform length bound. See Nikolov, arXiv:2309.16252,
and Pagano and Shusterman, arXiv:2609.30200, Remark 7.14.
-/

namespace OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1

open Subgroup Function

/-- A semisimple quotient over which all supplements generate in boundedly
many conjugates. The simple quotients separate points of Q. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ b : ℕ,
    ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
      (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : G →* Q), Surjective π ∧
        (∀ y : Q, y ≠ 1 → ∃ (S : Type) (_ : Group S) (_ : Finite S)
          (_ : IsSimpleGroup S) (r : Q →* S), Surjective r ∧ r y ≠ 1) ∧
        ∀ U : Subgroup G, U.map π = ⊤ →
          ∃ c : Fin b → G, (⨆ j, U.map (MulAut.conj (c j)).toMonoidHom) = ⊤

/-- Uniform boundedness of shortest word lengths. The words and the
substitution may both vary with the cutoff l. Theorem finite_feasible
shows that each individual test has witnesses when n ≥ d. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ n ≥ d, ∃ M : ℕ, ∀ l : ℕ,
    ∃ w : Fin n → commutator (FreeGroup (Fin n)), (∀ i, (w i).val.toWord.length ≤ M) ∧
      (let R := sInf {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
         (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
           commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}
       ∃ t : FreeGroup (Fin n) →* FreeGroup (Fin d), t.range ⊔ R = ⊤ ∧
         ∀ i, t (FreeGroup.of i * (w i).val⁻¹) ∈
           (fun D : Subgroup (FreeGroup (Fin d)) =>
             ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ l.factorial) '' (D : Set _)))^[l] R)

variable {G Q E : Type} [Group G] [Group Q] [Group E]

/-- A prime in a Frattini kernel cannot disappear in the quotient. -/
lemma prime_below [Finite E] (π : E →* Q) (hπ : Surjective π)
    (hΦ : π.ker ≤ frattini E) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card π.ker) : p ∣ Nat.card Q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent (frattini E) := frattini_nilpotent
  let P : Sylow p (frattini E) := Classical.arbitrary _
  let K : Subgroup (frattini E) := P
  have : K.Characteristic := P.characteristic_of_normal inferInstance
  by_contra h
  have hi : ¬ p ∣ (frattini E).index := by
    intro hx
    apply h
    have hy := hx.trans (index_dvd_of_le hΦ)
    rwa [index_ker, MonoidHom.range_eq_top.mpr hπ, card_top] at hy
  have hc : Nat.Coprime (Nat.card (K.map (frattini E).subtype))
      (K.map (frattini E).subtype).index := by
    rw [card_map_of_injective (frattini E).subtype_injective, index_map_subtype,
      Nat.coprime_mul_iff_right]
    refine ⟨P.card_coprime_index, ?_⟩
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp P.2
    change Nat.Coprime (Nat.card P) _
    rw [hj]
    exact (hp.coprime_pow_of_not_dvd hi).symm
  obtain ⟨V,hV⟩ := exists_left_complement'_of_coprime hc
  have he : V = ⊤ :=
    frattini_nongenerating (top_unique (hV.sup_eq_top.ge.trans
      (sup_le_sup_left (map_subtype_le K) V)))
  have hz : K.map (frattini E).subtype = ⊥ := by
    simpa only [he, top_inf_eq] using hV.disjoint.eq_bot
  exact P.ne_bot_of_dvd_card (hd.trans (card_dvd_of_le hΦ))
    ((K.map_eq_bot_iff_of_injective (frattini E).subtype_injective).mp hz)

/-- Taking commutators and powers commutes with an arbitrary image. -/
lemma layer_map (f : G →* E) (D : Subgroup G) (m : ℕ) :
    (⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ m) '' (D : Set G))).map f =
      ⁅D.map f,D.map f⁆ ⊔ Subgroup.closure ((fun x => x ^ m) '' (D.map f : Set E)) := by
  rw [Subgroup.map_sup, Subgroup.map_commutator, MonoidHom.map_closure, coe_map,
    Set.image_image, Set.image_image]
  simp only [map_pow]

/-- On a nontrivial finite solvable group, a power divisible by every
prime of the group gives a proper layer. Test in the abelianization. -/
lemma top_layer_ne [Finite G] [Nontrivial G] [Group.IsSolvable G] {m : ℕ}
    (hm : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∣ m) :
    ⁅(⊤ : Subgroup G),⊤⁆ ⊔ Subgroup.closure ((fun x => x ^ m) '' (↑(⊤ : Subgroup G) : Set G)) ≠ ⊤ := by
  let a : G →* Abelianization G := Abelianization.of
  have ha : Surjective a := QuotientGroup.mk'_surjective (commutator G)
  have : Finite (Abelianization G) := Finite.of_surjective a ha
  have hn : Nat.card (Abelianization G) ≠ 1 := by
    intro he
    have := (Nat.card_eq_one_iff_unique.mp he).1
    apply (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
    rw [← Abelianization.ker_of]
    exact top_unique fun _ _ => MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  obtain ⟨p,hp,hpG⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hpG
  let u : Abelianization G →* Abelianization G := powMonoidHom m
  intro he
  have hall : (⊤ : Subgroup G) ≤ u.range.comap a := by
    rw [← he]
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · intro z hz
      have hz' : a z = 1 := MonoidHom.mem_ker.mp (show z ∈ a.ker by
        rw [show a.ker = commutator G from Abelianization.ker_of G]
        exact hz)
      exact show a z ∈ u.range from hz'.symm ▸ u.range.one_mem
    · rintro z ⟨y,_,rfl⟩
      exact ⟨a y, (map_pow a y m).symm⟩
  have hu : Surjective u := by
    intro y
    obtain ⟨z,rfl⟩ := ha y
    exact hall (mem_top z)
  have hxm : x ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (hx.symm ▸ hm p hp (hpG.trans (card_dvd_of_surjective a ha)))
  have hx1 : x = 1 := (Finite.injective_iff_surjective.mpr hu) (hxm.trans (map_one u).symm)
  exact hp.ne_one (hx.symm.trans (by rw [hx1, orderOf_one]))

lemma layer_le (D : Subgroup G) (m : ℕ) :
    ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ m) '' (D : Set G)) ≤ D := by
  refine sup_le (commutator_le_self D) ((Subgroup.closure_le _).mpr ?_)
  rintro z ⟨x,hx,rfl⟩
  exact D.pow_mem hx m

lemma layer_lt [Finite E] (π : E →* Q) (hπ : Surjective π)
    (hΦ : π.ker ≤ frattini E) (D : Subgroup E) (hd : D ≤ π.ker) (hne : D ≠ ⊥) :
    ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ Nat.card Q) '' (D : Set E)) < D := by
  have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr hne
  have : Group.IsNilpotent (frattini E) := frattini_nilpotent
  have : Group.IsSolvable D :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective (hd.trans hΦ))
  refine lt_of_le_of_ne (layer_le _ _) ?_
  intro he
  apply top_layer_ne (G := D) (m := Nat.card Q) (fun p hp hpd =>
    prime_below π hπ hΦ hp (hpd.trans (card_dvd_of_le hd)))
  apply Subgroup.map_subtype_inj.mp
  rw [layer_map, ← MonoidHom.range_eq_map, range_subtype, he]

/-- Every strict subgroup drop at least halves the order. -/
lemma double_le [Finite E] {D B : Subgroup E} (h : D < B) :
    2 * Nat.card D ≤ Nat.card B := by
  obtain ⟨r,hr⟩ := card_dvd_of_le h.le
  have h2 : 2 ≤ r := by
    by_contra! hn
    apply h.ne
    apply eq_of_le_of_card_ge h.le
    rw [hr]
    simpa only [mul_one] using Nat.mul_le_mul_left (Nat.card D) (Nat.le_of_lt_succ hn)
  rw [hr, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

/-- The relative layer at the floor of log₂ of the kernel order is
invisible in a finite Frattini extension, even for a nonabelian kernel. -/
lemma kill_layer [Finite E] (π : E →* Q) (hπ : Surjective π)
    (hΦ : π.ker ≤ frattini E) (f : G →* E) :
    (fun D : Subgroup G =>
      ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ Nat.card Q) '' (D : Set G)))^[Nat.log 2 (Nat.card π.ker)]
      (π.comp f).ker ≤ f.ker := by
  let L (D : Subgroup G) :=
    ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ Nat.card Q) '' (D : Set G))
  let V (i : ℕ) := (L^[i] (π.comp f).ker).map f
  have step (i : ℕ) : V (i+1) =
      ⁅V i,V i⁆ ⊔ Subgroup.closure ((fun x => x ^ Nat.card Q) '' (V i : Set E)) := by
    unfold V
    rw [iterate_succ_apply']
    exact layer_map f _ _
  have inside (i : ℕ) : V i ≤ π.ker := by
    induction i with
    | zero => exact map_le_iff_le_comap.mpr le_rfl
    | succ i ih => rw [step]; exact (layer_le _ _).trans ih
  have bound (i : ℕ) (hn : V i ≠ ⊥) :
      2 ^ i * Nat.card (V i) ≤ Nat.card π.ker := by
    induction i with
    | zero => simpa only [pow_zero, one_mul] using Subgroup.card_le_of_le (inside 0)
    | succ i ih =>
      have hprev : V i ≠ ⊥ := by
        intro he
        apply hn
        apply bot_unique
        rw [step]
        exact (layer_le _ _).trans he.le
      have hlt : V (i+1) < V i := by
        rw [step]
        exact layer_lt π hπ hΦ _ (inside i) hprev
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (double_le hlt)).trans (ih hprev)
  let k := Nat.log 2 (Nat.card π.ker)
  apply (Subgroup.map_eq_bot_iff _).mp
  change V k = ⊥
  by_contra hn
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card π.ker)).not_ge
  rw [pow_succ]
  exact (Nat.mul_le_mul_left (2 ^ k) ((V k).one_lt_card_iff_ne_bot.mpr hn)).trans (bound k hn)

/-- Choose a minimal subgroup with full image. Its kernel consists of
nongenerators. The argument does not need perfection. -/
lemma minimal_supplement [Finite G] (π : G →* Q) (hπ : Surjective π) :
    ∃ U : Subgroup G, U.map π = ⊤ ∧ Surjective (π.comp U.subtype) ∧
      (π.comp U.subtype).ker ≤ frattini U := by
  let A : Set (Subgroup G) := {U | U.map π = ⊤}
  obtain ⟨U,hU,hmin⟩ := A.toFinite.exists_minimal ⟨⊤, map_top_of_surjective π hπ⟩
  change U.map π = ⊤ at hU
  let r := π.comp U.subtype
  have hr : r.range = ⊤ := by rw [MonoidHom.range_comp, range_subtype, hU]
  have full (V : Subgroup U) (hv : V.map r = ⊤) : V = ⊤ := by
    have hm : V.map U.subtype ∈ A := by
      change (V.map U.subtype).map π = ⊤
      rw [Subgroup.map_map]
      exact hv
    apply Subgroup.map_subtype_inj.mp
    rw [← MonoidHom.range_eq_map, range_subtype]
    exact le_antisymm (map_subtype_le V) (hmin hm (map_subtype_le V))
  refine ⟨U,hU,MonoidHom.range_eq_top.mp hr,?_⟩
  change r.ker ≤ frattini U
  simp only [frattini, Order.radical, le_iInf_iff]
  intro M hM
  by_contra hn
  have hs : M ⊔ r.ker = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_left (fun e => hn (le_sup_right.trans e.ge)))
  exact hM.1 (full M ((map_eq_range_iff.mpr (codisjoint_iff.mpr hs)).trans hr))

/-- Every substitution solving the congruences at sufficient depth
gives an actual generating solution upstairs. -/
lemma solve_extension [Finite E] {I : Type} {n : ℕ}
    (π : E →* Q) (hπ : Surjective π) (hΦ : π.ker ≤ frattini E)
    (q : FreeGroup I →* Q) (w : Fin n → commutator (FreeGroup (Fin n)))
    (test : ∀ k : ℕ, ∃ t : FreeGroup (Fin n) →* FreeGroup I, Surjective (q.comp t) ∧
      ∀ i, t (FreeGroup.of i * (w i).val⁻¹) ∈
        (fun D : Subgroup (FreeGroup I) =>
          ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ Nat.card Q) '' (D : Set _)))^[k] q.ker) :
    ∃ f : FreeGroup (Fin n) →* E, Surjective f ∧ ∀ i, f (FreeGroup.of i) = f (w i).val := by
  choose a ha using fun j : I => hπ (q (FreeGroup.of j))
  let g := FreeGroup.lift a
  have hg : π.comp g = q := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply, show g (FreeGroup.of j) = a j from FreeGroup.lift_apply_of, ha]
  have hk := kill_layer π hπ hΦ g
  rw [hg] at hk
  obtain ⟨t,ht,hw⟩ := test (Nat.log 2 (Nat.card π.ker))
  let f := g.comp t
  have hfull : f.range.map π = ⊤ := by
    rw [← MonoidHom.range_comp]
    apply MonoidHom.range_eq_top.mpr
    change Surjective ((π.comp g).comp t)
    rwa [hg]
  refine ⟨f, MonoidHom.range_eq_top.mp ?_, ?_⟩
  · apply frattini_nongenerating
    exact top_unique ((show f.range ⊔ π.ker = ⊤ by
      rw [← comap_map_eq, hfull, comap_top]).ge.trans (sup_le_sup_left hΦ _))
  · intro i
    have hz : f (FreeGroup.of i * (w i).val⁻¹) = 1 := MonoidHom.mem_ker.mp (hk (hw i))
    rwa [map_mul, map_inv, mul_inv_eq_one] at hz

/-- The abelianization modulo powers of positive exponent is finite
for a finitely generated group. -/
lemma top_layer_index [Group.FG G] {m : ℕ} (hm : m ≠ 0) :
    (⁅(⊤ : Subgroup G),⊤⁆ ⊔
      Subgroup.closure ((fun x => x ^ m) '' (↑(⊤ : Subgroup G) : Set G))).FiniteIndex := by
  let a : G →* Abelianization G := Abelianization.of
  have ha : Surjective a := QuotientGroup.mk'_surjective (commutator G)
  have : Group.FG (Abelianization G) := Group.fg_of_surjective ha
  let B := (powMonoidHom (α := Abelianization G) m).range
  have hb : B.FiniteIndex := finiteIndex_range_powMonoidHom_of_fg _ hm
  have : (B.comap a).FiniteIndex := by
    rw [finiteIndex_iff, index_comap_of_surjective _ ha]
    exact hb.index_ne_zero
  apply finiteIndex_of_le (H := B.comap a)
  intro x hx
  obtain ⟨y,hy⟩ := show a x ∈ B from hx
  obtain ⟨z,rfl⟩ := ha y
  have hz : x * (z ^ m)⁻¹ ∈ commutator G := by
    rw [← Abelianization.ker_of]
    change a _ = 1
    rw [map_mul, map_inv, map_pow, mul_inv_eq_one]
    exact hy.symm
  have hw : z ^ m ∈ Subgroup.closure ((fun v => v ^ m) '' (↑(⊤ : Subgroup G) : Set G)) :=
    Subgroup.subset_closure ⟨z, mem_top z, rfl⟩
  exact (inv_mul_cancel_right x (z ^ m)) ▸ mul_mem
    (mem_sup_left (show x * (z ^ m)⁻¹ ∈ ⁅(⊤ : Subgroup G),⊤⁆ from hz)) (mem_sup_right hw)

/-- Every stage is a finite-index normal subgroup, so each test takes
place in a finite quotient of the free group. -/
lemma finite_stages [Group.FG G] [Finite Q] (q : G →* Q) {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    let D := (fun D : Subgroup G =>
      ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ m) '' (D : Set G)))^[k] q.ker
    D ≤ q.ker ∧ D.FiniteIndex ∧ D.Normal := by
  let L (D : Subgroup G) :=
    ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ m) '' (D : Set G))
  induction k with
  | zero => exact ⟨le_rfl, finiteIndex_ker q, q.normal_ker⟩
  | succ k ih =>
    let D := L^[k] q.ker
    obtain ⟨hle,hf,hn⟩ := ih
    change L^[k+1] q.ker ≤ q.ker ∧ (L^[k+1] q.ker).FiniteIndex ∧ (L^[k+1] q.ker).Normal
    rw [iterate_succ_apply']
    refine ⟨(layer_le D _).trans hle, ?_, ?_⟩
    · have : D.FiniteIndex := hf
      have he := layer_map D.subtype ⊤ m
      rw [← MonoidHom.range_eq_map, range_subtype] at he
      change (L D).FiniteIndex
      unfold L
      rw [← he, finiteIndex_iff, index_map_subtype]
      exact mul_ne_zero (top_layer_index (G := D) hm).index_ne_zero hf.index_ne_zero
    · apply normalizer_eq_top_iff.mp
      apply top_unique
      intro g hg
      have hc := (mem_normalizer_iff_map_conj_eq (H := D) (g := g)).mp
        ((normalizer_eq_top_iff.mpr hn).ge hg)
      apply mem_normalizer_iff_map_conj_eq.mpr
      exact (layer_map (MulAut.conj g).toMonoidHom D m).trans (congrArg L hc)

/-- Use a minimal supplement in a finite quotient of the marked free
group. This implication works at every positive exponent. -/
lemma test_of_extensions [Finite Q] {I : Type} [Finite I] {n : ℕ}
    (q : FreeGroup I →* Q) (hq : Surjective q)
    (P : (Fin n → commutator (FreeGroup (Fin n))) → Prop)
    (h : ∀ (B : Type) [Group B] [Finite B] (π : B →* Q), Surjective π → π.ker ≤ frattini B →
      ∃ w, P w ∧ ∃ f : FreeGroup (Fin n) →* B, Surjective f ∧ ∀ i, f (FreeGroup.of i) = f (w i).val)
    {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    ∃ w, P w ∧ ∃ t : FreeGroup (Fin n) →* FreeGroup I, Surjective (q.comp t) ∧
      ∀ i, t (FreeGroup.of i * (w i).val⁻¹) ∈
        (fun D : Subgroup (FreeGroup I) =>
          ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ m) '' (D : Set _)))^[k] q.ker := by
  let D := (fun D : Subgroup (FreeGroup I) =>
    ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ m) '' (D : Set _)))^[k] q.ker
  obtain ⟨hle,hf,hn⟩ := finite_stages q hm k
  have : D.Normal := hn
  have : D.FiniteIndex := hf
  let p := QuotientGroup.mk' D
  let r := QuotientGroup.lift D q hle
  have hr : Surjective r := by
    intro x
    obtain ⟨y,rfl⟩ := hq x
    exact ⟨p y,rfl⟩
  obtain ⟨U,_,hrU,hΦ⟩ := minimal_supplement r hr
  obtain ⟨w,hw,g,hg,he⟩ := h U (r.comp U.subtype) hrU hΦ
  let f := U.subtype.comp g
  choose y hy using fun i => QuotientGroup.mk'_surjective D (f (FreeGroup.of i))
  let t := FreeGroup.lift y
  have hpt : p.comp t = f := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, show t (FreeGroup.of i) = y i from FreeGroup.lift_apply_of]
    exact hy i
  refine ⟨w,hw,t,?_,?_⟩
  · change Surjective (r.comp (p.comp t))
    rw [hpt]
    exact hrU.comp hg
  · intro i
    change t _ ∈ D
    rw [← QuotientGroup.ker_mk' D, MonoidHom.mem_ker]
    change (p.comp t) _ = 1
    rw [hpt, map_mul, map_inv, mul_inv_eq_one]
    exact congrArg U.subtype (he i)

/-- For fixed words and a fixed finite marking, the test is equivalent
to solving those very words in every finite Frattini extension. There
is no requirement of compatible solutions, or of prescribed lifts. -/
theorem word_test_iff [Finite Q] {I : Type} [Finite I] {n : ℕ}
    (q : FreeGroup I →* Q) (hq : Surjective q) (w : Fin n → commutator (FreeGroup (Fin n))) :
    (∀ k : ℕ, ∃ t : FreeGroup (Fin n) →* FreeGroup I, Surjective (q.comp t) ∧
      ∀ i, t (FreeGroup.of i * (w i).val⁻¹) ∈
        (fun D : Subgroup (FreeGroup I) =>
          ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ Nat.card Q) '' (D : Set _)))^[k] q.ker) ↔
    (∀ (B : Type) [Group B] [Finite B] (π : B →* Q), Surjective π → π.ker ≤ frattini B →
      ∃ f : FreeGroup (Fin n) →* B, Surjective f ∧ ∀ i, f (FreeGroup.of i) = f (w i).val) := by
  constructor
  · intro ht B _ _ π hπ hΦ
    exact solve_extension π hπ hΦ q w ht
  · intro h k
    obtain ⟨_,rfl,t,ht,hw⟩ := test_of_extensions (m := Nat.card Q) q hq (· = w)
      (fun B _ _ π hπ hΦ => ⟨w,rfl,h B π hπ hΦ⟩) Nat.card_pos.ne' k
    exact ⟨t,ht,hw⟩

/-- Rename a system onto b disjoint blocks of n generators. Only b and
the original words enter the resulting list. -/
lemma word_blocks (b n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))) :
    ∃ v : Fin (b*n) → commutator (FreeGroup (Fin (b*n))),
      ∀ (G : Type) [Group G] (F : Fin b → FreeGroup (Fin n) →* G),
        (⨆ j, (F j).range) = ⊤ →
        (∀ j i, F j (FreeGroup.of i) = F j (w i).val) →
        ∃ f : FreeGroup (Fin (b*n)) →* G, Surjective f ∧
          ∀ k, f (FreeGroup.of k) = f (v k).val := by
  let e : Fin b × Fin n ≃ Fin (b*n) := finProdFinEquiv
  let J (j : Fin b) : FreeGroup (Fin n) →* FreeGroup (Fin (b*n)) :=
    FreeGroup.lift fun i => FreeGroup.of (e (j,i))
  have hj (j : Fin b) : (commutator _).map (J j) ≤ commutator _ := by
    rw [map_commutator_eq, _root_.commutator_def]
    exact commutator_mono le_top le_top
  let v (k : Fin (b*n)) : commutator (FreeGroup (Fin (b*n))) :=
    ⟨J (e.symm k).1 (w (e.symm k).2).val,
      hj _ (mem_map_of_mem _ (w (e.symm k).2).property)⟩
  refine ⟨v,?_⟩
  intro B _ F span hw
  let f : FreeGroup (Fin (b*n)) →* B :=
    FreeGroup.lift fun k => F (e.symm k).1 (FreeGroup.of (e.symm k).2)
  have hfj (j : Fin b) : f.comp (J j) = F j := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, J, FreeGroup.lift_apply_of, f, Equiv.symm_apply_apply]
  refine ⟨f, MonoidHom.range_eq_top.mp (top_unique ?_), ?_⟩
  · rw [← span]
    refine iSup_le fun j => ?_
    rw [← hfj j, MonoidHom.range_comp]
    exact map_le_range _ _
  · intro k
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective k
    have hv : (v (e (j,i))).val = J j (w i).val := by simp only [v, Equiv.symm_apply_apply]
    rw [hv]
    change (f.comp (J j)) (FreeGroup.of i) = (f.comp (J j)) (w i).val
    rw [hfj, hw]

lemma perfect_quotient (π : G →* Q) (hπ : Surjective π) (hG : commutator G = ⊤) :
    commutator Q = ⊤ := by
  have he := map_commutator_eq G π
  rw [hG, map_top_of_surjective π hπ, MonoidHom.range_eq_top.mpr hπ] at he
  exact he.symm

/-- All marked quotients of bounded order can be detected in one
symmetric group using the regular representations. -/
lemma finite_kernels {d : ℕ} (l : ℕ) :
    {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
      (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
        commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}.Finite := by
  classical
  let a (u : Fin d → Equiv.Perm (Fin l)) := (FreeGroup.lift u).ker
  apply (Set.finite_range a).subset
  rintro N ⟨S,_,_,_,r,_,hs,_,rfl⟩
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (α := S) (β := Fin l)
    (by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hs)
  let j := (Equiv.Perm.viaEmbeddingHom i).comp (MulAction.toPermHom S S)
  have hj : Injective j :=
    (Equiv.Perm.viaEmbeddingHom_injective i).comp MulAction.toPerm_injective
  let f := j.comp r
  refine ⟨fun x => f (FreeGroup.of x), ?_⟩
  have e : FreeGroup.lift (fun x => f (FreeGroup.of x)) = f :=
    FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
  unfold a
  rw [e]
  exact MonoidHom.ker_comp_of_injective r j hj

/-- Intersecting kernels of maps onto perfect simple groups preserves
perfection of the quotient. The image of the previous intersection
in one more factor is either trivial or that whole factor. -/
lemma simple_intersection (A : Set (Subgroup G)) (ha : A.Finite)
    (hs : ∀ N ∈ A, ∃ (S : Type) (_ : Group S) (_ : Finite S)
      (_ : IsSimpleGroup S) (r : G →* S), commutator S = ⊤ ∧ Surjective r ∧ r.ker = N) :
    (sInf A).Normal ∧ (sInf A).FiniteIndex ∧ commutator G ⊔ sInf A = ⊤ := by
  induction A, ha using Set.Finite.induction_on with
  | empty => simp only [sInf_empty, sup_top_eq, and_true]; exact ⟨inferInstance, inferInstance⟩
  | @insert N A _ _ ih =>
    obtain ⟨hn,hf,hc⟩ := ih (fun M hm => hs M (Set.mem_insert_of_mem _ hm))
    obtain ⟨S,_,_,_,r,hr,hsur,rfl⟩ := hs N (Set.mem_insert _ _)
    rw [sInf_insert]
    refine ⟨inferInstance, inferInstance, top_unique ?_⟩
    rw [← hc]
    refine sup_le le_sup_left ?_
    rcases (hn.map r hsur).eq_bot_or_eq_top with h | h
    · exact (le_inf ((Subgroup.map_eq_bot_iff _).mp h) le_rfl).trans le_sup_right
    · have he : ⁅sInf A,sInf A⁆.map r = ⊤ := by
        rw [map_commutator,h]
        exact hr
      intro x hx
      obtain ⟨y,hy,hyx⟩ := (show r x ∈ ⁅sInf A,sInf A⁆.map r by rw [he]; exact mem_top _)
      have hz : y⁻¹ * x ∈ r.ker ⊓ sInf A := by
        refine mem_inf.mpr ⟨MonoidHom.mem_ker.mpr ?_,
          (sInf A).mul_mem ((sInf A).inv_mem (commutator_le_self _ hy)) hx⟩
        rw [map_mul, map_inv, hyx, inv_mul_cancel]
      have hy' : y ∈ commutator G := commutator_mono le_top le_top hy
      exact (mul_inv_cancel_left y x) ▸ mul_mem (mem_sup_left hy') (mem_sup_right hz)

/-- A bounded list of simple quotients gives one finite perfect base,
and all its points are separated by the original projections. -/
lemma simple_base (A : Set (Subgroup G)) (ha : A.Finite)
    (hs : ∀ N ∈ A, ∃ (S : Type) (_ : Group S) (_ : Finite S)
      (_ : IsSimpleGroup S) (r : G →* S), commutator S = ⊤ ∧ Surjective r ∧ r.ker = N) :
    ∃ (B : Type) (_ : Group B) (_ : Finite B) (q : G →* B), q.ker = sInf A ∧
      Surjective q ∧ commutator B = ⊤ ∧
        ∀ y : B, y ≠ 1 → ∃ (S : Type) (_ : Group S) (_ : Finite S)
          (_ : IsSimpleGroup S) (r : B →* S), Surjective r ∧ r y ≠ 1 := by
  obtain ⟨hn,hf,hc⟩ := simple_intersection A ha hs
  let q := QuotientGroup.mk' (sInf A)
  have hq := QuotientGroup.mk'_surjective (sInf A)
  refine ⟨G ⧸ sInf A, inferInstance, inferInstance, q, QuotientGroup.ker_mk' _, hq, ?_, ?_⟩
  · have he := map_commutator_eq G q
    rw [MonoidHom.range_eq_top.mpr hq] at he
    change ⁅(⊤ : Subgroup (G ⧸ sInf A)),⊤⁆ = ⊤
    rw [← he, ← (MonoidHom.range_eq_top.mpr hq : q.range = ⊤)]
    apply map_eq_range_iff.mpr
    rw [codisjoint_iff]
    exact (show q.ker = sInf A from QuotientGroup.ker_mk' _).symm ▸ hc
  · intro y hy
    obtain ⟨x,rfl⟩ := hq y
    have hx : x ∉ sInf A := by
      rw [← QuotientGroup.ker_mk' (sInf A), MonoidHom.mem_ker]
      exact hy
    rw [mem_sInf] at hx
    push Not at hx
    obtain ⟨N,hN,hx⟩ := hx
    obtain ⟨S,gS,fS,iS,r,_,hr,rfl⟩ := hs N hN
    let p := QuotientGroup.lift (sInf A) r (sInf_le hN)
    refine ⟨S,gS,fS,iS,p,?_,hx⟩
    intro z
    obtain ⟨w,rfl⟩ := hr z
    exact ⟨q w,rfl⟩

/-- Passing to a smaller initial kernel, a multiple exponent and a
greater depth can only shrink a layer. -/
lemma filter_mono {A B : Subgroup G} {m n k l : ℕ} (h : A ≤ B) (hm : m ∣ n) (hk : k ≤ l) :
    (fun D : Subgroup G =>
      ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ n) '' (D : Set G)))^[l] A ≤
    (fun D : Subgroup G =>
      ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ m) '' (D : Set G)))^[k] B := by
  let L (u : ℕ) (D : Subgroup G) :=
    ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ u) '' (D : Set G))
  have hdec : Antitone fun j : ℕ => (L n)^[j] A := by
    apply antitone_nat_of_succ_le
    intro j
    rw [iterate_succ_apply']
    exact layer_le _ _
  refine (hdec hk).trans ?_
  have step (C D : Subgroup G) (hh : C ≤ D) : L n C ≤ L m D := by
    refine sup_le_sup (commutator_mono hh hh) ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨r,hr⟩ := hm
    change x ^ n ∈ Subgroup.closure ((fun y => y ^ m) '' (D : Set G))
    rw [hr,pow_mul]
    exact (Subgroup.closure ((fun y => y ^ m) '' (D : Set G))).pow_mem
      (Subgroup.subset_closure ⟨x,hh hx,rfl⟩) r
  clear hk
  change (L n)^[k] A ≤ (L m)^[k] B
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact step _ _ ih

/-- A marking by at most d elements can be padded with identities. -/
lemma marking {d : ℕ} (gen : ∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) :
    ∃ q : FreeGroup (Fin d) →* G, Surjective q := by
  classical
  obtain ⟨s,hs,hgen⟩ := gen
  let i : (↥s) ↪ Fin d := s.equivFin.toEmbedding.trans (Fin.castLEEmb hs)
  let a := Function.extend i (fun x => x.val) (fun _ => (1 : G))
  let q := FreeGroup.lift a
  refine ⟨q, MonoidHom.range_eq_top.mp (top_unique ?_)⟩
  rw [← hgen]
  refine (Subgroup.closure_le _).mpr fun x hx => ?_
  let y : (↥s) := ⟨x,hx⟩
  refine ⟨FreeGroup.of (i y), ?_⟩
  rw [show q (FreeGroup.of (i y)) = a (i y) from FreeGroup.lift_apply_of]
  exact i.injective.extend_apply _ _ y

/-- At any cutoff one finite Frattini extension suffices to find
a tuple satisfying the prescribed word predicate P. -/
lemma cutoff_of_covers {n : ℕ} (d k : ℕ)
    (P : (Fin n → commutator (FreeGroup (Fin n))) → Prop)
    (covers : ∀ (B : Type) [Group B] [Finite B], commutator B = ⊤ →
      (∀ y : B, y ≠ 1 → ∃ (S : Type) (_ : Group S) (_ : Finite S)
        (_ : IsSimpleGroup S) (r : B →* S), Surjective r ∧ r y ≠ 1) →
      ∀ q : FreeGroup (Fin d) →* B, Surjective q →
      ∀ (C : Type) [Group C] [Finite C] (π : C →* B), Surjective π → π.ker ≤ frattini C →
        ∃ w, P w ∧ ∃ f : FreeGroup (Fin n) →* C, Surjective f ∧ ∀ i, f (FreeGroup.of i) = f (w i).val) :
    ∃ w, P w ∧
      (let R := sInf {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
         (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
           commutator S = ⊤ ∧ Nat.card S ≤ k ∧ Surjective r ∧ r.ker = N}
       ∃ t : FreeGroup (Fin n) →* FreeGroup (Fin d), t.range ⊔ R = ⊤ ∧
         ∀ i, t (FreeGroup.of i * (w i).val⁻¹) ∈
           (fun D : Subgroup (FreeGroup (Fin d)) =>
             ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ k.factorial) '' (D : Set _)))^[k] R) := by
  let A (l : ℕ) := {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
    (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
      commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}
  have hs : ∀ N ∈ A k, ∃ (S : Type) (_ : Group S) (_ : Finite S)
      (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
        commutator S = ⊤ ∧ Surjective r ∧ r.ker = N := by
    rintro N ⟨S,gS,fS,iS,r,hr,_,hs,hker⟩
    exact ⟨S,gS,fS,iS,r,hr,hs,hker⟩
  obtain ⟨B,gB,fB,q,e,hq,hB,sep⟩ := simple_base (A k) (finite_kernels k) hs
  obtain ⟨w,hwP,t,ht,hw⟩ := test_of_extensions q hq P (covers B hB sep q hq)
    (Nat.factorial_ne_zero k) k
  refine ⟨w,hwP,t,?_,?_⟩
  · have he := MonoidHom.range_eq_top.mpr ht
    rw [MonoidHom.range_comp, ← (MonoidHom.range_eq_top.mpr hq : q.range = ⊤),
      map_eq_range_iff, codisjoint_iff, e] at he
    exact he
  · rw [e] at hw
    exact hw

/-- At fixed rank and for fixed words, an unbounded set of successful
cutoffs tests all finite Frattini covers of all finite perfect bases
separated by simple quotients. Conversely these covers give success
at every cutoff. -/
theorem diagonal_iff {d n : ℕ} (w : Fin n → commutator (FreeGroup (Fin n))) :
    (∀ k : ℕ, ∃ l ≥ k,
      let R := sInf {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
        (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
          commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}
      ∃ t : FreeGroup (Fin n) →* FreeGroup (Fin d), t.range ⊔ R = ⊤ ∧
        ∀ i, t (FreeGroup.of i * (w i).val⁻¹) ∈
          (fun D : Subgroup (FreeGroup (Fin d)) =>
            ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ l.factorial) '' (D : Set _)))^[l] R) ↔
    (∀ (B : Type) [Group B] [Finite B], commutator B = ⊤ →
      (∀ y : B, y ≠ 1 → ∃ (S : Type) (_ : Group S) (_ : Finite S)
        (_ : IsSimpleGroup S) (r : B →* S), Surjective r ∧ r y ≠ 1) →
      ∀ q : FreeGroup (Fin d) →* B, Surjective q →
      ∀ (C : Type) [Group C] [Finite C] (π : C →* B), Surjective π → π.ker ≤ frattini C →
        ∃ f : FreeGroup (Fin n) →* C, Surjective f ∧ ∀ i, f (FreeGroup.of i) = f (w i).val) := by
  let A (l : ℕ) := {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
    (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
      commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}
  constructor
  · intro test B _ _ hB sep q hq
    apply (word_test_iff q hq w).mp
    intro k
    obtain ⟨l,hl,t,ht,hw⟩ := test (max k (Nat.card B))
    obtain ⟨hk,hc⟩ := max_le_iff.mp hl
    have hle : sInf (A l) ≤ q.ker := by
      intro x hx
      apply MonoidHom.mem_ker.mpr
      by_contra hn
      obtain ⟨S,gS,fS,iS,r,hr,hx'⟩ := sep (q x) hn
      have H : (r.comp q).ker ∈ A l :=
        ⟨S,gS,fS,iS,r.comp q, perfect_quotient r hr hB,
          (Nat.card_le_card_of_surjective r hr).trans hc, hr.comp hq, rfl⟩
      exact hx' (MonoidHom.mem_ker.mp ((sInf_le H) hx))
    refine ⟨t,?_,fun i => filter_mono hle (Nat.dvd_factorial Nat.card_pos hc) hk (hw i)⟩
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, ← (MonoidHom.range_eq_top.mpr hq : q.range = ⊤),
      map_eq_range_iff, codisjoint_iff]
    exact top_unique (ht.ge.trans (sup_le_sup_left hle _))
  · intro covers k
    obtain ⟨_,rfl,t,ht,hw⟩ := cutoff_of_covers d k (· = w)
      (fun B _ _ hB sep q hq C _ _ π hπ hΦ => ⟨w,rfl,covers B hB sep q hq C π hπ hΦ⟩)
    exact ⟨k,le_rfl,t,ht,hw⟩

/-- Bounded length makes the set of possible commutator word systems
finite. A tuple recurring at unbounded cutoffs can therefore be fixed
once and for all, even if each finite test chooses its own tuple. -/
lemma bounded_words {n M : ℕ}
    (P : ℕ → (Fin n → commutator (FreeGroup (Fin n))) → Prop)
    (h : ∀ l : ℕ, ∃ w : Fin n → commutator (FreeGroup (Fin n)), (∀ i, (w i).val.toWord.length ≤ M) ∧ P l w) :
    ∃ w, ∀ k : ℕ, ∃ l ≥ k, P l w := by
  classical
  let W := {w : Fin n → commutator (FreeGroup (Fin n)) //
    ∀ i, (w i).val.toWord.length ≤ M}
  let encode (w : W) (i : Fin n) : Σ m : Fin (M+1), List.Vector (Fin n × Bool) m.val :=
    ⟨⟨(w.val i).val.toWord.length, Nat.lt_succ_of_le (w.property i)⟩,
      ⟨(w.val i).val.toWord, rfl⟩⟩
  have he : Injective encode := by
    intro u v huv
    apply Subtype.ext
    funext i
    apply Subtype.ext
    apply FreeGroup.toWord_injective
    exact congrArg (fun z : Σ m : Fin (M+1), List.Vector (Fin n × Bool) m.val => z.2.val)
      (congrFun huv i)
  have : Finite W := Finite.of_injective encode he
  choose w hw hp using h
  let f (l : ℕ) : W := ⟨w l,hw l⟩
  obtain ⟨v,hv⟩ := Finite.exists_infinite_fiber f
  refine ⟨v.val, fun k => ?_⟩
  obtain ⟨l,hl,hkl⟩ := (Set.infinite_coe_iff.mp hv).exists_gt k
  refine ⟨l,hkl.le,?_⟩
  rw [← (show f l = v from hl)]
  exact hp l

/-- A finite Frattini extension of a d-marked perfect group is itself
perfect and can be generated by n elements whenever n ≥ d. Thus if
we let the words vary, there always is a solution. -/
lemma cover_marking {d n : ℕ} (hdn : d ≤ n) (π : E →* Q) (hπ : Surjective π)
    [Finite E] (hΦ : π.ker ≤ frattini E) (hQ : commutator Q = ⊤)
    (q : FreeGroup (Fin d) →* Q) (hq : Surjective q) :
    commutator E = ⊤ ∧ ∃ f : FreeGroup (Fin n) →* E, Surjective f := by
  have full (U : Subgroup E) (hu : U.map π = ⊤) : U = ⊤ := by
    apply frattini_nongenerating
    exact top_unique ((show U ⊔ π.ker = ⊤ by
      rw [← comap_map_eq, hu, comap_top]).ge.trans (sup_le_sup_left hΦ _))
  have he : commutator E = ⊤ := by
    apply full
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hπ]
    exact hQ
  choose a ha using fun j => hπ (q (FreeGroup.of j))
  let i := Fin.castLEEmb hdn
  let b := Function.extend i a (fun _ => (1 : E))
  let f := FreeGroup.lift b
  let t : FreeGroup (Fin d) →* FreeGroup (Fin n) := FreeGroup.lift fun j => FreeGroup.of (i j)
  have ht : (π.comp f).comp t = q := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply, t, FreeGroup.lift_apply_of, f, b,
      i.injective.extend_apply, ha]
  have hf : Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply full
    rw [← MonoidHom.range_comp]
    apply top_unique
    rw [← (MonoidHom.range_eq_top.mpr hq : q.range = ⊤), ← ht, MonoidHom.range_comp]
    exact map_le_range _ _
  exact ⟨he,f,hf⟩

lemma express_generators {n : ℕ} (he : commutator E = ⊤)
    (f : FreeGroup (Fin n) →* E) (hf : Surjective f) :
    ∃ w : Fin n → commutator (FreeGroup (Fin n)), ∀ i, f (FreeGroup.of i) = f (w i).val := by
  have hm : (commutator (FreeGroup (Fin n))).map f = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf]
    exact he
  have lift (j : Fin n) : ∃ y : commutator (FreeGroup (Fin n)), f y.val = f (FreeGroup.of j) := by
    obtain ⟨y,hy,hfy⟩ := (show f (FreeGroup.of j) ∈ (commutator _).map f by rw [hm]; exact mem_top _)
    exact ⟨⟨y,hy⟩,hfy⟩
  choose w hw using lift
  exact ⟨w,fun j => (hw j).symm⟩

/-- Every separate finite test is solvable, even at n = d.
Uniform control of reduced lengths is the remaining requirement. -/
theorem finite_feasible {d n : ℕ} (hdn : d ≤ n) (l : ℕ) :
    ∃ w : Fin n → commutator (FreeGroup (Fin n)),
      let R := sInf {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
        (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
          commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}
      ∃ t : FreeGroup (Fin n) →* FreeGroup (Fin d), t.range ⊔ R = ⊤ ∧
        ∀ i, t (FreeGroup.of i * (w i).val⁻¹) ∈
          (fun D : Subgroup (FreeGroup (Fin d)) =>
            ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ l.factorial) '' (D : Set _)))^[l] R := by
  obtain ⟨w,_,hw⟩ := cutoff_of_covers (n := n) d l (fun _ => True)
    (fun _ _ _ hB _ q hq _ _ _ π hπ hΦ => by
      obtain ⟨he,f,hf⟩ := cover_marking hdn π hπ hΦ hB q hq
      obtain ⟨w,hw⟩ := express_generators he f hf
      exact ⟨w,trivial,f,hf,hw⟩)
  exact ⟨w,hw⟩

/-- For fixed words, success at a higher cutoff implies success at
each lower cutoff with the very same substitution. -/
theorem tests_nested {d n : ℕ} (w : Fin n → commutator (FreeGroup (Fin n)))
    (t : FreeGroup (Fin n) →* FreeGroup (Fin d)) :
    Antitone fun l : ℕ =>
      let R := sInf {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
        (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
          commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}
      t.range ⊔ R = ⊤ ∧ ∀ i, t (FreeGroup.of i * (w i).val⁻¹) ∈
        (fun D : Subgroup (FreeGroup (Fin d)) =>
          ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ l.factorial) '' (D : Set _)))^[l] R := by
  let A (l : ℕ) := {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
    (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
      commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}
  intro k l h
  rintro ⟨ht,hw⟩
  have hr : sInf (A l) ≤ sInf (A k) := by
    apply sInf_le_sInf
    rintro N ⟨S,gS,fS,iS,r,hp,hc,hs,e⟩
    exact ⟨S,gS,fS,iS,r,hp,hc.trans h,hs,e⟩
  exact ⟨top_unique (ht.ge.trans (sup_le_sup_left hr _)),
    fun i => filter_mono hr (Nat.factorial_dvd_factorial h) h (hw i)⟩

/-- The same equations work at *every* stage, without any choices of
compatible maps between the stages. -/
theorem uniform (bounded : H1) (congruences : H2) (d : ℕ) (hd : 2 ≤ d) :
    ∃ (N : ℕ) (v : Fin N → commutator (FreeGroup (Fin N))),
      ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
        (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
        ∃ f : FreeGroup (Fin N) →* G, Surjective f ∧
          ∀ k, f (FreeGroup.of k) = f (v k).val := by
  obtain ⟨b,hb⟩ := bounded d hd
  obtain ⟨n,_,M,hM⟩ := congruences d hd
  let P (l : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))) :=
    let R := sInf {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
      (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
        commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}
    ∃ t : FreeGroup (Fin n) →* FreeGroup (Fin d), t.range ⊔ R = ⊤ ∧
      ∀ i, t (FreeGroup.of i * (w i).val⁻¹) ∈
        (fun D : Subgroup (FreeGroup (Fin d)) =>
          ⁅D,D⁆ ⊔ Subgroup.closure ((fun x => x ^ l.factorial) '' (D : Set _)))^[l] R
  obtain ⟨w,hw⟩ := bounded_words (M := M) P hM
  obtain ⟨v,hv⟩ := word_blocks b n w
  refine ⟨b*n,v,?_⟩
  intro B _ _ hB gen
  obtain ⟨A,gA,fA,π,hπ,sep,conj⟩ := hb B hB gen
  obtain ⟨U,hu,hr,hΦ⟩ := minimal_supplement π hπ
  obtain ⟨c,hc⟩ := conj U hu
  obtain ⟨z,hz⟩ := marking gen
  obtain ⟨g,hg,eqs⟩ := (diagonal_iff (d := d) w).mp hw
    A (perfect_quotient π hπ hB) sep (π.comp z) (hπ.comp hz) U (π.comp U.subtype) hr hΦ
  let F (j : Fin b) := (MulAut.conj (c j)).toMonoidHom.comp (U.subtype.comp g)
  apply hv B F
  · simpa only [F, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hg,
      ← MonoidHom.range_eq_map, range_subtype] using hc
  · intro j i
    exact congrArg ((MulAut.conj (c j)).toMonoidHom.comp U.subtype) (eqs i)

lemma generators_of_marking {d : ℕ} (q : FreeGroup (Fin d) →* G) (hq : Surjective q) :
    ∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤ := by
  classical
  let a := fun i : Fin d => q (FreeGroup.of i)
  refine ⟨Finset.univ.image a, ?_, top_unique ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · rw [← map_top_of_surjective q hq, ← FreeGroup.closure_range_of (Fin d),
      MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

/-- A universal perfect group supplies a generating tuple of ordinary
words of fixed finite length. No finite-group width theorem is needed
in this direction. -/
theorem necessary
    (universal : ∀ d : ℕ, 2 ≤ d →
      ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
        ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
          (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
          ∃ f : Γ →* H, Surjective f) : H2 := by
  classical
  intro d hd
  obtain ⟨Γ,_,hfg,hΓ,hG⟩ := universal d hd
  obtain ⟨s,hs⟩ := hfg.out
  let n := max d s.card
  obtain ⟨f,hf⟩ := marking (G := Γ) (d := n) ⟨s,le_max_right _ _,hs⟩
  obtain ⟨w,hw⟩ := express_generators hΓ f hf
  let m (i : Fin n) := (w i).val.toWord.length
  refine ⟨n, le_max_left _ _, Finset.univ.sup m, fun l => ?_⟩
  obtain ⟨u,hu,hpass⟩ := cutoff_of_covers d l (· = w) (by
    intro B _ _ hB _ q hq C _ _ π hπ hΦ
    obtain ⟨hC,z,hz⟩ := cover_marking (le_refl d) π hπ hΦ hB q hq
    obtain ⟨g,hg⟩ := hG C hC (generators_of_marking z hz)
    exact ⟨w,rfl,g.comp f,hg.comp hf,fun i => congrArg g (hw i)⟩)
  rw [hu] at hpass
  exact ⟨w,fun i => Finset.le_sup (f := m) (Finset.mem_univ i),hpass⟩

/-- The length bound is necessary for the original universal group
statement, independently of bounded conjugate generation. Conversely,
the latter input and the length bound give one perfect presentation.
The proposition on the right spells out Nikolov's Conjecture A. -/
theorem universal_iff (bounded : H1) :
    H2 ↔ ∀ d : ℕ, 2 ≤ d →
      ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
        ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
          (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
          ∃ f : Γ →* H, Surjective f := by
  classical
  constructor
  · intro h d hd
    obtain ⟨n,w,hw⟩ := uniform bounded h d hd
    let R := Set.range fun i => FreeGroup.of i * (w i).val⁻¹
    let N := Subgroup.normalClosure R
    let p := QuotientGroup.mk' N
    have hp := QuotientGroup.mk'_surjective N
    refine ⟨FreeGroup (Fin n) ⧸ N, inferInstance, Group.fg_of_surjective hp, ?_, ?_⟩
    · apply top_unique
      rw [← map_top_of_surjective p hp, ← FreeGroup.closure_range_of (Fin n),
        MonoidHom.map_closure]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      have hr : FreeGroup.of i * (w i).val⁻¹ ∈ N :=
        Subgroup.subset_normalClosure (Set.mem_range_self i)
      have he : p (FreeGroup.of i) = p (w i).val := by
        rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hr
        exact hr
      have hm : (commutator (FreeGroup (Fin n))).map p = commutator _ := by
        rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hp]
        rfl
      rw [he, ← hm]
      exact mem_map_of_mem p (w i).property
    · intro B _ _ hB gen
      obtain ⟨f,hf,he⟩ := hw B hB gen
      have hn : N ≤ f.ker := by
        apply Subgroup.normalClosure_le_normal
        rintro _ ⟨i,rfl⟩
        change f (FreeGroup.of i * (w i).val⁻¹) = 1
        rw [map_mul, map_inv, he, mul_inv_cancel]
      refine ⟨QuotientGroup.lift N f hn, ?_⟩
      intro y
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨p x,rfl⟩
  · exact necessary

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1_H1_R2.H2 := by
  intro bounded congruences d hd T eligible _
  obtain ⟨N,v,hv⟩ := uniform bounded congruences d hd
  exact ⟨N,v,fun k => ⟨k,le_rfl,hv (T k) (eligible k).1 (eligible k).2⟩⟩

end OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1
