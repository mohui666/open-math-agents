import Mathlib

/-!
# A linear word-length obstruction in rank d

On PSL₂ over a prime field, a commutator word agreeing with the first
generator on all generating tuples must have length at least 2(p−1).
Only the one-parameter family of pairs of opposite transvections is
needed. The joint marking argument transfers this to finite cutoffs.
-/

noncomputable section
namespace NikolovRankLength

open Polynomial Function Subgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {K : Type} [Field K] {d : ℕ}

def upper (c : K) : SL(2, K) := transvection (i := 0) (j := 1) zero_ne_one c

def lower (c : K) : SL(2, K) := transvection (i := 1) (j := 0) one_ne_zero c

lemma upper_zero : upper (0 : K) = 1 := by
  apply Subtype.ext
  simp [upper]

lemma lower_zero : lower (0 : K) = 1 := by
  apply Subtype.ext
  simp [lower]

lemma upper_row (M : SL(2, K)) (c : K) :
    (M * upper c).val 0 0 = M.val 0 0 ∧
    (M * upper c).val 0 1 = M.val 0 1 + M.val 0 0 * c := by
  simp [upper, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.single_apply, Matrix.one_apply, add_comm]

lemma lower_row (M : SL(2, K)) (c : K) :
    (M * lower c).val 0 0 = M.val 0 0 + M.val 0 1 * c ∧
    (M * lower c).val 0 1 = M.val 0 1 := by
  simp [lower, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.single_apply, Matrix.one_apply]

/-- The two entries have different degree budgets. A variable
transvection changes the first entry using the second. -/
def Row (m : ℕ) (F : K → SL(2, K)) : Prop :=
  ∃ u v : K[X], 2 * u.natDegree ≤ m ∧ (v = 0 ∨ 2 * v.natDegree + 1 ≤ m) ∧
    ∀ b, (F b).val 0 0 = u.eval b ∧ (F b).val 0 1 = v.eval b

lemma row_one : Row 0 (fun _ : K => 1) := by
  refine ⟨1,0,by simp,Or.inl rfl,?_⟩
  intro b
  simp

lemma row_upper {F : K → SL(2, K)} {m : ℕ} (h : Row m F) (c : K) :
    Row (m+1) (fun b => F b * upper c) := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  have hv' : 2 * v.natDegree ≤ m := by
    rcases hv with rfl | hdeg
    · simp
    · omega
  refine ⟨u,v + u * C c,hu.trans (Nat.le_succ m), Or.inr ?_,?_⟩
  · have hm : (u * C c).natDegree ≤ u.natDegree := by
      simpa only [natDegree_C,add_zero] using (natDegree_mul_le (p := u) (q := C c))
    have := natDegree_add_le v (u * C c)
    omega
  · intro b
    rw [(upper_row (F b) c).1, (upper_row (F b) c).2, (e b).1, (e b).2,
      eval_add, eval_mul, eval_C]
    exact ⟨rfl,rfl⟩

lemma row_lower {F : K → SL(2, K)} {m : ℕ} (h : Row m F) (c : K) :
    Row (m+1) (fun b => F b * lower (c*b)) := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  refine ⟨u + (v * C c) * X,v,?_, hv.imp_right (fun a => a.trans (Nat.le_succ m)),?_⟩
  · rcases hv with rfl | hdeg
    · simpa using hu.trans (Nat.le_succ m)
    have hm : (v * C c).natDegree ≤ v.natDegree := by
      simpa only [natDegree_C,add_zero] using (natDegree_mul_le (p := v) (q := C c))
    have hn : (v * C c * X).natDegree ≤ (v * C c).natDegree + 1 := by
      simpa only [natDegree_X] using (natDegree_mul_le (p := v * C c) (q := X))
    have := natDegree_add_le u (v * C c * X)
    omega
  · intro b
    rw [(lower_row (F b) (c*b)).1, (lower_row (F b) (c*b)).2, (e b).1, (e b).2,
      eval_add, eval_mul, eval_mul, eval_C, eval_X, mul_assoc]
    exact ⟨rfl,rfl⟩

def marking (i j : Fin d) (b : K) : FreeGroup (Fin d) →* SL(2, K) :=
  FreeGroup.lift fun x => if x = i then upper 1 else if x = j then lower b else 1

lemma row_word (i j : Fin d) (a : List (Fin d × Bool)) :
    Row a.length (fun b : K => marking i j b (FreeGroup.mk a)) := by
  induction a using List.reverseRecOn with
  | nil =>
    change Row 0 (fun b : K => marking i j b 1)
    simp only [map_one]
    exact row_one
  | append_singleton l x ih =>
    obtain ⟨k,s⟩ := x
    simp only [List.length_append, List.length_singleton, ← FreeGroup.mul_mk, map_mul]
    cases s
    · have hl : FreeGroup.mk [(k,false)] = (FreeGroup.of k)⁻¹ := rfl
      simp only [hl,map_inv]
      by_cases h : k = i
      · simpa only [marking, FreeGroup.lift_apply_of, if_pos h, upper, transvection_inv]
          using row_upper ih (-1)
      by_cases h' : k = j
      · simpa only [marking, FreeGroup.lift_apply_of, if_neg h, if_pos h', lower,
          transvection_inv, neg_one_mul] using row_lower ih (-1)
      simpa only [marking, FreeGroup.lift_apply_of, if_neg h, if_neg h', inv_one,
        upper_zero] using row_upper ih 0
    · have hl : FreeGroup.mk [(k,true)] = FreeGroup.of k := rfl
      simp only [hl]
      by_cases h : k = i
      · simpa only [marking, FreeGroup.lift_apply_of, if_pos h] using row_upper ih 1
      by_cases h' : k = j
      · simpa only [marking, FreeGroup.lift_apply_of, if_neg h, if_pos h', one_mul]
          using row_lower ih 1
      simpa only [marking, FreeGroup.lift_apply_of, if_neg h, if_neg h', upper_zero]
        using row_upper ih 0

/-- With the lower transvection killed the image is cyclic, so a
commutator word specializes to the identity. -/
lemma at_zero (i j : Fin d) (w : commutator (FreeGroup (Fin d))) :
    marking i j (0 : K) w.val = 1 := by
  let f := marking i j (0 : K)
  let H := zpowers (upper (1 : K))
  have hf : f.range ≤ H := by
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of (Fin d),
      MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    by_cases hx : x = i
    · simpa only [f,marking,FreeGroup.lift_apply_of,if_pos hx,H]
        using! mem_zpowers (upper (1 : K))
    · simp [f,marking,hx,lower_zero]
  have he : (commutator (FreeGroup (Fin d))).map f = ⊥ := by
    rw [map_commutator_eq]
    exact bot_unique ((commutator_mono hf hf).trans
      (commutator_self_eq_bot_iff.mpr (by infer_instance : IsMulCommutative H)).le)
  exact MonoidHom.mem_ker.mp ((Subgroup.map_eq_bot_iff _).mp he w.property)

def project : SL(2, K) →* PSL(2, K) := QuotientGroup.mk' (center SL(2, K))

lemma equal_entries {M : SL(2, K)} (h : project M = project (upper 1)) :
    M.val 0 1 = M.val 0 0 := by
  have hmem : M * (upper 1)⁻¹ ∈ center SL(2, K) := by
    rw [← QuotientGroup.ker_mk' (center SL(2, K)), MonoidHom.mem_ker]
    change project _ = 1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  obtain ⟨a,_,ha⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hmem
  have he : (M * (upper 1)⁻¹).val 0 1 = 0 := by rw [← ha]; simp
  rw [show (upper (1 : K))⁻¹ = upper (-1) from transvection_inv _ _, (upper_row M (-1)).2,
    mul_neg_one, ← sub_eq_add_neg, sub_eq_zero] at he
  exact he

variable {p : ℕ} [Fact p.Prime]

lemma all_transvections (U : Subgroup SL(2, ZMod p)) {i j : Fin 2} (h : i ≠ j)
    {c : ZMod p} (hc : c ≠ 0) (hu : transvection h c ∈ U) (z : ZMod p) :
    transvection h z ∈ U := by
  have H (m : ℕ) : transvection h ((m : ZMod p) * c) ∈ U := by
    induction m with
    | zero =>
      have he : transvection h (0 : ZMod p) = 1 := by apply Subtype.ext; simp
      simp [he]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, transvection_add]
      exact U.mul_mem ih hu
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hc] using H (z/c).val

lemma generates {i j : Fin d} (hij : i ≠ j) {b : ZMod p} (hb : b ≠ 0) :
    Surjective (marking i j b) := by
  let f := marking i j b
  have h0 : upper (1 : ZMod p) ∈ f.range :=
    ⟨FreeGroup.of i,by simp [f,marking]⟩
  have h1 : lower b ∈ f.range :=
    ⟨FreeGroup.of j,by simp [f,marking,hij.symm]⟩
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  intro x _
  apply Matrix.SL2.transvection_induction (fun y => y ∈ f.range) _ _ x
  · intro r s hrs c
    fin_cases r <;> fin_cases s <;> try contradiction
    · exact all_transvections _ hrs one_ne_zero h0 c
    · exact all_transvections _ hrs hb h1 c
  · exact fun _ _ => f.range.mul_mem

/-- Only the nonzero values of the parameter give generating pairs.
The missing value supplies the nonzero constant term. -/
theorem parameter_bound (p : ℕ) [Fact p.Prime] (i j : Fin d)
    (w : commutator (FreeGroup (Fin d)))
    (h : ∀ b : ZMod p, b ≠ 0 → project (marking i j b w.val) = project (upper 1)) :
    2 * (p-1) ≤ w.val.toWord.length := by
  obtain ⟨u,v,hu,hv,he⟩ := row_word (K := ZMod p) i j w.val.toWord
  simp only [FreeGroup.mk_toWord] at he
  have hn : v - u ≠ 0 := by
    intro hz
    have he0 := congrArg (Polynomial.eval 0) hz
    rw [eval_sub, ← (he 0).1, ← (he 0).2, at_zero] at he0
    simp at he0
  have hr : (Finset.univ.erase (0 : ZMod p)).val ⊆ (v - u).roots := by
    intro b hb
    have hb' := (Finset.mem_erase.mp hb).1
    rw [Polynomial.mem_roots hn, Polynomial.IsRoot, eval_sub, ← (he b).2, ← (he b).1,
      equal_entries (h b hb'), sub_self]
  have hs := Polynomial.card_le_degree_of_subset_roots hr
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hs
  have hv' : 2 * v.natDegree ≤ w.val.toWord.length := by
    rcases hv with rfl | hdeg
    · simp
    · omega
  have := Polynomial.natDegree_sub_le v u
  omega

/-- Precomposition permutes all markings of a fixed finite group
when the substitution maps onto the simultaneous quotient. -/
lemma all_markings {S : Type} [Group S] [Finite S]
    (R : Subgroup (FreeGroup (Fin d))) (t : FreeGroup (Fin d) →* FreeGroup (Fin d))
    (ht : t.range ⊔ R = ⊤)
    (hR : ∀ q : FreeGroup (Fin d) →* S, Surjective q → R ≤ q.ker)
    (q : FreeGroup (Fin d) →* S) (hq : Surjective q) (x : FreeGroup (Fin d))
    (hx : t x ∈ R) : q x = 1 := by
  let M := {r : FreeGroup (Fin d) →* S // Surjective r}
  have : Finite M := by
    apply Finite.of_injective (fun r : M => fun i => r.val (FreeGroup.of i))
    intro r s h
    exact Subtype.ext (FreeGroup.ext_hom _ _ (fun i => congrFun h i))
  have onto (r : M) : Surjective (r.val.comp t) := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, ← (MonoidHom.range_eq_top.mpr r.property : r.val.range = ⊤),
      map_eq_range_iff, codisjoint_iff]
    exact top_unique (ht.ge.trans (sup_le_sup_left (hR _ r.property) _))
  let T (r : M) : M := ⟨r.val.comp t,onto r⟩
  have inj : Injective T := by
    intro r s h
    have span : t.range ⊔ (r.val.ker ⊓ s.val.ker) = ⊤ :=
      top_unique (ht.ge.trans (sup_le_sup_left
        (le_inf (hR _ r.property) (hR _ s.property)) _))
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    obtain ⟨_,⟨a,rfl⟩,b,hb,rfl⟩ := mem_sup_of_normal_right.mp
      (show z ∈ t.range ⊔ (r.val.ker ⊓ s.val.ker) by rw [span]; exact mem_top _)
    rw [map_mul, map_mul, MonoidHom.mem_ker.mp (mem_inf.mp hb).1,
      MonoidHom.mem_ker.mp (mem_inf.mp hb).2, mul_one, mul_one]
    exact congrArg (fun u : M => u.val a) h
  obtain ⟨r,e⟩ := Finite.surjective_of_injective inj ⟨q,hq⟩
  have he : r.val (t x) = q x := congrArg (fun u : M => u.val x) e
  exact he.symm.trans (MonoidHom.mem_ker.mp ((hR _ r.property) hx))

/-- Quantitative obstruction at rank equal to the generator bound.
The conclusion only uses the first, shallowest layer. -/
theorem rank_bound (p : ℕ) [Fact p.Prime] {i j : Fin d} (hij : i ≠ j)
    (R : Subgroup (FreeGroup (Fin d))) (t : FreeGroup (Fin d) →* FreeGroup (Fin d))
    (ht : t.range ⊔ R = ⊤)
    (hR : ∀ q : FreeGroup (Fin d) →* PSL(2, ZMod p), Surjective q → R ≤ q.ker)
    (w : commutator (FreeGroup (Fin d))) (hw : t (FreeGroup.of i * w.val⁻¹) ∈ R) :
    2 * (p-1) ≤ w.val.toWord.length := by
  apply parameter_bound p i j
  intro b hb
  have hp : Surjective (project (K := ZMod p)) := QuotientGroup.mk'_surjective _
  have he := all_markings R t ht hR (project.comp (marking i j b))
    (hp.comp (generates hij hb)) _ hw
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  simpa only [MonoidHom.comp_apply, marking, FreeGroup.lift_apply_of, if_true] using he.symm

lemma perfect_simple_psl (hp : 5 ≤ p) :
    IsSimpleGroup PSL(2, ZMod p) ∧ commutator PSL(2, ZMod p) = ⊤ := by
  have hcard : 4 ≤ Nat.card (ZMod p) := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    omega
  refine ⟨Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hcard,
    SL2Simple.PSL_commutator_eq_top ?_⟩
  have h2 := ZMod.val_natCast_of_lt (show 2 < p by omega)
  have h4 := ZMod.val_natCast_of_lt (show 4 < p by omega)
  norm_num at h2 h4
  refine ⟨2,?_,?_⟩
  · intro h
    rw [h,ZMod.val_zero] at h2
    contradiction
  · intro h
    have he : (4 : ZMod p) = 1 := by convert h using 1; norm_num
    rw [he, ZMod.val_one] at h4
    contradiction

/-- For any word-length budget, choosing a sufficiently large simple
quotient rules it out at every subsequent cutoff. This already holds
before taking the deeper commutator-power layers. -/
theorem escapes_every_bound (hd : 2 ≤ d) (M : ℕ) :
    ∃ L : ℕ, ∀ l ≥ L,
      let R := sInf {N : Subgroup (FreeGroup (Fin d)) | ∃ (S : Type) (_ : Group S) (_ : Finite S)
        (_ : IsSimpleGroup S) (r : FreeGroup (Fin d) →* S),
          commutator S = ⊤ ∧ Nat.card S ≤ l ∧ Surjective r ∧ r.ker = N}
      ∀ (t : FreeGroup (Fin d) →* FreeGroup (Fin d)), t.range ⊔ R = ⊤ →
      ∀ w : commutator (FreeGroup (Fin d)), t (FreeGroup.of ⟨0,by omega⟩ * w.val⁻¹) ∈ R →
        M < w.val.toWord.length := by
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (M+5)
  let : Fact q.Prime := ⟨hprime⟩
  obtain ⟨hs,hc⟩ := perfect_simple_psl (p := q) (by omega)
  refine ⟨Nat.card PSL(2, ZMod q),?_⟩
  intro l hl R t ht w hw
  have hij : (⟨0,by omega⟩ : Fin d) ≠ ⟨1,by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    exact Nat.zero_ne_one this
  have hR : ∀ r : FreeGroup (Fin d) →* PSL(2, ZMod q), Surjective r → R ≤ r.ker :=
    fun r hr => sInf_le ⟨PSL(2, ZMod q),inferInstance,inferInstance,hs,r,hc,hl,hr,rfl⟩
  exact lt_of_lt_of_le (by omega) (rank_bound q hij R t ht hR w hw)

end NikolovRankLength
