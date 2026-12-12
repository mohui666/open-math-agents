import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Zorn
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Data.Set.Finite.Lattice

/-!
The target below is copied verbatim from the H2 definition at
https://github.com/lefttosolve2/open-math-agents/blob/34d767c0cd2842578caeaf242f385c2ffb6cc63d/reductions/Erdos67.erdos_67.R3.lean
This standalone version needs only Mathlib.
-/

def OMA.R_Erdos67_erdos_67_R3.H2 : Prop :=
  ∀ (f : ℕ → ({-1, 1} : Finset ℝ)),
    (∀ (g : ℕ → ({-1, 1} : Finset ℝ)) (p r M₀ : ℕ),
      2 ≤ p → 1 ≤ r →
      (∀ n : ℕ, 1 ≤ n → (g (p * n)).1 = (g p).1 * (g n).1) →
      (∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → (g (n + p ^ r)).1 = (g n).1) →
      ∃ N : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ σ : ({-1, 1} : Finset ℝ),
        M₀ < ((Finset.Icc 1 N).filter (fun k => (f (k * d)).1 ≠ σ.1 * (g k).1)).card) →
    ∀ C : ℝ, 0 < C →
      ∃ᵉ (d ≥ 1) (m ≥ 1), C < |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1|

namespace OMA.R_Erdos67_erdos_67_R3_H2_R1

open Set Module

/-- Each orbit closure contains a minimal subsystem. A finite subcover
gives a single bound on the extra multiplier needed to return. -/
lemma recurrent_point {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → X → X) (ct : ∀ d, Continuous (T d))
    (one : ∀ x, T 1 x = x) (mul : ∀ a b x, T b (T a x) = T (a * b) x)
    (f : X) :
    ∃ g ∈ closure {y | ∃ d : ℕ, 1 ≤ d ∧ T d f = y},
      ∀ U : Set X, IsOpen U → g ∈ U →
        ∃ B : ℕ, ∀ a : ℕ, 1 ≤ a → ∃ b : ℕ, 1 ≤ b ∧ b ≤ B ∧ T (a * b) g ∈ U := by
  classical
  let orb (x : X) : Set X := {y | ∃ d : ℕ, 1 ≤ d ∧ T d x = y}
  let family : Set (Set X) := {K | K.Nonempty ∧ IsClosed K ∧
    ∀ d : ℕ, 1 ≤ d → MapsTo (T d) K K}
  have valid (x : X) : closure (orb x) ∈ family := by
    refine ⟨⟨x, subset_closure (show x ∈ orb x from ⟨1, le_rfl, one x⟩)⟩,
      isClosed_closure, ?_⟩
    intro d hd
    have hm : MapsTo (T d) (orb x) (orb x) := by
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨c * d, Nat.mul_pos hc hd, (mul c d x).symm⟩
    exact hm.closure (ct d)
  have chains : ∀ c ⊆ family, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ family, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hchain hne
    let _ : Nonempty c := hne.to_subtype
    have directed : DirectedOn (· ⊇ ·) c := by
      intro s hs t ht
      rcases hchain.total hs ht with h | h
      · exact ⟨s, hs, Subset.rfl, h⟩
      · exact ⟨t, ht, h, Subset.rfl⟩
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter (fun s hs => (hc hs).2.1), ?_⟩,
      fun _ hs => sInter_subset_of_mem hs⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        directed (fun _ hs => (hc hs).1)
        (fun _ hs => (hc hs).2.1.isCompact) (fun _ hs => (hc hs).2.1)
    · intro d hd y hy
      exact mem_sInter.mpr fun s hs => (hc hs).2.2 d hd (mem_sInter.mp hy s hs)
  obtain ⟨K, hKf, hK⟩ := zorn_superset_nonempty family chains _ (valid f)
  obtain ⟨g, hg⟩ := hK.prop.1
  refine ⟨g, hKf hg, ?_⟩
  intro U hu hgu
  let V (d : {d : ℕ // 1 ≤ d}) := T d.val ⁻¹' U
  have cover : K ⊆ ⋃ d, V d := by
    intro y hy
    have sub : orb y ⊆ K := by
      rintro _ ⟨a, ha, rfl⟩
      exact hK.prop.2.2 a ha hy
    have hg' : g ∈ closure (orb y) :=
      hK.le_of_le (valid y) (closure_minimal sub hK.prop.2.1) hg
    obtain ⟨_, hU, d, hd, rfl⟩ := mem_closure_iff.mp hg' U hu hgu
    exact mem_iUnion.mpr ⟨⟨d, hd⟩, hU⟩
  obtain ⟨s, hs⟩ := hK.prop.2.1.isCompact.elim_finite_subcover V
    (fun d => hu.preimage (ct d.val)) cover
  refine ⟨s.sup Subtype.val, ?_⟩
  intro a ha
  obtain ⟨d, hd, hit⟩ := mem_iUnion₂.mp (hs (hK.prop.2.2 a ha hg))
  exact ⟨d.val, d.property, Finset.le_sup hd, (mul a d.val g) ▸
    (show T d.val (T a g) ∈ U from hit)⟩

/-- A uniformly recurrent point, approximated exactly on each finite prefix. -/
lemma extract {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (f : ℕ → A) :
    ∃ g : ℕ → A, (∀ N : ℕ, ∃ d : ℕ, 1 ≤ d ∧ ∀ k ≤ N, f (k * d) = g k) ∧
      (∀ N : ℕ, ∃ B : ℕ, ∀ a : ℕ, 1 ≤ a →
        ∃ b : ℕ, 1 ≤ b ∧ b ≤ B ∧ ∀ k ≤ N, g (k * (a * b)) = g k) := by
  let T (d : ℕ) (y : ℕ → A) (n : ℕ) := y (n * d)
  have ct (d : ℕ) : Continuous (T d) := continuous_pi fun n => continuous_apply (n * d)
  obtain ⟨g, hg, recurs⟩ := recurrent_point T ct (by intro x; funext k; simp [T])
    (by intro a b x; funext k; simp [T, Nat.mul_assoc, Nat.mul_comm b a]) f
  let U (N : ℕ) : Set (ℕ → A) := {y | ∀ k ≤ N, y k = g k}
  have op (N : ℕ) : IsOpen (U N) := by
    have e : U N = ⋂ k ∈ Set.Iic N, (fun y : ℕ → A => y k) ⁻¹' {g k} := by
      ext y
      simp [U]
    rw [e]
    exact (Set.finite_Iic N).isOpen_biInter fun k _ =>
      (isOpen_discrete _).preimage (continuous_apply k)
  refine ⟨g, ?_, fun N => recurs (U N) (op N) (fun _ _ => rfl)⟩
  intro N
  obtain ⟨_, h, d, hd, rfl⟩ := mem_closure_iff.mp hg (U N) (op N) (fun _ _ => rfl)
  exact ⟨d, hd, h⟩

/-- Choose a minimal nonzero invariant subspace. Inside it the eigenspace
for any one operator is again invariant under all the other operators. -/
lemma joint {K E : Type*} [Field K] [IsAlgClosed K] [AddCommGroup E] [Module K E]
    (T : ℕ → E →ₗ[K] E) (comm : ∀ a b x, T a (T b x) = T b (T a x))
    (V : Submodule K E) [FiniteDimensional K V] (nz : V ≠ ⊥)
    (stable : ∀ d : ℕ, 1 ≤ d → ∀ x ∈ V, T d x ∈ V) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ d : ℕ, 1 ≤ d → ∃ c : K, T d v = c • v := by
  classical
  let good (W : Submodule K E) := W ≤ V ∧ W ≠ ⊥ ∧
    ∀ d : ℕ, 1 ≤ d → ∀ x ∈ W, T d x ∈ W
  have existsDim : ∃ n : ℕ, ∃ W : Submodule K E, good W ∧ finrank K W = n :=
    ⟨_, V, ⟨le_rfl, nz, stable⟩, rfl⟩
  obtain ⟨W, hW, hw⟩ := Nat.find_spec existsDim
  let _ : FiniteDimensional K W := FiniteDimensional.of_injective
    (Submodule.inclusion hW.1) (Submodule.inclusion_injective _)
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW.2.1
  obtain ⟨w, hw0⟩ := exists_ne (0 : W)
  refine ⟨w.val, hW.1 w.property, fun he => hw0 (Subtype.ext he), ?_⟩
  intro d hd
  let F : W →ₗ[K] W := (T d).restrict (hW.2.2 d hd)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue F
  obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
  let U := W ⊓ Module.End.eigenspace (T d) c
  have hu : good U := by
    refine ⟨le_trans inf_le_left hW.1, ?_, ?_⟩
    · have mem : z.val ∈ U := ⟨z.property, Module.End.mem_eigenspace_iff.mpr
        (congrArg Subtype.val hz.apply_eq_smul)⟩
      intro bot
      rw [bot, Submodule.mem_bot] at mem
      exact hz.2 (Subtype.ext mem)
    · intro a ha x hx
      refine ⟨hW.2.2 a ha x hx.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm, Module.End.mem_eigenspace_iff.mp hx.2, map_smul]
  have eq : U = W := Submodule.eq_of_le_of_finrank_le inf_le_left
    (by rw [hw]; exact Nat.find_min' existsDim ⟨U, hu, rfl⟩)
  have hm : w.val ∈ U := by rw [eq]; exact w.property
  exact ⟨c, Module.End.mem_eigenspace_iff.mp hm.2⟩

/-- On a finite orbit a sufficiently long prefix determines the entire point.
Thus a return along a multiple of a is a genuine inverse on the orbit. -/
lemma inverse_return {A : Type*} (g : ℕ → A)
    (small : {h : ℕ → A | ∃ d : ℕ, 1 ≤ d ∧ (fun k => g (k * d)) = h}.Finite)
    (recurs : ∀ N : ℕ, ∃ B : ℕ, ∀ a : ℕ, 1 ≤ a →
      ∃ b : ℕ, 1 ≤ b ∧ b ≤ B ∧ ∀ k ≤ N, g (k * (a * b)) = g k)
    (a : ℕ) (ha : 1 ≤ a) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ k, g (k * (a * b)) = g k := by
  classical
  have dist (h : ℕ → A) : ∃ k : ℕ, h k = g k ↔ h = g := by
    by_cases e : h = g
    · exact ⟨0, fun _ => e, fun he => congrFun he 0⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp e
      exact ⟨k, fun he => (hk he).elim, fun he => congrFun he k⟩
  choose t ht using dist
  obtain ⟨N, bound⟩ := (small.image t).exists_le
  obtain ⟨_, returns⟩ := recurs N
  obtain ⟨b, hb, _, eq⟩ := returns a ha
  let h := fun k => g (k * (a * b))
  have le : t h ≤ N := bound _ ⟨h, ⟨a * b, Nat.mul_pos ha hb, rfl⟩, rfl⟩
  exact ⟨b, hb, congrFun ((ht h).mp (eq _ le))⟩

/-- Finite range and bounded ordinary partial sums are preserved by linear combination. -/
lemma span_bounds (S : Set (ℕ → ℂ)) (C : ℝ)
    (base : ∀ x ∈ S, x 0 = 0 ∧ (range x).Finite ∧
      ∀ m : ℕ, 1 ≤ m → ‖∑ k ∈ Finset.Icc 1 m, x k‖ ≤ C)
    (v : ℕ → ℂ) (hv : v ∈ Submodule.span ℂ S) :
    v 0 = 0 ∧ (range v).Finite ∧
      ∃ B : ℝ, ∀ m : ℕ, 1 ≤ m → ‖∑ k ∈ Finset.Icc 1 m, v k‖ ≤ B := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨(base x hx).1, (base x hx).2.1, C, (base x hx).2.2⟩
  | zero =>
    refine ⟨rfl, ?_, 0, by simp⟩
    exact (finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | add x y _ _ ix iy =>
    obtain ⟨hx, fx, A, ax⟩ := ix
    obtain ⟨hy, fy, B, by'⟩ := iy
    refine ⟨by simp [hx, hy], ?_, A + B, ?_⟩
    · apply (Set.Finite.image2 (· + ·) fx fy).subset
      rintro _ ⟨i, rfl⟩
      exact ⟨_, mem_range_self i, _, mem_range_self i, rfl⟩
    · intro m hm
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact (norm_add_le _ _).trans (add_le_add (ax m hm) (by' m hm))
  | smul c x _ ih =>
    obtain ⟨hx, fx, A, ax⟩ := ih
    refine ⟨by simp [hx], ?_, ‖c‖ * A, ?_⟩
    · apply (fx.image (fun z => c * z)).subset
      rintro _ ⟨i, rfl⟩
      exact ⟨_, mem_range_self i, rfl⟩
    · intro m hm
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, norm_mul]
      exact mul_le_mul_of_nonneg_left (ax m hm) (norm_nonneg c)

/-- A bounded recurrent counterexample of finite dilation orbit gives a
single nonvanishing completely multiplicative function of finite range
with bounded ordinary partial sums. The zero coordinate is suppressed
so that the common eigenvector must be visible on the positive integers. -/
lemma spectral (g : ℕ → ({-1, 1} : Finset ℝ)) (C : ℝ)
    (small : {h | ∃ d : ℕ, 1 ≤ d ∧ (fun k => g (k * d)) = h}.Finite)
    (recurs : ∀ N : ℕ, ∃ B : ℕ, ∀ a : ℕ, 1 ≤ a →
      ∃ b : ℕ, 1 ≤ b ∧ b ≤ B ∧ ∀ k ≤ N, g (k * (a * b)) = g k)
    (bounded : ∀ d : ℕ, 1 ≤ d → ∀ m : ℕ, 1 ≤ m →
      |∑ k ∈ Finset.Icc 1 m, (g (k * d)).1| ≤ C) :
    ∃ u : ℕ → ℂ, u 1 = 1 ∧ (range u).Finite ∧ (∀ n : ℕ, 1 ≤ n → u n ≠ 0) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → u (n * m) = u n * u m) ∧
      ∃ B : ℝ, ∀ m : ℕ, 1 ≤ m → ‖∑ k ∈ Finset.Icc 1 m, u k‖ ≤ B := by
  classical
  let D := {h | ∃ d : ℕ, 1 ≤ d ∧ (fun k => g (k * d)) = h}
  let F (h : ℕ → ({-1, 1} : Finset ℝ)) (k : ℕ) : ℂ := if k = 0 then 0 else (h k).1
  let S := F '' D
  let V := Submodule.span ℂ S
  let T (d : ℕ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun x k => x (k * d)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have comm (a b : ℕ) (x : ℕ → ℂ) : T a (T b x) = T b (T a x) := by
    funext k
    exact congrArg x (Nat.mul_right_comm k a b)
  let _ : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (small.image F)
  have nz : V ≠ ⊥ := by
    have mem : F g ∈ V := Submodule.subset_span
      ⟨g, ⟨1, le_rfl, by simp⟩, rfl⟩
    intro h
    rw [h, Submodule.mem_bot] at mem
    have e := congrFun mem 1
    have sg := (g 1).property
    simp only [Finset.mem_insert, Finset.mem_singleton] at sg
    rcases sg with sg|sg <;> simp [F, sg] at e
  have shift (d : ℕ) (hd : 1 ≤ d) (h : ℕ → ({-1, 1} : Finset ℝ)) :
      T d (F h) = F (fun k => h (k * d)) := by
    funext k
    change F h (k * d) = _
    simp only [F, Nat.mul_eq_zero, Nat.ne_of_gt hd, or_false]
  have stable (d : ℕ) (hd : 1 ≤ d) : ∀ x ∈ V, T d x ∈ V := by
    suffices h : V ≤ V.comap (T d) from fun _ hx => h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    change T d (F (fun k => g (k * c))) ∈ V
    rw [shift d hd]
    exact Submodule.subset_span ⟨_, ⟨d * c, Nat.mul_pos hd hc, by simp [Nat.mul_assoc]⟩, rfl⟩
  obtain ⟨v, hv, hne, eig⟩ := joint T comm V nz stable
  have base : ∀ x ∈ S, x 0 = 0 ∧ (range x).Finite ∧
      ∀ m : ℕ, 1 ≤ m → ‖∑ k ∈ Finset.Icc 1 m, x k‖ ≤ C := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨by simp [F], ?_, ?_⟩
    · apply ((finite_range (fun z : ({-1, 1} : Finset ℝ) => (z.1 : ℂ))).insert 0).subset
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = 0
      · exact Or.inl (by simp [F, hi])
      · exact Or.inr ⟨g (i * c), by simp [F, hi]⟩
    · intro m hm
      have he : ∑ k ∈ Finset.Icc 1 m, F (fun i => g (i * c)) k =
          ((∑ k ∈ Finset.Icc 1 m, (g (k * c)).1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun k hk => if_neg (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
      rw [he, Complex.norm_real, Real.norm_eq_abs]
      exact bounded c hc m hm
  obtain ⟨v0, vfin, B, vbound⟩ := span_bounds S C base v hv
  have v1 : v 1 ≠ 0 := by
    intro h
    apply hne
    funext k
    cases k with
    | zero => exact v0
    | succ n =>
      obtain ⟨c, hc⟩ := eig (n + 1) (Nat.succ_pos n)
      have e := congrFun hc 1
      change v (1 * (n + 1)) = c * v 1 at e
      simpa only [one_mul, h, mul_zero, Pi.zero_apply] using e
  let u := fun n => v n / v 1
  have scaled (k d : ℕ) (hd : 1 ≤ d) : v (k * d) = u d * v k := by
    obtain ⟨c, hc⟩ := eig d hd
    have e := congrFun hc 1
    change v (1 * d) = c * v 1 at e
    rw [one_mul] at e
    have hc' : u d = c := (div_eq_iff v1).mpr e
    rw [hc']
    exact congrFun hc k
  refine ⟨u, div_self v1, ?_, ?_, ?_, B / ‖v 1‖, ?_⟩
  · apply (vfin.image (fun z => z / v 1)).subset
    rintro _ ⟨n, rfl⟩
    exact ⟨_, mem_range_self n, rfl⟩
  · intro n hn hu
    obtain ⟨b, hb, back⟩ := inverse_return g small recurs n hn
    have ret : T (n * b) v = v := by
      suffices hs : V ≤ (T (n * b)).eqLocus LinearMap.id from hs hv
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      change T (n * b) (F (fun k => g (k * d))) = F (fun k => g (k * d))
      rw [shift _ (Nat.mul_pos hn hb)]
      exact congrArg F (funext fun k => by rw [Nat.mul_right_comm k (n * b) d, back])
    have e := congrFun ret 1
    change v (1 * (n * b)) = v 1 at e
    rw [one_mul, Nat.mul_comm n b, scaled b n hn, hu, zero_mul] at e
    exact v1 e.symm
  · intro n m _ hm
    change v (n * m) / v 1 = u n * u m
    rw [scaled n m hm, mul_div_assoc, mul_comm]
  · intro m hm
    simp only [u, ← Finset.sum_div, norm_div]
    exact div_le_div_of_nonneg_right (vbound m hm) (norm_nonneg _)

/-- The finite-image completely multiplicative case only requires ordinary
partial sums. No condition is imposed on the value at zero. -/
def H1 : Prop :=
  ∀ u : ℕ → ℂ, u 1 = 1 → (range u).Finite →
    (∀ n : ℕ, 1 ≤ n → u n ≠ 0) →
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → u (n * m) = u n * u m) →
    ∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧ B < ‖∑ k ∈ Finset.Icc 1 m, u k‖

/-- For the remaining infinite orbits, every prefix must recur after
each positive multiplier with a uniformly bounded correction. -/
def H2 : Prop :=
  ∀ (f : ℕ → ({-1, 1} : Finset ℝ)),
    {h | ∃ d : ℕ, 1 ≤ d ∧ (fun k => f (k * d)) = h}.Infinite →
    (∀ N : ℕ, ∃ B : ℕ, ∀ a : ℕ, 1 ≤ a →
      ∃ b : ℕ, 1 ≤ b ∧ b ≤ B ∧ ∀ k ≤ N, f (k * (a * b)) = f k) →
    (∀ (g : ℕ → ({-1, 1} : Finset ℝ)) (p r M₀ : ℕ),
      2 ≤ p → 1 ≤ r →
      (∀ n : ℕ, 1 ≤ n → (g (p * n)).1 = (g p).1 * (g n).1) →
      (∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → (g (n + p ^ r)).1 = (g n).1) →
      ∃ N : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ σ : ({-1, 1} : Finset ℝ),
        M₀ < ((Finset.Icc 1 N).filter (fun k => (f (k * d)).1 ≠ σ.1 * (g k).1)).card) →
    ∀ C : ℝ, 0 < C →
      ∃ᵉ (d ≥ 1) (m ≥ 1), C < |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1|

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R3.H2 := by
  classical
  intro finiteCase infiniteCase f sep C hC
  obtain ⟨g, pre, recurs⟩ := extract f
  by_contra bad
  have bnd (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm : 1 ≤ m) :
      |∑ k ∈ Finset.Icc 1 m, (g (k * d)).1| ≤ C := by
    obtain ⟨t, ht, e⟩ := pre (m * d)
    have eq : (∑ k ∈ Finset.Icc 1 m, (g (k * d)).1) =
        ∑ k ∈ Finset.Icc 1 m, (f (k * (d * t))).1 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Nat.mul_assoc, e (k * d) (Nat.mul_le_mul_right d (Finset.mem_Icc.mp hk).2)]
    rw [eq]
    exact le_of_not_gt fun gt => bad ⟨d * t, Nat.mul_pos hd ht, m, hm, gt⟩
  by_cases small : {h | ∃ d : ℕ, 1 ≤ d ∧ (fun k => g (k * d)) = h}.Finite
  · obtain ⟨u, h1, hfin, hnz, hmul, B, bs⟩ := spectral g C small recurs bnd
    obtain ⟨m, hm, gt⟩ := finiteCase u h1 hfin hnz hmul B
    exact (bs m hm).not_gt gt
  · have no : ¬ (∃ᵉ (d ≥ 1) (m ≥ 1), C < |∑ k ∈ Finset.Icc 1 m, (g (k * d)).1|) := by
      rintro ⟨d, hd, m, hm, gt⟩
      exact (bnd d hd m hm).not_gt gt
    apply no
    refine infiniteCase g small recurs ?_ C hC
    intro y p r M hp hr hmul hper
    obtain ⟨N, hN⟩ := sep y p r M hp hr hmul hper
    refine ⟨N, ?_⟩
    intro d hd σ
    obtain ⟨t, ht, e⟩ := pre (N * d)
    have eq : ((Finset.Icc 1 N).filter (fun k => (g (k * d)).1 ≠ σ.1 * (y k).1)) =
        ((Finset.Icc 1 N).filter (fun k => (f (k * (d * t))).1 ≠ σ.1 * (y k).1)) := by
      apply Finset.filter_congr
      intro k hk
      rw [← Nat.mul_assoc, e (k * d) (Nat.mul_le_mul_right d (Finset.mem_Icc.mp hk).2)]
    rw [eq]
    exact hN (d * t) (Nat.mul_pos hd ht) σ

end OMA.R_Erdos67_erdos_67_R3_H2_R1
