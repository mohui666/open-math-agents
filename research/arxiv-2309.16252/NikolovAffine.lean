import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Testing relator lifts through an abelian kernel

Motivation: Left to Solve arxiv-2309.16252, team notes 2409038 and 2410161.
This is a criterion for one marked quotient, not a proof of Conjecture A.
-/

namespace NikolovAffine

open FreeGroup

variable {G Q I J : Type*} [Group G] [Group Q] (p : G →* Q)
    (x : I → G) (r : J → FreeGroup I)

/-- Choose an arbitrary left perturbation of the marked generators. -/
def ev (a : I → p.ker) : FreeGroup I →* G :=
  lift (fun i => (a i : G) * x i)

lemma proj (a : I → p.ker) (w : FreeGroup I) :
    p (ev p x a w) = p (lift x w) := by
  suffices e : p.comp (ev p x a) = p.comp (lift x) from DFunLike.congr_fun e w
  apply FreeGroup.ext_hom
  intro i
  simp [ev, show p (a i) = 1 from (a i).property]

variable (ab : ∀ a b : p.ker, Commute (a : G) (b : G))

include ab in
/-- The ternary product of three lifts is again a homomorphism. -/
theorem affine (a b : I → p.ker) (w : FreeGroup I) :
    ev p x (a * b) w = ev p x a w * (lift x w)⁻¹ * ev p x b w := by
  let f := ev p x a
  let g := ev p x b
  let t := lift x
  let h : FreeGroup I →* G :=
    { toFun := fun u => f u * (t u)⁻¹ * g u
      map_one' := by simp
      map_mul' := by
        intro u v
        have hv : f v * (t v)⁻¹ ∈ p.ker := by
          simp [MonoidHom.mem_ker, f, t, proj]
        have hu : (t u)⁻¹ * g u ∈ p.ker := by
          simp [MonoidHom.mem_ker, g, t, proj]
        have swap : (f v * (t v)⁻¹) * ((t u)⁻¹ * g u) =
            ((t u)⁻¹ * g u) * (f v * (t v)⁻¹) := ab ⟨_, hv⟩ ⟨_, hu⟩
        change f (u * v) * (t (u * v))⁻¹ * g (u * v) =
          (f u * (t u)⁻¹ * g u) * (f v * (t v)⁻¹ * g v)
        rw [f.map_mul, t.map_mul, g.map_mul, mul_inv_rev]
        calc
          _ = f u * ((f v * (t v)⁻¹) * ((t u)⁻¹ * g u)) * g v := by group
          _ = _ := by rw [swap]; group }
  have e : ev p x (a * b) = h := by
    apply FreeGroup.ext_hom
    intro i
    change ev p x (a * b) (of i) = f (of i) * (t (of i))⁻¹ * g (of i)
    simp [ev, f, g, t, mul_assoc]
  exact DFunLike.congr_fun e w

/-- The change of the relators relative to the base lift, in kernel coordinates. -/
def delta (a : I → p.ker) (j : J) : p.ker :=
  ⟨ev p x a (r j) * (lift x (r j))⁻¹, by simp [MonoidHom.mem_ker, proj]⟩

def linear (ab : ∀ a b : p.ker, Commute (a : G) (b : G)) :
    (I → p.ker) →* (J → p.ker) where
  toFun := delta p x r
  map_one' := by
    funext j
    apply Subtype.ext
    change ev p x 1 (r j) * (lift x (r j))⁻¹ = 1
    simp [ev]
  map_mul' a b := by
    funext j
    apply Subtype.ext
    change ev p x (a * b) (r j) * (lift x (r j))⁻¹ =
      (ev p x a (r j) * (lift x (r j))⁻¹) * (ev p x b (r j) * (lift x (r j))⁻¹)
    rw [affine p x ab]
    group


/-- The base residual is a kernel tuple because the relations hold downstairs. -/
def base (hr : ∀ j, p (lift x (r j)) = 1) (j : J) : p.ker :=
  ⟨lift x (r j), hr j⟩

/-- No restriction on the number of generators or relators is needed. -/
theorem lift_iff (ab : ∀ a b : p.ker, Commute (a : G) (b : G))
    (hr : ∀ j, p (lift x (r j)) = 1) :
    (∃ y : I → G, (∀ i, p (y i) = p (x i)) ∧ ∀ j, lift y (r j) = 1) ↔
      (base p x r hr)⁻¹ ∈ (linear p x r ab).range := by
  constructor
  · rintro ⟨y, hy, he⟩
    let a : I → p.ker := fun i =>
      ⟨y i * (x i)⁻¹, by simp [MonoidHom.mem_ker, hy]⟩
    have e : ev p x a = lift y := by
      apply FreeGroup.ext_hom
      intro i
      simp [ev, a]
    refine ⟨a, ?_⟩
    funext j
    apply Subtype.ext
    change ev p x a (r j) * (lift x (r j))⁻¹ = (lift x (r j))⁻¹
    rw [e, he, one_mul]
  · rintro ⟨a, ha⟩
    refine ⟨fun i => (a i : G) * x i, fun i => ?_, fun j => ?_⟩
    · simp [show p (a i) = 1 from (a i).property]
    · have h := congrArg Subtype.val (congrFun ha j)
      change ev p x a (r j) * (lift x (r j))⁻¹ = (lift x (r j))⁻¹ at h
      exact mul_right_cancel (h.trans (one_mul _).symm)

/-- One separating character tested at a generating set excludes all lifts. -/
theorem obstruct (ab : ∀ a b : p.ker, Commute (a : G) (b : G))
    (hr : ∀ j, p (lift x (r j)) = 1)
    {C : Type*} [Group C] (χ : (J → p.ker) →* C)
    (S : Set (I → p.ker)) (gen : Subgroup.closure S = ⊤)
    (nontrivial : χ (base p x r hr) ≠ 1)
    (tests : ∀ a ∈ S, χ (delta p x r a) = 1) :
    ¬ ∃ y : I → G, (∀ i, p (y i) = p (x i)) ∧ ∀ j, lift y (r j) = 1 := by
  intro h
  obtain ⟨a, ha⟩ := (lift_iff p x r ab hr).mp h
  have le : Subgroup.closure S ≤ (χ.comp (linear p x r ab)).ker :=
    (Subgroup.closure_le _).mpr (fun b hb => tests b hb)
  have eq : χ (linear p x r ab a) = 1 := le (by rw [gen]; trivial)
  rw [ha, χ.map_inv, inv_eq_one] at eq
  exact nontrivial eq

end NikolovAffine

/- The origin and column values below are inputs from six_check.py. The
   following proofs check both coordinate obstructions on the full affine
   spans. The identification with the finite group is computed separately. -/
namespace NikolovAffine.Cert

abbrev V := BitVec 10

def colsA : List V := [3, 0, 496, 0, 893, 845, 653, 51, 499, 51]
def colsB : List V := [323, 92, 287, 261, 323, 409, 0, 156, 0, 192]

def residual (b : V) (xs : List V) := xs.foldr (· ^^^ ·) b

theorem pairA (xs : List V) (h : ∀ v ∈ xs, v ∈ colsA) :
    let z := residual 443 xs
    z[2] ≠ z[3] ∧ z[6] ≠ z[8] := by
  have check : ∀ v ∈ colsA, v[2] = v[3] ∧ v[6] = v[8] := by decide
  induction xs with
  | nil => decide
  | cons v xs ih =>
    have hv := check v (h v (by simp))
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simpa only [residual, List.foldr_cons, BitVec.getElem_xor, hv.1, hv.2,
      ne_eq, Bool.xor_right_inj] using ht

theorem pairB (xs : List V) (h : ∀ v ∈ xs, v ∈ colsB) :
    let z := residual 980 xs
    z[3] ≠ z[4] ∧ z[9] = true := by
  have check : ∀ v ∈ colsB, v[3] = v[4] ∧ v[9] = false := by decide
  induction xs with
  | nil => decide
  | cons v xs ih =>
    have hv := check v (h v (by simp))
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simpa only [residual, List.foldr_cons, BitVec.getElem_xor, hv.1, hv.2,
      ne_eq, Bool.xor_right_inj, Bool.false_xor] using ht

end NikolovAffine.Cert
