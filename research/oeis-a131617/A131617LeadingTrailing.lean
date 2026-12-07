import Proofs.A131617DecimalLift
import Proofs.A131617SparseExponents

/-! Arithmetic underlying the joint leading/trailing digit estimates. -/
namespace A131617LeadingTrailing
open A131617DecimalLift

/-- Removing high input digits preserves as many output digits. -/
theorem low_lift (r s b t : ℕ) :
    tail r (s+10^b*t) ≡ tail r s [MOD 10^b] := by
  obtain ⟨z,h⟩ := lift_exact r s b t
  rw [h]
  exact Nat.add_mul_mod_self_left _ _ _

/-- The two block widths may differ at an odd conductor. -/
theorem rectangular_block (r s b l t : ℕ) (h : l ≤ b) :
    tail r (s+10^b*t)/10^b ≡ tail r s/10^b+slope r s b*t [MOD 10^l] :=
  (upper_block r s b t).of_dvd (pow_dvd_pow 10 h)

/-- On a shorter high block each fixed low residue realizes every output exactly once. -/
theorem high_permutation (r s b l : ℕ) (h : l ≤ b) : Function.Bijective
    (fun t : Fin (10^l) =>
      (⟨tail r (s+10^b*t.val)/10^b%10^l,Nat.mod_lt _ (by positivity)⟩ : Fin (10^l))) := by
  apply Finite.injective_iff_bijective.mp
  intro x y eq
  have mid : tail r (s+10^b*x.val)/10^b ≡ tail r (s+10^b*y.val)/10^b [MOD 10^l] :=
    congrArg Fin.val eq
  have e := ((rectangular_block r s b l x.val h).symm.trans mid).trans
    (rectangular_block r s b l y.val h)
  have c := Nat.ModEq.cancel_left_of_coprime ((slope_unit r s b).pow_right l).symm
    (e.add_left_cancel' (tail r s/10^b))
  apply Fin.ext
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using c

def allowedDigits : List ℕ := [0,1,2,3,4,6,7,8,9]

/-- Number of ordered pairs of allowed digits agreeing modulo d. -/
def energy (d : ℕ) : ℕ := (allowedDigits.map (fun x =>
  (allowedDigits.filter (fun y => y%d=x%d)).length)).sum

theorem mask_energies : energy 2=41 ∧ energy 5=17 ∧ energy 10=9 := by decide +kernel

/-- Uniform energy on every nontrivial fiber of multiplication by ten. -/
theorem mask_energy_le (s : ℕ) (hs : s ∣ 10) (h : 1 < s) : energy s ≤ 41 := by
  have le := Nat.le_of_dvd (by decide : 0 < 10) hs
  interval_cases s <;> decide

/-- Exponents with the same low m+3 places agree in the low m+4 places of their powers. -/
theorem power_class (m x y : ℕ) (same : x ≡ y [MOD 10^(m+3)]) :
    3^x ≡ 3^y [MOD 10^(m+4)] := by
  let P := 10^(m+3)
  let M := 10^(m+4)
  have per : 3^P ≡ 1 [MOD M] := by
    obtain ⟨z,h⟩ := A131617SparseExponents.period (m+1)
    change 3^(10^(m+3)) ≡ 1 [MOD 10^(m+4)]
    rw [show m+3=2+(m+1) by omega,h,show 3+(m+1)=m+4 by omega]
    exact Nat.add_mul_mod_self_left _ _ _
  have low (n : ℕ) : 3^n ≡ 3^(n%P) [MOD M] := by
    calc
      3^n = 3^(n%P)*(3^P)^(n/P) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 3^(n%P)*1^(n/P) [MOD M] := (per.pow _).mul_left _
      _ = 3^(n%P) := by simp
  have eq : x%P=y%P := same
  exact (low x).trans (eq ▸ (low y).symm)

/-- The rational comparison used for neighborhoods of relative digit radius one percent. -/
theorem edit_cost :
    (506:ℕ)^3*101^2000*1800^20*501^2000*500^4*9^1994 <
      25^3*100^2000*500^2000*10^1994 := by decide +kernel

end A131617LeadingTrailing
