import Proofs.A131617SignedExponents

/-! Repetition of a padded decimal block and the boundary expansion for a list of runs. -/
namespace A131617PeriodicBlocks
open A131617SignedExponents

/-- Concatenate n copies of a block of width w, allowing leading zeros in each copy. -/
def repeated (a w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => a+10^w*repeated a w n

theorem numerator (a w n : ℕ) :
    (10^w-1)*repeated a w n+a=a*10^(w*n) := by
  have pos : 0 < (10:ℕ)^w := by positivity
  have one : (10:ℕ)^w-1+1=10^w := by omega
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    simp only [repeated,Nat.mul_succ,pow_add]
    calc
      _ = (10^w-1+1)*a+10^w*((10^w-1)*repeated a w n) := by ring
      _ = 10^w*((10^w-1)*repeated a w n+a) := by rw [one];ring
      _ = _ := by rw [ih];ring

theorem inherited_five (a w n p : ℕ) (hw : 2 ≤ w) (hp : p ≤ w)
    (hit : 3^a/10^p%10=5) : 5 ∈ Nat.digits 10 (3^(repeated a w (n+1))) := by
  change 5 ∈ Nat.digits 10 (3^(a+10^w*repeated a w n))
  rw [Nat.mul_comm (10^w)]
  exact A131617SparseExponents.inherit_position a _ w p hw (by omega) hit

/-- A wide block above a small five-free base has a fixed moving block for all n≥2. -/
theorem moving_block (a w t n : ℕ) (small : 3^a < 10^(w+t+3)) :
    (3^(repeated a (w+t+2) (n+2))/10^(w+t+3)) % 10^w =
      (3^a*a*A131617Stable.coefficient w)%10^w := by
  let u := repeated a (w+t+2) (n+1)
  have r : repeated a (w+t+2) (n+2)=a+u*10^(w+t+2) := by
    simp only [repeated,u,Nat.mul_comm]
  have eq : u ≡ a [MOD 10^w] := by
    change a+10^(w+t+2)*repeated a (w+t+2) n ≡ a [MOD 10^w]
    rw [show w+t+2=w+(t+2) by omega,pow_add,Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [r,A131617ThreeDigits.shifted_block,Nat.div_eq_of_lt small,Nat.zero_add]
  exact (eq.mul_left (3^a)).mul_right _

/-- A finite modular root gives the exact residue of every repeated block. -/
theorem root_readout (a w n M g h : ℕ)
    (base : g^(10^w-1) ≡ 3 [MOD M]) (inv : g*h ≡ 1 [MOD M]) :
    3^(repeated a w n) ≡ (g^(10^(w*n))*h)^a [MOD M] := by
  let k := repeated a w n
  calc
    3^k ≡ (g^(10^w-1))^k [MOD M] := (base.pow k).symm
    _ ≡ (g^(10^w-1))^k*(g*h)^a [MOD M] := by
      simpa only [one_pow,Nat.mul_one] using ((inv.pow a).mul_left ((g^(10^w-1))^k)).symm
    _ = (g^(10^(w*n))*h)^a := by
      rw [← pow_mul,mul_pow,←Nat.mul_assoc,←pow_add,show (10^w-1)*k+a=a*10^(w*n) from numerator a w n,
        Nat.mul_comm a _,pow_mul,mul_pow]


/-- Once a modular inverse-root digit is reached, every possible higher prefix preserves it. -/
theorem stable_suffix (a w n z p e g h : ℕ) (large : 2 ≤ w*n) (place : p ≤ w*n)
    (root : g^(10^w-1) ≡ 3 [MOD 10^(p+1)])
    (inverse : g*h ≡ 1 [MOD 10^(p+1)])
    (generator : g ≡ 3^e [MOD 10^(p+1)]) :
    3^(repeated a w n+z*10^(w*n)) ≡ h^a [MOD 10^(p+1)] := by
  obtain ⟨t,ht⟩ : ∃ t, w*n=2+t := ⟨w*n-2,by omega⟩
  obtain ⟨c,expansion⟩ := A131617SparseExponents.period t
  have cycle : 3^(10^(w*n)) ≡ 1 [MOD 10^(p+1)] := by
    rw [ht,expansion]
    exact (show 1+10^(3+t)*c ≡ 1 [MOD 10^(3+t)] from Nat.add_mul_mod_self_left _ _ _).of_dvd
      (pow_dvd_pow 10 (by omega))
  have atRoot : g^(10^(w*n)) ≡ 1 [MOD 10^(p+1)] := by
    have first := generator.pow (10^(w*n))
    have swap : (3^e)^(10^(w*n))=(3^(10^(w*n)))^e := by
      rw [←pow_mul 3 e (10^(w*n)),←pow_mul 3 (10^(w*n)) e,Nat.mul_comm e _]
    rw [swap] at first
    simpa only [one_pow] using first.trans (cycle.pow e)
  have periodic := root_readout a w n _ g h root inverse
  have pure : 3^(repeated a w n) ≡ h^a [MOD 10^(p+1)] := by
    simpa only [Nat.one_mul] using periodic.trans ((atRoot.mul_right h).pow a)
  rw [pow_add 3,Nat.mul_comm z _,pow_mul]
  simpa only [one_pow,Nat.mul_one] using pure.mul (cycle.pow z)

/-- Current run digit minus the next run digit, at their shared boundary. -/
def boundaries (previous : ℤ) : List (ℕ × ℕ) → ℤ
  | [] => previous
  | (a,m)::xs => previous-(a:ℤ)+10^m*boundaries a xs

theorem runs_numerator (xs : List (ℕ × ℕ)) (previous : ℤ) :
    boundaries previous xs=previous+9*(expand xs : ℕ) := by
  induction xs generalizing previous with
  | nil => simp [boundaries,expand]
  | cons pair xs ih =>
    rcases pair with ⟨a,m⟩
    have rep : (9:ℤ)*(repunit m : ℕ)+1=10^m := by exact_mod_cast repunit_value m
    simp only [boundaries,expand,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ih]
    linear_combination -(a:ℤ)*rep


/-- For a good remainder, only positions strictly below an existing five need direct checks. -/
theorem row_from_finite (r p : ℕ) (hit : 3^r/10^p%10=5)
    (small : ∀ a j : ℕ, 0<a → a<10 → r<10^j → 2≤j → j<p →
      5 ∈ Nat.digits 10 (3^(r+a*10^j))) :
    ∀ a j : ℕ, 0<a → a<10 → r<10^j → 2≤j → 5 ∈ Nat.digits 10 (3^(r+a*10^j)) := by
  intro a j ha hb hr hj
  by_cases lt : j<p
  · exact small a j ha hb hr hj lt
  exact A131617SparseExponents.inherit_position r a j p hj (by omega) hit

/-- Exact short affine readout used before the full modular product in a finite row. -/
theorem affine_row (r a t w : ℕ) (hw : w ≤ 3+t) :
    3^(r+a*10^(2+t))/10^(3+t) ≡
      3^r/10^(3+t)+3^r*a*(3^(10^(2+t))/10^(3+t)) [MOD 10^w] := by
  let D := (10:ℕ)^(3+t)
  have hd : 1<D := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨c,base⟩ := A131617SparseExponents.period t
  change 3^(10^(2+t))=1+D*c at base
  have coef : 3^(10^(2+t))/D=c := by
    rw [base,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hd,Nat.zero_add]
  obtain ⟨z,expansion⟩ := A131617SparseExponents.linear (D*c) a
  have form : 3^(r+a*10^(2+t))=3^r+D*(3^r*a*c+D*(3^r*c^2*z)) := by
    rw [pow_add 3 r,Nat.mul_comm a (10^(2+t)),pow_mul,base,expansion];ring
  change 3^(r+a*10^(2+t))/D ≡ 3^r/D+3^r*a*(3^(10^(2+t))/D) [MOD 10^w]
  rw [form,coef,Nat.add_mul_div_left _ _ (by omega),←Nat.add_assoc]
  exact (show 3^r/D+3^r*a*c+D*(3^r*c^2*z) ≡ 3^r/D+3^r*a*c [MOD D] from
    Nat.add_mul_mod_self_left _ _ _).of_dvd (pow_dvd_pow 10 hw)

end A131617PeriodicBlocks
