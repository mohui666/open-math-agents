import Mathlib
import Proofs.A131617SparseExponents

/-! Decimal block coordinates for exponents in each residue class modulo 500. -/
namespace A131617DecimalLift

def base : ℕ := 3^500

/-- The digits after dropping the four fixed low digits on an exponent class. -/
def tail (r n : ℕ) : ℕ := (3^r*base^n)/10000

/-- The unit coefficient at block width m. -/
def coefficient (m : ℕ) : ℕ := base^(10^m)/(10000*10^m)

theorem unit_expansion (m : ℕ) : ∃ z : ℕ,
    base^(10^m) = 1+10000*10^m*(1+10*z) := by
  induction m with
  | zero =>
    refine ⟨base/100000,?_⟩
    decide +kernel
  | succ m ih =>
    obtain ⟨z,h⟩ := ih
    obtain ⟨v,hv⟩ := A131617SparseExponents.linear (10000*10^m*(1+10*z)) 10
    refine ⟨z+100*10^m*(1+10*z)^2*v,?_⟩
    rw [pow_succ 10 m,pow_mul,h,hv]
    ring

private theorem coefficient_facts (m : ℕ) :
    base^(10^m) = 1+(10000*10^m)*coefficient m ∧ (coefficient m).Coprime 10 := by
  obtain ⟨z,h⟩ := unit_expansion m
  have pos : 1 < 10000*(10:ℕ)^m := by
    have powerPositive : 0 < (10:ℕ)^m := by positivity
    omega
  have val : coefficient m=1+10*z := by
    unfold coefficient
    rw [h,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt pos,Nat.zero_add]
  rw [val]
  exact ⟨h,(Nat.coprime_add_mul_left_left 1 10 z).2 (by decide)⟩

def slope (r s m : ℕ) : ℕ := (3^r*base^s)*coefficient m

theorem slope_unit (r s m : ℕ) : (slope r s m).Coprime 10 := by
  have three : Nat.Coprime 3 10 := by decide
  exact ((three.pow_left r).mul_left ((three.pow_left 500).pow_left s)).mul_left (coefficient_facts m).2

/-- The quadratic remainder retains the factor 10000 even at width zero. -/
theorem lift_exact (r s m t : ℕ) : ∃ z : ℕ,
    tail r (s+10^m*t) = tail r s + 10^m*(slope r s m*t + 10000*10^m*z) := by
  obtain ⟨v,hv⟩ := A131617SparseExponents.linear ((10000*10^m)*coefficient m) t
  refine ⟨(3^r*base^s)*(coefficient m)^2*v,?_⟩
  have e : 3^r*base^(s+10^m*t) = 3^r*base^s+10000*(10^m*(slope r s m*t+
      10000*10^m*((3^r*base^s)*(coefficient m)^2*v))) := by
    rw [pow_add base s,pow_mul,(coefficient_facts m).1,hv]
    unfold slope
    ring
  unfold tail
  rw [e,Nat.add_mul_div_left _ _ (by decide)]

/-- The next m decimal places form an arithmetic progression in the high exponent block. -/
theorem upper_block (r s m t : ℕ) :
    tail r (s+10^m*t)/10^m ≡ tail r s/10^m+slope r s m*t [MOD 10^m] := by
  obtain ⟨z,h⟩ := lift_exact r s m t
  rw [h,Nat.add_mul_div_left _ _ (by positivity)]
  rw [show tail r s/10^m+(slope r s m*t+10000*10^m*z)=
      (tail r s/10^m+slope r s m*t)+10^m*(10000*z) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem digit_fit (a b k : ℕ) (cop : b.Coprime 10) :
    ∃ t < 10, (a+b*t)%10=k%10 := by
  let f (t : Fin 10) : Fin 10 := ⟨(a+b*t)%10,Nat.mod_lt _ (by decide)⟩
  have inj : Function.Injective f := by
    intro t u h
    have h1 : a+b*t.val ≡ a+b*u.val [MOD 10] := congrArg Fin.val h
    have h2 := Nat.ModEq.cancel_left_of_coprime cop.symm (h1.add_left_cancel' a)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt t.isLt,Nat.mod_eq_of_lt u.isLt] using h2
  obtain ⟨t,e⟩ := Finite.injective_iff_surjective.mp inj ⟨k%10,Nat.mod_lt _ (by decide)⟩
  exact ⟨t,t.isLt,congrArg Fin.val e⟩

private theorem cover (r m x : ℕ) : ∃ s < 10^m, tail r s ≡ x [MOD 10^m] := by
  induction m generalizing x with
  | zero => exact ⟨0,by decide,Nat.modEq_one⟩
  | succ m ih =>
    let Q := 10^m
    have pos : 0 < Q := by dsimp [Q]; positivity
    obtain ⟨s,under,old⟩ := ih x
    change s < Q at under
    obtain ⟨t,small,fit⟩ := digit_fit (tail r s/Q) (slope r s m) (x/Q) (slope_unit r s m)
    obtain ⟨z,exp⟩ := lift_exact r s m t
    change tail r (s+Q*t)=tail r s+Q*(slope r s m*t+10000*Q*z) at exp
    have h : tail r s/Q+slope r s m*t+10000*Q*z ≡ x/Q [MOD 10] := by
      rw [show 10000*Q*z=10*(1000*Q*z) by ring,Nat.add_modulus_mul_modEq_iff]
      exact fit
    have eq := (h.mul_left' Q).add_left (x%Q)
    refine ⟨s+Q*t,?_,?_⟩
    · rw [pow_succ];change s+Q*t<Q*10
      calc
        s+Q*t < Q*(t+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
        _ ≤ Q*10 := Nat.mul_le_mul_left _ (by omega)
    · rw [pow_succ,exp]
      change tail r s+Q*(slope r s m*t+10000*Q*z) ≡ x [MOD Q*10]
      have parts : x%Q+Q*(tail r s/Q)=tail r s := by
        rw [← show (tail r s)%Q=x%Q from old,Nat.mod_add_div]
      calc
        _ = (x%Q+Q*(tail r s/Q))+Q*(slope r s m*t+10000*Q*z) := by rw [parts]
        _ = x%Q+Q*(tail r s/Q+slope r s m*t+10000*Q*z) := by ring
        _ ≡ x%Q+Q*(x/Q) [MOD Q*10] := eq
        _ = x := Nat.mod_add_div _ _

/-- Each choice of the first block of m exponent digits gives a different block of tail digits. -/
theorem block_bijection (r m : ℕ) : Function.Bijective
    (fun s : Fin (10^m) => (⟨tail r s%10^m,Nat.mod_lt _ (by positivity)⟩ : Fin (10^m))) := by
  let f (s : Fin (10^m)) : Fin (10^m) := ⟨tail r s%10^m,Nat.mod_lt _ (by positivity)⟩
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨s,hs,e⟩ := cover r m x
    refine ⟨⟨s,hs⟩,Fin.ext ?_⟩
    exact Eq.trans (show tail r s%10^m=x.val%10^m from e) (Nat.mod_eq_of_lt x.isLt)
  exact ⟨Finite.injective_iff_surjective.mpr sur,sur⟩

private theorem low_four (r s : ℕ) : (3^r*base^s)%10000=(3^r)%10000 := by
  have e : base ≡ 1 [MOD 10000] := by decide +kernel
  change 3^r*base^s ≡ 3^r [MOD 10000]
  simpa only [one_pow,Nat.mul_one] using (e.pow s).mul_left (3^r)

private theorem slope_coordinate (r s m : ℕ) : slope r s m =
    coefficient m*((3^r)%10000+10000*tail r s) := by
  have d := Nat.mod_add_div (3^r*base^s) 10000
  rw [low_four] at d
  change (3^r*base^s)*coefficient m=coefficient m*((3^r)%10000+10000*((3^r*base^s)/10000))
  rw [d,Nat.mul_comm]

/-- Equal slopes modulo 10^(m+4) force equality of m tail digits. -/
theorem slope_fiber (r s t m : ℕ)
    (same : slope r s (m+4) ≡ slope r t (m+4) [MOD 10^(m+4)]) :
    tail r s ≡ tail r t [MOD 10^m] := by
  rw [slope_coordinate,slope_coordinate] at same
  have cp := ((coefficient_facts (m+4)).2.pow_right (m+4)).symm
  have h := (Nat.ModEq.cancel_left_of_coprime cp same).add_left_cancel' ((3^r)%10000)
  rw [show (10:ℕ)^(m+4)=10000*10^m by rw [pow_add]; ring] at h
  exact Nat.ModEq.mul_left_cancel' (by decide : 10000 ≠ 0) h

end A131617DecimalLift
