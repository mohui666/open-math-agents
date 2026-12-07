import Proofs.A131617ThreeDigits

/-! Powers of three with repeated exponent digits and carries at negative offsets. -/
namespace A131617SignedExponents
open A131617SparseExponents

def repunit : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+10*repunit n

theorem repunit_value (m : ℕ) : 9*repunit m+1=10^m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repunit,pow_succ,←ih]; ring

private theorem repunit_add (i j : ℕ) :
    repunit (i+j)=repunit i+10^i*repunit j := by
  have a := repunit_value (i+j)
  have b := repunit_value i
  have c := repunit_value j
  rw [pow_add,←c] at a
  nlinarith

/-- Taking the quotient of a power by an integer gives a correction determined by its low residue. -/
theorem inverse_block (w t d u y : ℕ)
    (eqn : d*y = 3^(u*10^(w+t+2))) :
    let D := 10^(w+t+3)
    let q := d*(y%D)/D
    d*(y%D)=1+D*q ∧ q < d ∧
      q+d*(y/D) ≡ u*A131617Stable.coefficient w [MOD 10^w] := by
  let m := w+t+2
  let D := 10^(m+1)
  let q := d*(y%D)/D
  change d*(y%D)=1+D*q ∧ q < d ∧ q+d*(y/D) ≡ u*A131617Stable.coefficient w [MOD 10^w]
  have dp : 1 < D := Nat.one_lt_pow (by omega) (by decide)
  have positive : 0 < d := by
    by_contra! bad
    have hd : d=0 := by omega
    rw [hd,Nat.zero_mul] at eqn
    have : 0 < (3:ℕ)^(u*10^(w+t+2)) := by positivity
    omega
  have scale : d*y=d*(y%D)+D*(d*(y/D)) := by
    calc
      _ = d*(y%D+D*(y/D)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have baseLow := A131617ThreeDigits.inherit_suffix 0 u m (by dsimp [m];omega)
  simp only [Nat.zero_add,pow_zero] at baseLow
  have rest : d*(y%D)%D=1 := by
    change 3^(u*10^m)%D=1%D at baseLow
    rw [Nat.mod_eq_of_lt dp,←eqn,scale,Nat.add_mul_mod_self_left] at baseLow
    exact baseLow
  have block := A131617ThreeDigits.shifted_block w t 0 u
  simp only [Nat.zero_add,pow_zero,Nat.one_mul] at block
  change (3^(u*10^m)/D)%10^w=(1/D+u*A131617Stable.coefficient w)%10^w at block
  rw [Nat.div_eq_of_lt dp,Nat.zero_add,←eqn,scale,Nat.add_mul_div_left _ _ (by omega)] at block
  refine ⟨?_,?_,block⟩
  · have e := Nat.mod_add_div (d*(y%D)) D
    rw [rest] at e
    exact e.symm
  · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).2
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by omega)) positive

private def repPower (M : ℕ) : ℕ → ℕ
  | 0 => 1%M
  | n+1 => strictNat (repPower M n) fun x => (3*x^10)%M

private theorem repPower_eq (M n : ℕ) : repPower M n ≡ 3^(repunit n) [MOD M] := by
  induction n with
  | zero => exact Nat.mod_modEq _ _
  | succ n ih =>
    rw [repPower,strict_eq,repunit,pow_add,pow_one,Nat.mul_comm 10 _,pow_mul]
    exact (Nat.mod_modEq _ _).trans ((ih.pow 10).mul_left 3)

private def boundedRow (m : ℕ) := allBelow (fun a =>
    decide (a*repunit m ≤ 91) || fast 50 ((repPower (10^150) m)^a%10^150)) 10

private theorem bounded_checks : allBelow boundedRow 24=true := by decide +kernel
private theorem tail_checks :
    allBelow (fun a => a==0 || fast 8 ((repPower (10^23) 23)^a%10^23)) 9=true := by decide +kernel

private theorem from_rep_test {w m a fuel : ℕ}
    (h : fast fuel ((repPower (10^w) m)^a%10^w)=true) :
    ∃ p < w, 3^(a*repunit m)/10^p%10=5 := by
  obtain ⟨p,hit⟩ := fast_place _ _ h
  have small : p < w := by
    by_contra! bad
    have e := (Nat.mod_lt ((repPower (10^w) m)^a) (by positivity : 0 < (10:ℕ)^w)).trans_le
      (Nat.pow_le_pow_right (by decide) bad)
    simp [Nat.div_eq_of_lt e] at hit
  have eq := (repPower_eq (10^w) m).pow a
  rw [←pow_mul, Nat.mul_comm (repunit m) a] at eq
  rw [show (repPower (10^w) m)^a%10^w=3^(a*repunit m)%10^w from eq,position_mod _ _ _ small] at hit
  exact ⟨p,small,hit⟩

/-- Any higher digits are allowed above the last 23 copies of a digit from 1 to 8. -/
theorem repeated_suffix (a z : ℕ) (ha : 0 < a) (h8 : a < 9) :
    5 ∈ Nat.digits 10 (3^(a*repunit 23+z*10^23)) := by
  have row := all_get tail_checks h8
  change (a==0 || fast 8 ((repPower (10^23) 23)^a%10^23))=true at row
  rw [show (a==0)=false by simp [Nat.ne_of_gt ha],Bool.false_or] at row
  obtain ⟨p,hp,hit⟩ := from_rep_test row
  exact inherit_position _ _ _ p (by decide) (by omega) hit

private abbrev C : ℕ := 5069328008084427865522
private abbrev V : ℕ := 5023109336028142621840

private theorem read_coefficient (w c : ℕ)
    (h : tenPower (10^(w+3)*10^w) (w+2) = 1+10^(w+3)*c) :
    A131617Stable.coefficient w ≡ c [MOD 10^w] := by
  obtain ⟨z,hz⟩ := seed_as_power (w+2) (10^(w+3)) (10^w) c h
  have ef : 100*10^w = 10^(w+2) := by rw [pow_add 10 w]; ring
  have df : A131617Stable.scale w = 10^(w+3) := by unfold A131617Stable.scale; rw [pow_add 10 w]; ring
  have one : 1 < (10:ℕ)^(w+3) := Nat.one_lt_pow (by omega) (by decide)
  unfold A131617Stable.coefficient
  rw [ef,df,hz,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt one,Nat.zero_add]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem coefficient22 : A131617Stable.coefficient 22 ≡ C [MOD 10^22] :=
  read_coefficient 22 C (by decide +kernel)

private theorem triple_block (w t u y : ℕ)
    (eqn : 3*y=3^(u*10^(w+t+2))) :
    2+3*(y/10^(w+t+3)) ≡ u*A131617Stable.coefficient w [MOD 10^w] := by
  let D := 10^(w+t+3)
  let q := 3*(y%D)/D
  obtain ⟨carry,small,block⟩ := inverse_block w t 3 u y eqn
  change 3*(y%D)=1+D*q at carry
  change q < 3 at small
  change q+3*(y/D) ≡ u*A131617Stable.coefficient w [MOD 10^w] at block
  have dm : D ≡ 1 [MOD 3] := by
    dsimp [D]
    simpa only [one_pow] using (show (10:ℕ) ≡ 1 [MOD 3] by decide).pow (w+t+3)
  have eq3 : (1+D*q)%3=(1+q)%3 := by
    change 1+D*q ≡ 1+q [MOD 3]
    simpa only [Nat.one_mul] using (dm.mul_right q).add_left 1
  have rem := congrArg (fun n : ℕ => n%3) carry
  change (3*(y%D))%3=(1+D*q)%3 at rem
  rw [Nat.mul_mod_right,eq3] at rem
  have q2 : q = 2 := by
    have enum : ∀ a : Fin 3, a.val=0 ∨ a.val=1 ∨ a.val=2 := by decide
    have vals := enum ⟨q,small⟩
    change q=0 ∨ q=1 ∨ q=2 at vals
    rcases vals with h | h | h
    · rw [h] at rem; contradiction
    · rw [h] at rem; contradiction
    · exact h
  exact q2 ▸ block

/-- For all m ≥ 24, the all-nines exponent has a five exactly at place m+22. -/
theorem nines_digit (t : ℕ) :
    3^(10^(24+t)-1)/10^(24+t+22)%10=5 := by
  let m := 22+t+2
  let D := 10^(m+1)
  let y := 3^(10^m-1)
  have mm : m=24+t := by dsimp [m];omega
  have eqn : 3*y = 3^(1*10^(22+t+2)) := by
    change 3*3^(10^m-1)=3^(1*10^m)
    rw [one_mul,←pow_succ']
    congr 1
    have h : 0 < (10:ℕ)^m := by positivity
    omega
  have block := triple_block 22 t 1 y eqn
  change 2+3*(y/D) ≡ 1*A131617Stable.coefficient 22 [MOD 10^22] at block
  have unit : ∀ n : ℕ, 1*n=n := Nat.one_mul
  have sum := block.trans ((show 1*A131617Stable.coefficient 22 ≡ C [MOD 10^22] by
    simpa only [unit] using coefficient22).trans (by decide : C ≡ 2+3*V [MOD 10^22]))
  have cp : Nat.Coprime (10^22) 3 := (show Nat.Coprime 10 3 by decide).pow_left 22
  have high := Nat.ModEq.cancel_left_of_coprime cp (sum.add_left_cancel' 2)
  have place : (y/D)/10^21%10=5 := by
    rw [←position_mod (y/D) 22 21 (by decide),show (y/D)%10^22=V%10^22 from high]
    decide +kernel
  rw [←mm,show m+22=(m+1)+21 by omega,pow_add 10 (m+1) 21,←Nat.div_div_eq_div_mul]
  exact place

/-- Every decimal repdigit exponent above 91 gives a power containing five. -/
theorem repdigits (a m : ℕ) (ha : 0 < a) (hb : a < 10) (big : 91 < a*repunit m) :
    5 ∈ Nat.digits 10 (3^(a*repunit m)) := by
  by_cases short : m < 24
  · have row0 : boundedRow m=true := all_get bounded_checks short
    unfold boundedRow at row0
    have row := all_get row0 hb
    change (decide (a*repunit m ≤ 91) || fast 50 ((repPower (10^150) m)^a%10^150))=true at row
    rw [decide_eq_false (by omega),Bool.false_or] at row
    obtain ⟨p,_,h⟩ := from_rep_test row
    exact mem_of_place _ p h
  by_cases digit : a < 9
  · have e : a*repunit m=a*repunit 23+(a*repunit (m-23))*10^23 := by
      calc
        _ = a*repunit (23+(m-23)) := by rw [show 23+(m-23)=m by omega]
        _ = _ := by rw [repunit_add]; ring
    rw [e]
    exact repeated_suffix a _ ha digit
  · have nine : a=9 := by omega
    have e : a*repunit m=10^m-1 := by rw [nine]; have h:=repunit_value m;omega
    rw [e,show m=24+(m-24) by omega]
    exact mem_of_place _ _ (nines_digit (m-24))

private abbrev P : ℕ := 10^26
private abbrev K : ℕ := 31485069328008084427865522

private theorem c26 : A131617Stable.coefficient 26 ≡ K [MOD P] :=
  read_coefficient 26 K (by decide +kernel)

private theorem digit_of_block {x v w j fuel : ℕ}
    (e : x/10^j ≡ v [MOD 10^w]) (h : fast fuel (v%10^w)=true) :
    5 ∈ Nat.digits 10 x := by
  obtain ⟨p,hit⟩ := fast_place _ _ h
  have hp : p < w := by
    by_contra! bad
    have small := (Nat.mod_lt v (by positivity : 0 < (10:ℕ)^w)).trans_le
      (Nat.pow_le_pow_right (by decide) bad)
    simp [Nat.div_eq_of_lt small] at hit
  rw [←show (x/10^j)%10^w=v%10^w from e,position_mod _ _ _ hp,
    Nat.div_div_eq_div_mul,←pow_add] at hit
  exact mem_of_place _ _ hit

private def zeroValue (b : ℕ) := b*repunit 26*K
private def nineValue (b : ℕ) := (((b*repunit 26+1)*K + (P-2))*66666666666666666666666667)%P

private theorem zero_checks : allBelow (fun b => b==0 || fast 9 (zeroValue b%P)) 10=true := by
  decide +kernel
private theorem nine_checks : allBelow (fun b =>
    decide (2+3*nineValue b ≡ (b*repunit 26+1)*K [MOD P]) && fast 9 (nineValue b%P)) 9=true := by
  decide +kernel

/-- Arbitrary prefix, 26 copies of a nonzero digit, then at least 28 zeros. -/
theorem zero_run (b z t : ℕ) (pos : 0 < b) (hb : b < 10) :
    5 ∈ Nat.digits 10 (3^((b*repunit 26+z*P)*10^(26+t+2))) := by
  let u := b*repunit 26+z*P
  have low : u ≡ b*repunit 26 [MOD P] := Nat.add_mul_mod_self_right _ _ _
  have row := all_get zero_checks hb
  change (b==0 || fast 9 (zeroValue b%P))=true at row
  rw [show (b==0)=false by simp [Nat.ne_of_gt pos],Bool.false_or] at row
  have block := A131617ThreeDigits.shifted_block 26 t 0 u
  have den : 1 < (10:ℕ)^(26+t+3) := Nat.one_lt_pow (by omega) (by decide)
  simp only [Nat.zero_add,pow_zero,Nat.one_mul,Nat.div_eq_of_lt den] at block
  have e : 3^(u*10^(26+t+2))/10^(26+t+3) ≡ u*A131617Stable.coefficient 26 [MOD P] := block
  exact digit_of_block (e.trans (low.mul c26)) row

/-- Arbitrary prefix, 26 copies of a digit below nine, then at least 28 nines. -/
theorem nine_run (b z t : ℕ) (hb : b < 9) :
    5 ∈ Nat.digits 10 (3^((b*repunit 26+z*P+1)*10^(26+t+2)-1)) := by
  let u := b*repunit 26+z*P+1
  let y := 3^(u*10^(26+t+2)-1)
  have positive : 0 < u*10^(26+t+2) := Nat.mul_pos (by dsimp [u]; omega) (by positivity)
  have power : 3*y=3^(u*10^(26+t+2)) := by
    dsimp [y]
    rw [←pow_succ',Nat.sub_add_cancel positive]
  have block := triple_block 26 t u y power
  have low : u ≡ b*repunit 26+1 [MOD P] :=
    (show b*repunit 26+z*P ≡ b*repunit 26 [MOD P] from Nat.add_mul_mod_self_right _ _ _).add_right 1
  have row := all_get nine_checks hb
  change (decide (2+3*nineValue b ≡ (b*repunit 26+1)*K [MOD P]) && fast 9 (nineValue b%P))=true at row
  rw [Bool.and_eq_true] at row
  obtain ⟨identity,hit⟩ := row
  have e := (block.trans (low.mul c26)).trans (of_decide_eq_true identity).symm
  have cp : Nat.Coprime P 3 := (show Nat.Coprime 10 3 by decide).pow_left 26
  have reduced := Nat.ModEq.cancel_left_of_coprime cp (e.add_left_cancel' 2)
  exact digit_of_block reduced hit

/-- Decimal concatenation of three constant-digit runs, starting at the units digit. -/
def threeRuns (a b c i j h : ℕ) : ℕ :=
  a*repunit i+10^i*b*repunit j+10^(i+j)*c*repunit h

theorem three_runs_numerator (a b c i j h : ℕ) :
    (9:ℤ)*(threeRuns a b c i j h : ℕ) =
    -(a:ℤ)+((a:ℤ)-b)*10^i+((b:ℤ)-c)*10^(i+j)+(c:ℤ)*10^(i+j+h) := by
  have E (m : ℕ) : (9:ℤ)*(repunit m:ℕ)+1=10^m := by exact_mod_cast repunit_value m
  simp only [threeRuns,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_add 10 (i+j) h,pow_add 10 i j]
  linear_combination (a:ℤ)*E i + 10^i*(b:ℤ)*E j + 10^i*10^j*(c:ℤ)*E h

/-- Concatenate digit/runcount pairs, least significant run first. -/
def expand : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,m)::xs => a*repunit m+10^m*expand xs

private theorem split_run (b m l z : ℕ) (hl : l ≤ m) :
    ∃ q, b*repunit m+10^m*z=b*repunit l+q*10^l := by
  obtain ⟨s,hs⟩ : ∃ s, m=l+s := ⟨m-l,by omega⟩
  subst m
  exact ⟨b*repunit s+10^s*z,by rw [repunit_add,pow_add];ring⟩

private theorem nines_tail (m z : ℕ) :
    9*repunit m+10^m*z = (z+1)*10^m-1 := by
  have h := repunit_value m
  have e : 9*repunit m+10^m*z+1=(z+1)*10^m := by
    calc
      _ = (9*repunit m+1)+z*10^m := by ring
      _ = _ := by rw [h];ring
  omega

private theorem expanded_cons (xs : List (ℕ × ℕ)) (a m : ℕ) (ad : a < 10) (ml : 28 ≤ m)
    (valid : ∀ x ∈ xs, x.1 < 10 ∧ 28 ≤ x.2)
    (positive : 0 < expand ((a,m)::xs)) :
    5 ∈ Nat.digits 10 (3^(expand ((a,m)::xs))) := by
  induction xs generalizing a m with
  | nil =>
    simp only [expand,Nat.mul_zero,Nat.add_zero] at positive ⊢
    have pos : 0 < a := by
      by_contra! h
      have az : a=0 := by omega
      simp [az] at positive
    have huge : 1000 ≤ 10^m :=
      (show (1000:ℕ) ≤ 10^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ m))
    have value := repunit_value m
    have big : 91 < a*repunit m := by
      have le : repunit m ≤ a*repunit m := by
        simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (repunit m) (show 1 ≤ a from pos))
      omega
    exact repdigits a m pos ad big
  | cons x xs ih =>
    obtain ⟨b,n⟩ := x
    obtain ⟨bd,nl⟩ := valid (b,n) (by simp)
    have rest : ∀ y ∈ xs, y.1 < 10 ∧ 28 ≤ y.2 := fun y hy => valid y (List.mem_cons_of_mem _ hy)
    by_cases same : a=b
    · subst b
      have combine : expand ((a,m)::(a,n)::xs)=expand ((a,m+n)::xs) := by
        simp only [expand,repunit_add,pow_add]; ring
      rw [combine] at positive ⊢
      exact ih a (m+n) ad (by omega) rest positive
    · obtain ⟨z,split⟩ := split_run b n 26 (expand xs) (by omega)
      by_cases az : a=0
      · subst a
        have bp : 0 < b := by omega
        simp only [expand,Nat.zero_mul,Nat.zero_add] at *
        rw [split,Nat.mul_comm (10^m)]
        have em : m=26+(m-28)+2 := by omega
        have hit := zero_run b z (m-28) bp bd
        rw [←em] at hit
        exact hit
      by_cases an : a=9
      · subst a
        change 5 ∈ Nat.digits 10 (3^(9*repunit m+10^m*(b*repunit n+10^n*expand xs)))
        rw [split,nines_tail]
        have em : m=26+(m-28)+2 := by omega
        have hit := nine_run b z (m-28) (by omega)
        rw [←em] at hit
        exact hit
      change 5 ∈ Nat.digits 10 (3^(a*repunit m+10^m*expand ((b,n)::xs)))
      obtain ⟨q,cut⟩ := split_run a m 23 (expand ((b,n)::xs)) (by omega)
      rw [cut]
      exact repeated_suffix a q (by omega) (by omega)

/-- Repeating each digit of any positive decimal input at least 28 times guarantees a five. -/
theorem digit_inflation (xs : List (ℕ × ℕ))
    (valid : ∀ x ∈ xs, x.1 < 10 ∧ 28 ≤ x.2) (positive : 0 < expand xs) :
    5 ∈ Nat.digits 10 (3^(expand xs)) := by
  cases xs with
  | nil => simp [expand] at positive
  | cons x xs =>
    obtain ⟨a,m⟩ := x
    obtain ⟨ad,ml⟩ := valid (a,m) (by simp)
    exact expanded_cons xs a m ad ml (fun y hy => valid y (List.mem_cons_of_mem _ hy)) positive

end A131617SignedExponents
