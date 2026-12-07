import Proofs.A131617MovingDigits
import Proofs.A131617SparseExponents

/-! There is no constant L for which the first digits(k)+L places of 3^k always suffice. -/
namespace A131617DeepSuffix
open A131617SparseExponents

/-- Reinterpret n base-four places of x as decimal digits in the alphabet 0,1,2,3. -/
private def word : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x%4+10*word n (x/4)

private theorem word_lt (n x : ℕ) : word n x < 10^n := by
  induction n generalizing x with
  | zero => simp [word]
  | succ n ih =>
    rw [word,pow_succ]; have := ih (x/4); have := Nat.mod_lt x (by decide : 0 < 4); omega

private theorem word_inj (n x y : ℕ) (hx : x < 4^n) (hy : y < 4^n)
    (eq : word n x=word n y) : x=y := by
  induction n generalizing x y with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ n ih =>
    rw [word,word] at eq
    have mx := Nat.mod_lt x (by decide : 0 < 4)
    have my := Nat.mod_lt y (by decide : 0 < 4)
    have rest : word n (x/4)=word n (y/4) := by omega
    have rx : x/4 < 4^n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [pow_succ] using hx)
    have ry : y/4 < 4^n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [pow_succ] using hy)
    have := ih _ _ rx ry rest
    omega

private theorem word_digit (n x p : ℕ) : (word n x)/10^p%10 ≤ 3 := by
  induction n generalizing x p with
  | zero => simp [word]
  | succ n ih =>
    have mx := Nat.mod_lt x (by decide : 0 < 4)
    cases p with
    | zero => simp only [word,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left]; omega
    | succ p =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,word,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (show x%4 < 10 by omega),Nat.zero_add]
      exact ih _ _

private theorem padded_word_digit (n x p : ℕ) : (10*word n x)/10^p%10 ≤ 3 := by
  cases p with
  | zero => simp
  | succ p =>
    rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.mul_div_right _ (by decide : 0 < 10)]
    exact word_digit _ _ _

-- If two words use 0..3, a five in their difference would require an impossible addition carry.
private theorem difference_digit {w x y z p : ℕ} (hp : p < w)
    (e : y+z ≡ x [MOD 10^w]) (hx : x/10^p%10 ≤ 3) (hy : y/10^p%10 ≤ 3) :
    z/10^p%10 ≠ 5 := by
  have h : (y+z)/10^p%10 = x/10^p%10 := by
    rw [←position_mod (y+z) w p hp,show (y+z)%10^w=x%10^w from e,position_mod x w p hp]
  rw [Nat.add_div (by positivity : 0 < (10:ℕ)^p)] at h
  split at h <;> omega

/-- A short positive multiple of twice a unit has a w-place decimal residue with no five. -/
private theorem short_multiple (L s n : ℕ) (cop : n.Coprime 10)
    (enough : 10^L < 4^s) (lw : L ≤ s+1) :
    ∃ u : ℕ, 0 < u ∧ u < 10^(s+1-L) ∧ ∀ p < s+1, (2*n*u)/10^p%10 ≠ 5 := by
  let w := s+1
  let M := 10^w
  let B := 10^(w-L)
  change L ≤ w at lw
  have bpos : 0 < B := by dsimp [B]; positivity
  have mpos : 1 < M := Nat.one_lt_pow (by dsimp [w]; omega) (by decide)
  have splitM : M=10^L*B := by dsimp [M,B]; rw [←pow_add]; congr 1; omega
  obtain ⟨v,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime (cop.pow_right w) mpos
  have inverse : n*v ≡ 1 [MOD M] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt mpos] using inv
  let pre (x : Fin (4^s)) := (v*(5*word s x))%M
  have represent (x : Fin (4^s)) : (2*n)*pre x ≡ 10*word s x [MOD M] := by
    have e := (Nat.mod_modEq (v*(5*word s x)) M).mul_left (2*n)
    have f := inverse.mul_right (10*word s x)
    apply e.trans
    convert f using 1 <;> ring
  have wordBound (x : Fin (4^s)) : 10*word s x < M := by
    have h := word_lt s x
    change 10*word s x < 10^(s+1)
    rw [pow_succ']; omega
  have inj : Function.Injective pre := by
    intro x y e
    have eq := (represent x).symm.trans ((e ▸ represent y) : (2*n)*pre x ≡ 10*word s y [MOD M])
    have words : word s x=word s y := by
      change (10*word s x)%M=(10*word s y)%M at eq
      rw [Nat.mod_eq_of_lt (wordBound x),Nat.mod_eq_of_lt (wordBound y)] at eq
      omega
    exact Fin.ext (word_inj s x y x.isLt y.isLt words)
  let bin (x : Fin (4^s)) : Fin (10^L) :=
    ⟨pre x / B,(Nat.div_lt_iff_lt_mul bpos).2 (splitM ▸ Nat.mod_lt _ (by omega : 0 < M))⟩
  obtain ⟨x,y,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simpa using enough)
  have unequal : pre x ≠ pre y := fun e => ne (inj e)
  have sameBin : pre x / B=pre y / B := congrArg Fin.val same
  have make (x y : Fin (4^s)) (lt : pre y < pre x) (sameBin : pre x/B=pre y/B) :
      ∃ u, 0 < u ∧ u < B ∧ ∀ p < w, (2*n*u)/10^p%10 ≠ 5 := by
    let u := pre x-pre y
    have sum : pre y+u=pre x := by dsimp [u]; omega
    have dx := Nat.mod_add_div (pre x) B
    have dy := Nat.mod_add_div (pre y) B
    have rx := Nat.mod_lt (pre x) bpos
    rw [sameBin] at dx
    refine ⟨u,by dsimp [u];omega,by omega,?_⟩
    have e : 10*word s y + (2*n)*u ≡ 10*word s x [MOD M] := by
      apply ((represent y).symm.add_right _).trans
      rw [←Nat.mul_add,sum]
      exact represent x
    exact fun p hp => difference_digit hp e (padded_word_digit _ _ _) (padded_word_digit _ _ _)
  rcases lt_or_gt_of_ne unequal with h | h
  · exact make y x h sameBin.symm
  · exact make x y h sameBin

private theorem pure_suffix (u r : ℕ) : 3^(u*10^(r+2)) ≡ 1 [MOD 10^(r+3)] := by
  obtain ⟨z,hz⟩ := period r
  have h : 3^(10^(r+2)) ≡ 1 [MOD 10^(r+3)] := by
    rw [show r+2=2+r by omega,hz,show 3+r=r+3 by omega]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [Nat.mul_comm u,pow_mul]
  simpa only [one_pow] using h.pow u

private theorem empty_from_block (w t u : ℕ)
    (avoid : ∀ i < w, (u*A131617Stable.coefficient w)/10^i%10 ≠ 5) :
    let m := w+t+2
    ∀ p < m+1+w, 3^(u*10^m)/10^p%10 ≠ 5 := by
  let m := w+t+2
  let k := u*10^m
  change ∀ p < m+1+w, 3^k/10^p%10 ≠ 5
  intro p hp
  have suff : 3^k ≡ 1 [MOD 10^(m+1)] := pure_suffix u (w+t)
  by_cases low : p < m+1
  · rw [←position_mod _ (m+1) p low,show 3^k%10^(m+1)=1%10^(m+1) from suff,position_mod _ _ _ low]
    have := Nat.div_le_self 1 (10^p)
    have := Nat.mod_le (1/10^p) 10
    omega
  · obtain ⟨i,hi⟩ : ∃ i, p=(m+1)+i := ⟨p-(m+1),by omega⟩
    have iw : i < w := by omega
    have scale : A131617Stable.scale (w+t)=10^(m+1) := by
      dsimp [A131617Stable.scale,m]; rw [show w+t+2+1=(w+t)+3 by omega,pow_add 10 (w+t)]; ring
    have ex : 100*10^(w+t)*u=k := by dsimp [k,m]; rw [pow_add 10 (w+t)]; ring
    have block := A131617Stable.stable_block w t u
    rw [scale,ex] at block
    rw [hi,pow_add,←Nat.div_div_eq_div_mul,←position_mod _ w i iw,block,position_mod _ w i iw]
    exact avoid i iw

/-- For every v ≥ 1 a power with exponent below 10^(7v+4) avoids five in all its lowest 10v+5 places. -/
theorem quantitative_suffix (v : ℕ) (hv : 0 < v) :
    ∃ k : ℕ, 10^(5*v+3) ≤ k ∧ k < 10^(7*v+4) ∧
      ∀ p < 10*v+5, 3^k/10^p%10 ≠ 5 := by
  let w := 5*v+1
  let m := w+0+2
  obtain ⟨z,hz⟩ := A131617Stable.coefficient_unit w
  let n := 1+10*z
  have cop : n.Coprime 10 := (Nat.coprime_add_mul_left_left 1 10 z).2 (by decide)
  have many : (10:ℕ)^(3*v) < 4^(5*v) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 10^3 < 4^5) (by omega)
  obtain ⟨u,up,ub,ha⟩ := short_multiple (3*v) (5*v) n cop many (by omega)
  have mm : m=5*v+3 := by rfl
  have dl : w-3*v=2*v+1 := by dsimp [w];omega
  have room : m+1+w=10*v+5 := by dsimp [m,w];omega
  change u < 10^(w-3*v) at ub
  rw [dl] at ub
  refine ⟨u*10^m,?_,?_,?_⟩
  · rw [mm];exact Nat.le_mul_of_pos_left _ up
  · rw [show 7*v+4=(2*v+1)+m by omega,pow_add 10 (2*v+1) m]
    exact Nat.mul_lt_mul_of_pos_right ub (by positivity)
  · intro p hp
    apply empty_from_block w 0 u _ p (by change p < m+1+w; omega)
    intro i hi
    rw [hz,show u*(2*(1+10*z))=2*n*u by dsimp [n];ring]
    exact ha i hi

/-- No additive number of places beyond the exponent length suffices, even past an arbitrary cutoff. -/
theorem deeper_than_exponent (L K : ℕ) : ∃ k : ℕ, K < k ∧
    ∀ p < Nat.log 10 k+1+L, 3^k/10^p%10 ≠ 5 := by
  let v := L+K+1
  obtain ⟨k,lo,hi,avoid⟩ := quantitative_suffix v (by dsimp [v];omega)
  have big : K < k := by
    have h0 : K ≤ 5*v+3 := by dsimp [v];omega
    have h1 := Nat.lt_pow_self (n:=5*v+3) (by decide : 1 < 10)
    omega
  have len := Nat.log_lt_of_lt_pow (by omega : k ≠ 0) hi
  exact ⟨k,big,fun p hp => avoid p (by dsimp [v] at *;omega)⟩

end A131617DeepSuffix
