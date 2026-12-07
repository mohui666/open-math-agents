import OMAReductions.R_oeis_a131617_R2
import Mathlib

/-! An arbitrary single decimal term above a remainder from 0 to 91.
The modular tables and moving-block proof are checked by the kernel. -/
namespace A131617SmallRemainder

private abbrev P : ℕ := 10^65

private abbrev C : ℕ := 72716601826712349001982311284857649343931485069328008084427865522

private def D (t : ℕ) : ℕ := 10^(68+t)

-- Evaluating a residue before passing it to a second arithmetic operation keeps the kernel replay small.

def strictNat {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | n+1 => f (n+1)

theorem strict_eq {α : Type} (v : ℕ) (f : ℕ → α) : strictNat v f = f v := by
  cases v <;> rfl

def tenPower (m : ℕ) : ℕ → ℕ
  | 0 => 3 % m
  | i+1 => strictNat (tenPower m i) fun x => x^10 % m

theorem tenPower_spec (m i : ℕ) : tenPower m i = 3^(10^i) % m := by
  induction i with
  | zero => simp [tenPower]
  | succ i ih =>
    rw [tenPower, strict_eq, ih, pow_succ 10 i, pow_mul]
    exact (Nat.mod_modEq _ _).pow 10

lemma linear (x n : ℕ) : ∃ z : ℕ, (1+x)^n = 1+n*x+x^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨n+z+z*x, by rw [pow_succ,hz]; ring⟩

private theorem seed : tenPower (10^68*P) 67 = 1+10^68*C := by decide +kernel

private theorem lift_seed (x A B c : ℕ) (h : x % (A*B) = 1+A*c) :
    ∃ z : ℕ, x = 1+A*(c+B*z) := by
  refine ⟨x/(A*B), ?_⟩
  calc
    x = x % (A*B) + (A*B)*(x/(A*B)) := (Nat.mod_add_div _ _).symm
    _ = 1+A*(c+B*(x/(A*B))) := by rw [h]; ring

theorem seed_as_power (i A B c : ℕ) (h : tenPower (A*B) i = 1+A*c) :
    ∃ z : ℕ, 3^(10^i) = 1+A*(c+B*z) :=
  lift_seed _ A B c ((tenPower_spec _ i).symm.trans h)

private theorem expansion (t : ℕ) : ∃ z : ℕ,
    3^(10^(67+t)) = 1+D t*(C+P*z) := by
  induction t with
  | zero =>
    exact seed_as_power (67+0) (D 0) P C seed
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    let v := C+P*z
    obtain ⟨s,hs⟩ := linear (D t*v) 10
    have hd : D t = 10*P*(100*10^t) := by unfold D; rw [pow_add]; ring
    have hstep : D (t+1) = 10*D t := by unfold D; rw [← Nat.add_assoc, pow_succ]; ring
    refine ⟨z+(100*10^t)*v^2*s, ?_⟩
    rw [← Nat.add_assoc, pow_succ, pow_mul, hz]
    change (1+D t*v)^10 = _
    rw [hs,hstep,hd]
    dsimp [v]
    ring

private theorem shifted (t u r : ℕ) (hr : 3^r < D t) :
    (3^(r+u*10^(67+t)) / D t) % P = (3^r*u*C) % P := by
  obtain ⟨z,hz⟩ := expansion t
  let v := C+P*z
  obtain ⟨s,hs⟩ := linear (D t*v) u
  have hd : D t = P*(1000*10^t) := by unfold D; rw [pow_add]; ring
  have hp : 3^(r+u*10^(67+t)) = 3^r+D t*(3^r*u*C+P*(3^r*(u*z+(1000*10^t)*v^2*s))) := by
    rw [pow_add, Nat.mul_comm u _, pow_mul, hz]
    change 3^r*(1+D t*v)^u = _
    rw [hs,hd]; dsimp [v]; ring
  have positive : 0 < D t := by unfold D; positivity
  rw [hp,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt hr,Nat.zero_add,
    Nat.add_mul_mod_self_left]

private def has5 : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x => x % 10 == 5 || strictNat (x/10) (has5 n)

private theorem place_of_has5 (w x : ℕ) (h : has5 w x = true) :
    ∃ i < w, x/10^i%10 = 5 := by
  induction w generalizing x with
  | zero => simp [has5] at h
  | succ w ih =>
    rw [has5, strict_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using (beq_iff_eq.mp h)⟩
    · obtain ⟨i,hi,hd⟩ := ih _ h
      exact ⟨i+1, by omega, by simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd⟩

theorem mem_of_place (x j : ℕ) (h : x/10^j%10=5) : 5 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero,Nat.div_one] at h
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    apply List.mem_cons_of_mem _
    apply ih
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h

private theorem mem_of_window (x p w : ℕ) (h : has5 w (x/10^p % 10^w) = true) :
    5 ∈ Nat.digits 10 x := by
  obtain ⟨i,hi,hd⟩ := place_of_has5 _ _ h
  obtain ⟨s, hs⟩ : ∃ s, w=i+(s+1) := ⟨w-i-1,by omega⟩
  have hv : 10 ∣ (10 : ℕ)^(s+1) := ⟨10^s,by rw [pow_succ']⟩
  apply mem_of_place x (p+i)
  rwa [hs,pow_add 10 i,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hv,
    Nat.div_div_eq_div_mul,← pow_add] at hd

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem all_get {f : ℕ → Bool} {n i : ℕ} (h : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases e : i=n
    · simpa only [e] using h.1
    · exact ih h.2 (by omega)

def walk (m : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, i, x => f i x && strictNat (x^10 % m) (walk m f n (i+1))

private def res (m x a : ℕ) : ℕ := x^a % m

private theorem res_eq (m a i : ℕ) : res m (tenPower m i) a ≡ 3^(a*10^i) [MOD m] := by
  unfold res
  rw [tenPower_spec,Nat.mul_comm a,pow_mul]
  exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).pow a)

private def shiftedCheck : Bool := allBelow (fun r => allBelow
  (fun b => b == 0 || has5 65 (3^r*b*C % P)) 10) 92

private theorem shifted_cert : shiftedCheck = true := by decide +kernel

private def mask : ℕ := 335173757878058375007578773505897645058116516618323502538254169446818109239249525498925785002517830962168525031682916269296035191478368061101911649987712546845231264599802482157250257224142757989464961351752301003338115684751380526193361647667978159740400728608866209087859781579935093238726609895456

private def chunkHit (z : ℕ) : Bool := (mask >>> z) % 2 == 1

private theorem chunk_table : ∀ z : Fin 1000, chunkHit z.val = true → has5 3 z.val = true := by
  decide +kernel

def fast : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x => chunkHit (x%1000) || (x >= 1000 && strictNat (x/1000) (fast n))

theorem position_mod (x w i : ℕ) (hi : i < w) :
    (x % 10^w) / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨s,hs⟩ : ∃ s, w=i+(s+1) := ⟨w-i-1,by omega⟩
  have hd : 10 ∣ (10 : ℕ)^(s+1) := ⟨10^s,by rw [pow_succ']⟩
  rw [hs,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd]

theorem fast_place (n x : ℕ) (h : fast n x = true) : ∃ i, x / 10^i % 10 = 5 := by
  induction n generalizing x with
  | zero => simp [fast] at h
  | succ n ih =>
    rw [fast,strict_eq,Bool.or_eq_true] at h
    rcases h with h | h
    · have hit := chunk_table ⟨x%1000,Nat.mod_lt _ (by decide)⟩ h
      obtain ⟨i, hi, hd⟩ := place_of_has5 _ _ hit
      exact ⟨i, (position_mod x 3 i hi).symm.trans hd⟩
    · rw [Bool.and_eq_true] at h
      obtain ⟨i,hi⟩ := ih (x/1000) h.2
      refine ⟨3+i,?_⟩
      simpa only [Nat.div_div_eq_div_mul, pow_add, show (10:ℕ)^3=1000 by decide] using hi

private theorem fast_suffix (x w j : ℕ) (h : (fast 54 ((x%10^w)/10^j) || fast 54 (x%10^w)) = true) :
    5 ∈ Nat.digits 10 x := by
  have somePos : ∃ p, (x%10^w)/10^p%10 = 5 := by
    rw [Bool.or_eq_true] at h
    rcases h with high | low
    · obtain ⟨p,hp⟩ := fast_place _ _ high
      exact ⟨j+p,by simpa only [pow_add,Nat.div_div_eq_div_mul] using hp⟩
    · exact fast_place _ _ low
  obtain ⟨p,hp⟩ := somePos
  have hlt : p < w := by
    by_contra! bad
    have hx : x%10^w < 10^p := (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) bad)
    simp [Nat.div_eq_of_lt hx] at hp
  apply mem_of_place x p
  rwa [position_mod x w p hlt] at hp

private abbrev M : ℕ := 10^160

private def pairCheck (i x j y : ℕ) : Bool :=
  if j < i then true else allBelow (fun a => a == 0 || strictNat (res M x a) fun low =>
    (decide (2 ≤ j) && fast 54 (low % 10^j)) || allBelow (fun b => decide (a*10^i+b*10^j ≤ 91) || strictNat (low * res M y b % M)
      (fun v => fast 54 (v/10^j) || fast 54 v)) 10) 10

private def rectangle (start count : ℕ) : Bool :=
  strictNat (tenPower M start) (walk M (fun i x => walk M (pairCheck i x) 92 0 3) count start)

private theorem shifted_hit {r b : ℕ} (hr : r ≤ 91) (hb : 0 < b) (hb' : b < 10) :
    has5 65 (3^r*b*C % P) = true := by
  have h0 := shifted_cert
  unfold shiftedCheck at h0
  have h1 := all_get h0 (show r < 92 by omega)
  have h := all_get h1 hb'
  change (b == 0 || has5 65 (3^r*b*C % P)) = true at h
  simpa [Nat.ne_of_gt hb] using h

private theorem prefix_small {r t : ℕ} (hr : r ≤ 91) : 3^r < D t := by
  calc
    3^r ≤ 3^91 := Nat.pow_le_pow_right (by decide) hr
    _ < 10^68 := by decide
    _ ≤ D t := Nat.pow_le_pow_right (by decide) (show 68 ≤ 68+t by omega)

theorem shifted_low_block (t u r b : ℕ) (hr : r ≤ 91) (hb : 0 < b) (hb' : b < 10)
    (hu : u ≡ b [MOD 10^65]) : 5 ∈ Nat.digits 10 (3^(r+u*10^(67+t))) := by
  apply mem_of_window _ (68+t) 65
  change has5 65 ((3^(r+u*10^(67+t)) / D t) % P) = true
  rw [shifted t u r (prefix_small hr), ((hu.mul_left (3^r)).mul_right C : 3^r*u*C % P = 3^r*b*C % P)]
  exact shifted_hit hr hb hb'

private def offsetRow (j : ℕ) : Bool :=
  strictNat (tenPower M j) fun y => allBelow (fun r => allBelow (fun b =>
    decide (r+b*10^j ≤ 91) || strictNat (3^r * res M y b % M)
      (fun v => fast 54 (v/10^j) || fast 54 v)) 10) 92

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem offset_rows (j : ℕ) (hj : j < 67) : offsetRow j = true := by
  interval_cases j <;> decide +kernel

theorem small_remainder (r b j : ℕ) (hr : r ≤ 91) (hb : 0 < b) (hb' : b < 10)
    (hk : 91 < r+b*10^j) : 5 ∈ Nat.digits 10 (3^(r+b*10^j)) := by
  by_cases hj : 67 ≤ j
  · obtain ⟨t,rfl⟩ : ∃ t, j=67+t := ⟨j-67,by omega⟩
    exact shifted_low_block t b r b hr hb hb' (Nat.ModEq.refl _)
  · have row := offset_rows j (by omega)
    unfold offsetRow at row
    rw [strict_eq] at row
    have h1 := all_get (n:=92) (i:=r) row (by omega)
    have h := all_get (n:=10) (i:=b) h1 hb'
    change (decide (r+b*10^j ≤ 91) || strictNat _ _) = true at h
    simp only [decide_eq_false (Nat.not_le_of_gt hk), Bool.false_or,strict_eq] at h
    have he := (res_eq M b j).mul_left (3^r)
    change (3^r*res M (tenPower M j) b)%M = (3^r*3^(b*10^j))%M at he
    rw [← pow_add] at he
    rw [he] at h
    exact fast_suffix _ 160 j h

-- Keep each finite kernel reduction to one row of the rectangle.

end A131617SmallRemainder

theorem OMA.solution : OMA.R_oeis_a131617_R2.H1 := A131617SmallRemainder.small_remainder
