import OMAStatements.S_oeis_a131617
import Mathlib

/-! Powers of three whose exponents have at most two nonzero decimal digits. -/
namespace A131617SparseExponents

private abbrev P : ℕ := 10^65
private abbrev C : ℕ := 72716601826712349001982311284857649343931485069328008084427865522
private def D (t : ℕ) : ℕ := 10^(68+t)

-- Evaluating a residue before passing it to a second arithmetic operation keeps the kernel replay small.
private def strictNat {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | n+1 => f (n+1)
private theorem strict_eq {α : Type} (v : ℕ) (f : ℕ → α) : strictNat v f = f v := by
  cases v <;> rfl

private def tenPower (m : ℕ) : ℕ → ℕ
  | 0 => 3 % m
  | i+1 => strictNat (tenPower m i) fun x => x^10 % m

private theorem tenPower_spec (m i : ℕ) : tenPower m i = 3^(10^i) % m := by
  induction i with
  | zero => simp [tenPower]
  | succ i ih =>
    rw [tenPower, strict_eq, ih, pow_succ 10 i, pow_mul]
    exact (Nat.mod_modEq _ _).pow 10

private lemma linear (x n : ℕ) : ∃ z : ℕ, (1+x)^n = 1+n*x+x^2*z := by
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

private theorem seed_as_power (i A B c : ℕ) (h : tenPower (A*B) i = 1+A*c) :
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

/-- A moving block also works after adding a small exponent r. -/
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

/-- Every prescribed moving-window width can miss all fives even for a multiplier ending in one. -/
theorem fixed_window_miss (w t : ℕ) (hw : 0 < w) (hroom : w ≤ 68+t) :
    ∃ u < 10^w, u % 10 = 1 ∧ (3^(u*10^(67+t)) / 10^(68+t)) % 10^w = 2 := by
  obtain ⟨z,hz⟩ := expansion t
  let q := (C-2)/20 + (P/20)*z
  let n := 1+10*q
  have coef : C+P*z = 2*n := by dsimp [n,q,C,P]; ring
  have cop : n.Coprime 10 := (Nat.coprime_add_mul_left_left 1 10 q).2 (by decide)
  have ten : 10 ≤ (10:ℕ)^w := by
    simpa using (Nat.pow_le_pow_right (n:=10) (by decide) (show 1 ≤ w by omega))
  obtain ⟨u,hu,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime (cop.pow_right w) (by omega : 1 < 10^w)
  have e : n*u ≡ 1 [MOD 10^w] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < 10^w)] using inv
  have dv : 10 ∣ (10:ℕ)^w := dvd_pow_self 10 (by omega)
  have red := e.of_dvd dv
  have one : n ≡ 1 [MOD 10] := by dsimp [n]; exact Nat.add_mul_mod_self_left _ _ _
  have last : u % 10 = 1 := by
    have h := (one.mul_right u).symm.trans red
    simpa [Nat.ModEq] using h
  refine ⟨u,hu,last,?_⟩
  obtain ⟨a,ha⟩ := linear (D t*(C+P*z)) u
  have ex : 3^(u*10^(67+t)) = 1+D t*(u*(C+P*z)+D t*(C+P*z)^2*a) := by
    rw [Nat.mul_comm u,pow_mul,hz,ha]; ring
  have one_lt : 1 < D t := by unfold D; exact Nat.one_lt_pow (by omega) (by decide)
  change (3^(u*10^(67+t))/D t)%10^w = 2
  rw [ex,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt one_lt,Nat.zero_add]
  obtain ⟨s,hs⟩ : 10^w ∣ D t := pow_dvd_pow 10 hroom
  rw [hs,show 10^w*s*(C+P*z)^2*a=10^w*(s*(C+P*z)^2*a) by ring,Nat.add_mul_mod_self_left,coef]
  have eq := e.mul_right 2
  change n*u*2 % 10^w = (1*2) % 10^w at eq
  simpa only [show u*(2*n)=n*u*2 by ring,Nat.one_mul,Nat.mod_eq_of_lt (by omega : 2 < 10^w)] using eq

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

private theorem mem_of_place (x j : ℕ) (h : x/10^j%10=5) : 5 ∈ Nat.digits 10 x := by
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

private def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

private theorem all_get {f : ℕ → Bool} {n i : ℕ} (h : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases e : i=n
    · simpa only [e] using h.1
    · exact ih h.2 (by omega)

private def walk (m : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, i, x => f i x && strictNat (x^10 % m) (walk m f n (i+1))

private theorem walk_get {m : ℕ} {f : ℕ → ℕ → Bool} {n i j : ℕ}
    (h : walk m f n i (tenPower m i) = true) (lo : i ≤ j) (hi : j < i+n) :
    f j (tenPower m j) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [walk,strict_eq,Bool.and_eq_true] at h
    by_cases e : i=j
    · simpa only [e] using h.1
    · apply ih (i := i+1) _ (by omega) (by omega)
      simpa only [tenPower, strict_eq] using h.2

private def res (m x a : ℕ) : ℕ := x^a % m

private theorem res_eq (m a i : ℕ) : res m (tenPower m i) a ≡ 3^(a*10^i) [MOD m] := by
  unfold res
  rw [tenPower_spec,Nat.mul_comm a,pow_mul]
  exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).pow a)

private def clusterCheck : Bool := allBelow (fun g => allBelow (fun a => allBelow
  (fun b => a == 0 || has5 65 ((a+b*10^g)*C % P)) 10) 10) 66
private theorem cluster_cert : clusterCheck = true := by decide +kernel

private def shiftedCheck : Bool := allBelow (fun r => allBelow
  (fun b => b == 0 || has5 65 (3^r*b*C % P)) 10) 92
private theorem shifted_cert : shiftedCheck = true := by decide +kernel

private def lowCheck : Bool := walk (10^92) (fun i x => allBelow (fun a =>
  decide (a*10^i ≤ 91) || has5 92 (res (10^92) x a)) 10) 67 0 3
private theorem low_cert : lowCheck = true := by decide +kernel

-- Bit z records whether the three-place block z has a five (leading zeros are harmless).
private def mask : ℕ := 335173757878058375007578773505897645058116516618323502538254169446818109239249525498925785002517830962168525031682916269296035191478368061101911649987712546845231264599802482157250257224142757989464961351752301003338115684751380526193361647667978159740400728608866209087859781579935093238726609895456
private def chunkHit (z : ℕ) : Bool := (mask >>> z) % 2 == 1
private theorem chunk_table : ∀ z : Fin 1000, chunkHit z.val = true → has5 3 z.val = true := by
  decide +kernel

private def fast : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x => chunkHit (x%1000) || (x >= 1000 && strictNat (x/1000) (fast n))

private theorem position_mod (x w i : ℕ) (hi : i < w) :
    (x % 10^w) / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨s,hs⟩ : ∃ s, w=i+(s+1) := ⟨w-i-1,by omega⟩
  have hd : 10 ∣ (10 : ℕ)^(s+1) := ⟨10^s,by rw [pow_succ']⟩
  rw [hs,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd]

private theorem period (t : ℕ) : ∃ z : ℕ, 3^(10^(2+t)) = 1+10^(3+t)*z := by
  induction t with
  | zero => exact ⟨3^100/1000, by decide⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨s,hs⟩ := linear (10^(3+t)*z) 10
    refine ⟨z+10^(2+t)*z^2*s, ?_⟩
    rw [← Nat.add_assoc, pow_succ, pow_mul, hz, hs]
    rw [show 3+(t+1)=(3+t)+1 by omega,pow_succ 10 (3+t)]
    rw [show 3+t=(2+t)+1 by omega,pow_succ 10 (2+t)]
    ring

private theorem inherit_position (r a j p : ℕ) (hj : 2 ≤ j) (hp : p < j+1)
    (hd : 3^r/10^p%10=5) : 5 ∈ Nat.digits 10 (3^(r+a*10^j)) := by
  obtain ⟨t,rfl⟩ : ∃ t, j=2+t := ⟨j-2,by omega⟩
  obtain ⟨z,hz⟩ := period t
  have h : 3^(10^(2+t)) ≡ 1 [MOD 10^(3+t)] := by
    rw [hz]; exact Nat.add_mul_mod_self_left _ _ _
  have he : 3^(r+a*10^(2+t)) ≡ 3^r [MOD 10^(3+t)] := by
    rw [pow_add 3 r, Nat.mul_comm a (10^(2+t)), pow_mul]
    simpa only [one_pow,Nat.mul_one] using (h.pow a).mul_left (3^r)
  have hp' : p < 3+t := by omega
  apply mem_of_place _ p
  rw [← position_mod _ (3+t) p hp',show _ % 10^(3+t) = _ from he,position_mod _ (3+t) p hp']
  exact hd

private theorem fast_place (n x : ℕ) (h : fast n x = true) : ∃ i, x / 10^i % 10 = 5 := by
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

private theorem clip (g : ℕ) : 10^g ≡ 10^(min g 65) [MOD P] := by
  by_cases h : g ≤ 65
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]
    obtain ⟨s,hs⟩ : ∃ s, g=65+s := ⟨g-65,by omega⟩
    rw [hs,pow_add]
    simp [Nat.ModEq,P]

private theorem cluster_hit {a b : ℕ} (ha : 0 < a) (ha' : a < 10) (hb : b < 10) (g : ℕ) :
    has5 65 ((a+b*10^g)*C % P) = true := by
  have h0 := cluster_cert
  unfold clusterCheck at h0
  have h1 := all_get h0 (show min g 65 < 66 by omega)
  have h2 := all_get h1 ha'
  have h := all_get h2 hb
  have hc := ((Nat.ModEq.refl a).add ((clip g).mul_left b)).mul_right C
  change (a == 0 || has5 65 ((a+b*10^(min g 65))*C % P)) = true at h
  rw [show (a==0)=false by simp [Nat.ne_of_gt ha], Bool.false_or] at h
  exact (congrArg (has5 65) hc).trans h

private theorem shifted_hit {r b : ℕ} (hr : r ≤ 91) (hb : 0 < b) (hb' : b < 10) :
    has5 65 (3^r*b*C % P) = true := by
  have h0 := shifted_cert
  unfold shiftedCheck at h0
  have h1 := all_get h0 (show r < 92 by omega)
  have h := all_get h1 hb'
  change (b == 0 || has5 65 (3^r*b*C % P)) = true at h
  simpa [Nat.ne_of_gt hb] using h

private theorem low_hit {a i : ℕ} (ha : a < 10) (hi : i < 67) (hr : 91 < a*10^i) :
    has5 92 (3^(a*10^i) % 10^92) = true := by
  have h0 := low_cert
  unfold lowCheck at h0
  have h1 := walk_get (m:=10^92) (i:=0) (n:=67) (j:=i) (f := fun i x => allBelow (fun a => decide (a*10^i ≤ 91) || has5 92 (res (10^92) x a)) 10) h0 (Nat.zero_le _) (by omega)
  have h := all_get h1 ha
  change (decide (a*10^i ≤ 91) || has5 92 (res (10^92) (tenPower (10^92) i) a)) = true at h
  have he := res_eq (10^92) a i
  change (tenPower (10^92) i)^a % 10^92 % 10^92 = _ at he
  rw [Nat.mod_mod] at he
  simp only [decide_eq_false (Nat.not_le_of_gt hr), Bool.false_or] at h
  unfold res at h
  rw [he] at h
  exact h


private theorem prefix_small {r t : ℕ} (hr : r ≤ 91) : 3^r < D t := by
  calc
    3^r ≤ 3^91 := Nat.pow_le_pow_right (by decide) hr
    _ < 10^68 := by decide
    _ ≤ D t := Nat.pow_le_pow_right (by decide) (show 68 ≤ 68+t by omega)

/-- Exponent digits above the first 65 multiplier places may be arbitrary. -/
theorem sparse_low_block (t u a b g : ℕ) (ha : 0 < a) (ha' : a < 10) (hb : b < 10)
    (hu : u ≡ a+b*10^g [MOD 10^65]) : 5 ∈ Nat.digits 10 (3^(u*10^(67+t))) := by
  have hs := shifted t u 0 (prefix_small (r:=0) (by decide))
  simp only [pow_zero, Nat.zero_add, Nat.one_mul] at hs
  apply mem_of_window _ (68+t) 65
  change has5 65 ((3^(u*10^(67+t)) / D t) % P) = true
  rw [hs, (hu.mul_right C : u*C % P = (a+b*10^g)*C % P)]
  exact cluster_hit ha ha' hb g

/-- A bounded additive offset permits all higher digits of the exponent above the moving block. -/
theorem shifted_low_block (t u r b : ℕ) (hr : r ≤ 91) (hb : 0 < b) (hb' : b < 10)
    (hu : u ≡ b [MOD 10^65]) : 5 ∈ Nat.digits 10 (3^(r+u*10^(67+t))) := by
  apply mem_of_window _ (68+t) 65
  change has5 65 ((3^(r+u*10^(67+t)) / D t) % P) = true
  rw [shifted t u r (prefix_small hr), ((hu.mul_left (3^r)).mul_right C : 3^r*u*C % P = 3^r*b*C % P)]
  exact shifted_hit hr hb hb'

private theorem same_low (r b t : ℕ) :
    3^(r+b*10^(92+t)) ≡ 3^r [MOD 10^92] := by
  obtain ⟨z,hz⟩ := expansion (25+t)
  rw [show 67+(25+t)=92+t by omega] at hz
  have hd : D (25+t) = 10^92 * (10*10^t) := by
    unfold D
    rw [show 68+(25+t)=92+(1+t) by omega, pow_add 10 92, pow_add 10 1, pow_one]
  have hu : 3^(10^(92+t)) ≡ 1 [MOD 10^92] := by
    rw [hz,hd,Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [pow_add,Nat.mul_comm b,pow_mul]
  simpa only [one_pow,Nat.mul_one] using (hu.pow b).mul_left (3^r)

private theorem rectangle_at {a b i j s n : ℕ} (hcheck : rectangle s n = true)
    (hapos : 0 < a) (ha : a < 10) (hb : b < 10) (hlo : s ≤ i) (hhi : i < s+n)
    (hij : i ≤ j) (hj : j < 92) (hk : 91 < a*10^i+b*10^j) :
    5 ∈ Nat.digits 10 (3^(a*10^i+b*10^j)) := by
  unfold rectangle at hcheck
  rw [strict_eq] at hcheck
  have h1 := walk_get hcheck hlo hhi
  have h2 := walk_get (m:=M) (f:=pairCheck i (tenPower M i)) (i:=0) (n:=92) (j:=j)
    h1 (Nat.zero_le _) (by omega)
  unfold pairCheck at h2
  rw [if_neg (Nat.not_lt_of_ge hij)] at h2
  have h3 := all_get h2 ha
  rw [show (a==0)=false by simp [Nat.ne_of_gt hapos],Bool.false_or,strict_eq,Bool.or_eq_true] at h3
  rcases h3 with hearly | h3
  · rw [Bool.and_eq_true] at hearly
    obtain ⟨p,hp⟩ := fast_place _ _ hearly.2
    have plt : p < j := by
      by_contra! hle
      have lt : res M (tenPower M i) a % 10^j < 10^p :=
        (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hle)
      simp [Nat.div_eq_of_lt lt] at hp
    have e := (res_eq M a i).of_dvd (show 10^j ∣ M from pow_dvd_pow 10 (by omega : j ≤ 160))
    change res M (tenPower M i) a % 10^j = 3^(a*10^i) % 10^j at e
    rw [e,position_mod _ _ _ plt] at hp
    exact inherit_position _ _ _ p (of_decide_eq_true hearly.1) (by omega) hp
  have h4 := all_get h3 hb
  simp only [decide_eq_false (Nat.not_le_of_gt hk), Bool.false_or] at h4
  have he : res M (tenPower M i) a * res M (tenPower M j) b % M = (3^(a*10^i)*3^(b*10^j)) % M := (res_eq M a i).mul (res_eq M b j)
  rw [← pow_add] at he
  rw [strict_eq,he] at h4
  exact fast_suffix _ 160 j h4

private theorem ordered {a b i j : ℕ} (hrect : ∀ s < 67, rectangle s 1 = true)
    (ha : 0 < a) (ha' : a < 10) (hb : b < 10) (hij : i ≤ j) (hk : 91 < a*10^i+b*10^j) :
    5 ∈ Nat.digits 10 (3^(a*10^i+b*10^j)) := by
  by_cases hi : 67 ≤ i
  · obtain ⟨t, rfl⟩ : ∃ t, i=67+t := ⟨i-67,by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, j=(67+t)+g := ⟨j-(67+t),by omega⟩
    have he : a*10^(67+t)+b*10^j=(a+b*10^g)*10^(67+t) := by rw [hg,pow_add 10 (67+t)]; ring
    rw [he]
    exact sparse_low_block t _ a b g ha ha' hb (Nat.ModEq.refl _)
  · by_cases hj : 92 ≤ j
    · obtain ⟨t,rfl⟩ : ∃ t, j=92+t := ⟨j-92,by omega⟩
      by_cases hr : 91 < a*10^i
      · apply mem_of_window _ 0 92
        simp only [pow_zero, Nat.div_one]
        rw [(same_low (a*10^i) b t : 3^(a*10^i+b*10^(92+t)) % 10^92 = 3^(a*10^i) % 10^92)]
        exact low_hit ha' (by omega) hr
      · have bp : 0 < b := by
          by_contra! h
          have eb : b=0 := by omega
          simp only [eb,Nat.zero_mul,Nat.add_zero] at hk
          omega
        rw [show 92+t=67+(25+t) by omega]
        exact shifted_low_block (25+t) b _ b (by omega) bp hb (Nat.ModEq.refl _)
    · exact rectangle_at (hrect i (by omega)) ha ha' hb le_rfl (by omega) hij (by omega) hk

private theorem two_terms_of_check (hrect : ∀ s < 67, rectangle s 1 = true) (a b i j : ℕ)
    (ha : a < 10) (hb : b < 10) (hk : 91 < a*10^i+b*10^j) :
    5 ∈ Nat.digits 10 (3^(a*10^i+b*10^j)) := by
  have single (d s : ℕ) (hd : d < 10) (h : 91 < d*10^s) : 5 ∈ Nat.digits 10 (3^(d*10^s)) := by
    have dp : 0 < d := by
      by_contra! z
      have ed : d=0 := by omega
      simp [ed] at h
    simpa using ordered (a:=d) (b:=0) (i:=s) (j:=s) hrect dp hd (by decide) le_rfl (by simpa using h)
  rcases Nat.eq_zero_or_pos a with rfl | pa
  · simpa using single b j hb (by simpa using hk)
  rcases Nat.eq_zero_or_pos b with rfl | pb
  · simpa using single a i ha (by simpa using hk)
  rcases le_total i j with le | le
  · exact ordered hrect pa ha hb le hk
  · simpa only [Nat.add_comm (b*10^j)] using ordered hrect pb hb ha le (by omega)


-- The exponent r is an arbitrary number up to 91, including two-digit offsets.
private def offsetRow (j : ℕ) : Bool :=
  strictNat (tenPower M j) fun y => allBelow (fun r => allBelow (fun b =>
    decide (r+b*10^j ≤ 91) || strictNat (3^r * res M y b % M)
      (fun v => fast 54 (v/10^j) || fast 54 v)) 10) 92

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem offset_rows (j : ℕ) (hj : j < 67) : offsetRow j = true := by
  interval_cases j <;> decide +kernel

/-- A leading digit may be added at any position to every exponent from 0 to 91. -/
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem finite_rows (i : ℕ) (hi : i < 67) : rectangle i 1 = true := by
  interval_cases i <;> decide +kernel

/-- The positions of the two decimal digit terms are unrestricted. -/
theorem two_digits (a b i j : ℕ) (ha : a < 10) (hb : b < 10) (hk : 91 < a*10^i+b*10^j) :
    5 ∈ Nat.digits 10 (3^(a*10^i+b*10^j)) :=
  two_terms_of_check finite_rows a b i j ha hb hk

end A131617SparseExponents
