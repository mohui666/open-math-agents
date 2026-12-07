import Proofs.A131617MovingDigits
import Proofs.A131617SparseExponents

/-! Three nonzero exponent digits and the moving block for an unrestricted additive offset. -/
namespace A131617ThreeDigits
open A131617SparseExponents

private abbrev P : ℕ := 10^160
private abbrev C : ℕ := 1990661550413727720523057985187388644322524998504071500358921209162274505081556430099616688311672716601826712349001982311284857649343931485069328008084427865522

/-- The high block includes the existing digits of the smaller power at the same position. -/
theorem shifted_block (w t r u : ℕ) :
    (3^(r+u*10^(w+t+2))/10^(w+t+3)) % 10^w =
      (3^r/10^(w+t+3) + 3^r*u*A131617Stable.coefficient w) % 10^w := by
  let D := A131617Stable.scale (w+t)
  let B := A131617Stable.coefficient (w+t)
  have dform : D = 10^(w+t+3) := by dsimp [D,A131617Stable.scale]; rw [pow_add 10 (w+t)]; ring
  have dsplit : D = 10^w*(1000*10^t) := by dsimp [D,A131617Stable.scale]; rw [pow_add]; ring
  have ef : 10^(w+t+2) = 100*10^(w+t) := by rw [pow_add 10 (w+t)]; ring
  obtain ⟨z,hz⟩ := linear (D*B) u
  have power : 3^(r+u*10^(w+t+2)) = 3^r+D*(3^r*u*B+10^w*(3^r*(1000*10^t)*B^2*z)) := by
    rw [pow_add 3 r, Nat.mul_comm u, pow_mul,ef,A131617Stable.expansion]
    change 3^r*(1+D*B)^u = _
    rw [hz,dsplit]; ring
  rw [← dform,power,Nat.add_mul_div_left _ _ (by rw [dform]; positivity),← Nat.add_assoc,
    Nat.add_mul_mod_self_left]
  exact ((A131617Stable.stable w t).mul_left (3^r*u)).add_left _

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

private theorem c160 : A131617Stable.coefficient 160 ≡ C [MOD P] :=
  read_coefficient 160 C (by decide +kernel)

private def Seen (w x : ℕ) := ∃ p < w, x/10^p%10=5
private def hit (w x : ℕ) := strictNat (x%10^w) (fast 160)

private theorem seen_of_hit {w x : ℕ} (h : hit w x = true) : Seen w x := by
  rw [hit,strict_eq] at h
  obtain ⟨p,hp⟩ := fast_place _ _ h
  have lt : p < w := by
    by_contra! bad
    have hx : x%10^w < 10^p :=
      (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) bad)
    simp [Nat.div_eq_of_lt hx] at hp
  exact ⟨p,lt,(position_mod x w p lt).symm.trans hp⟩

private theorem seen_congr {w x y : ℕ} (h : x ≡ y [MOD 10^w]) (v : Seen w x) : Seen w y := by
  obtain ⟨p,hp,hx⟩ := v
  refine ⟨p,hp,?_⟩
  rw [← position_mod _ w p hp,show y%10^w=x%10^w from h.symm,position_mod _ _ _ hp]
  exact hx

private theorem seen_larger {v w x : ℕ} (le : v ≤ w) (h : Seen v x) : Seen w x := by
  obtain ⟨p,hp,hit⟩ := h
  exact ⟨p,by omega,hit⟩

private theorem seen_add {w x y g : ℕ} (le : w ≤ g) (h : Seen w x) : Seen w (x+y*10^g) := by
  obtain ⟨v,hv⟩ : 10^w ∣ (10:ℕ)^g := pow_dvd_pow _ le
  have e : x+y*10^g ≡ x [MOD 10^w] := by
    rw [hv,show y*(10^w*v)=10^w*(y*v) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  exact seen_congr e.symm h

private theorem whole_of_block (x j w : ℕ) (h : Seen w ((x/10^j)%10^w)) :
    5 ∈ Nat.digits 10 x := by
  obtain ⟨p,hp,hx⟩ := h
  apply mem_of_place x (j+p)
  rw [position_mod _ _ _ hp,Nat.div_div_eq_div_mul,← pow_add] at hx
  exact hx

private theorem stable_five (r u t : ℕ) (hr : r ≤ 91) (h : Seen 160 (3^r*u*C)) :
    5 ∈ Nat.digits 10 (3^(r+u*10^(162+t))) := by
  have hv := shifted_block 160 t r u
  have normal : 160+t+2=162+t := by omega
  have small : 3^r < 10^(160+t+3) :=
    (Nat.pow_le_pow_right (by decide) hr).trans_lt ((show 3^91 < 10^163 by decide).trans_le
       (Nat.pow_le_pow_right (by decide) (show 163 ≤ 160+t+3 by omega)))
  rw [normal,Nat.div_eq_of_lt small,Nat.zero_add] at hv
  apply whole_of_block _ (160+t+3) 160
  rw [hv, (c160.mul_left (3^r*u) : (3^r*u*A131617Stable.coefficient 160)%P = (3^r*u*C)%P)]
  exact seen_congr (Nat.mod_modEq _ _).symm h

private def nextCheck (x slope g : ℕ) : Bool :=
  hit g x || allBelow (fun b => b==0 || hit 160 (x+b*10^g*slope)) 10

private theorem next_seen {x slope g b : ℕ} (h : nextCheck x slope g = true)
    (hg : g ≤ 160) (hb : 0 < b) (hb' : b < 10) : Seen 160 (x+b*10^g*slope) := by
  rw [nextCheck,Bool.or_eq_true] at h
  rcases h with early | table
  · have old := seen_larger hg (seen_add (y:=b*slope) (le_refl g) (seen_of_hit early))
    suffices x+b*10^g*slope = x+(b*slope)*10^g by rwa [this]
    ring
  · have e := all_get table hb'
    change (b==0 || hit 160 (x+b*10^g*slope))=true at e
    rw [show (b==0)=false by simp [Nat.ne_of_gt hb],Bool.false_or] at e
    exact seen_of_hit e

private def singletonRow (r : ℕ) := allBelow (fun a => a==0 || hit 65 (a*(3^r*C))) 10

private def offsetRow (r : ℕ) := allBelow (fun a => a==0 || allBelow
    (fun g => nextCheck (a*(3^r*C)) (3^r*C) g) 65) 10

private def pair65Row (g : ℕ) := allBelow (fun a => a==0 || allBelow
    (fun b => hit 65 ((a+b*10^g)*C)) 10) 10

private def tripleRow (g : ℕ) := allBelow (fun a => a==0 || allBelow
    (fun b => strictNat ((a+b*10^g)*C) fun x => allBelow
      (fun h => decide (h ≤ g) || nextCheck x C h) 65) 10) 10

private theorem singletonTable : allBelow singletonRow 92 = true := by decide +kernel
private theorem pair65Table : allBelow pair65Row 65 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem offsetTable (r : ℕ) (hr : r < 92) : offsetRow r = true := by
  interval_cases r <;> decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem tripleTable (g : ℕ) (hg : g < 65) : tripleRow g = true := by
  interval_cases g <;> decide +kernel

private theorem unit65 {r a : ℕ} (hr : r ≤ 91) (ha : 0 < a) (ha' : a < 10) :
    Seen 65 (a*(3^r*C)) := by
  have row := all_get singletonTable (show r<92 by omega)
  unfold singletonRow at row
  have h := all_get row ha'
  change (a==0 || hit 65 (a*(3^r*C)))=true at h
  rw [show (a==0)=false by simp [Nat.ne_of_gt ha],Bool.false_or] at h
  exact seen_of_hit h

private theorem pair65 {a b g : ℕ} (ha : 0 < a) (ha' : a < 10) (hb : b < 10) :
    Seen 65 ((a+b*10^g)*C) := by
  by_cases hg : 65 ≤ g
  · have base : Seen 65 (a*C) := by simpa using (unit65 (r:=0) (by decide) ha ha')
    rw [show (a+b*10^g)*C=a*C+(b*C)*10^g by ring]
    exact seen_add hg base
  · have row := all_get pair65Table (show g<65 by omega)
    unfold pair65Row at row
    have h := all_get row ha'
    rw [show (a==0)=false by simp [Nat.ne_of_gt ha],Bool.false_or] at h
    have digit := all_get (i:=b) h hb
    exact seen_of_hit digit

private theorem offsetPair {r a b g : ℕ} (hr : r ≤ 91) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) : Seen 160 (3^r*(a+b*10^g)*C) := by
  by_cases hg : 65 ≤ g
  · rw [show 3^r*(a+b*10^g)*C=a*(3^r*C)+(b*(3^r*C))*10^g by ring]
    exact seen_larger (by decide : 65 ≤ 160) (seen_add hg (unit65 hr ha ha'))
  · have row := offsetTable r (by omega)
    unfold offsetRow at row
    have h := all_get row ha'
    rw [show (a==0)=false by simp [Nat.ne_of_gt ha],Bool.false_or] at h
    have step := all_get h (show g<65 by omega)
    rw [show 3^r*(a+b*10^g)*C=a*(3^r*C)+b*10^g*(3^r*C) by ring]
    exact next_seen step (by omega) hb hb'

private theorem triple {a b c g h : ℕ} (ha : 0 < a) (ha' : a < 10) (hb : b < 10)
    (hc : 0 < c) (hc' : c < 10) (gh : g < h) : Seen 160 ((a+b*10^g+c*10^h)*C) := by
  by_cases hh : 65 ≤ h
  · rw [show (a+b*10^g+c*10^h)*C=(a+b*10^g)*C+(c*C)*10^h by ring]
    exact seen_larger (by decide : 65 ≤ 160) (seen_add hh (pair65 ha ha' hb))
  · have row := tripleTable g (by omega)
    unfold tripleRow at row
    have h1 := all_get row ha'
    rw [show (a==0)=false by simp [Nat.ne_of_gt ha],Bool.false_or] at h1
    have h2 := all_get h1 hb
    rw [strict_eq] at h2
    have h3 := all_get h2 (show h<65 by omega)
    rw [decide_eq_false (Nat.not_le_of_gt gh),Bool.false_or] at h3
    rw [show (a+b*10^g+c*10^h)*C=(a+b*10^g)*C+c*10^h*C by ring]
    exact next_seen h3 (by omega) hc hc'

/-- A three-term exponent with sufficiently many trailing zeros has a five inside a fixed-width moving block. -/
theorem high_three (t a b c g h : ℕ) (ha : 0 < a) (ha' : a < 10) (hb : b < 10)
    (hc : 0 < c) (hc' : c < 10) (gh : g < h) :
    5 ∈ Nat.digits 10 (3^((a+b*10^g+c*10^h)*10^(162+t))) := by
  simpa using stable_five 0 (a+b*10^g+c*10^h) t (by decide)
    (by simpa using triple ha ha' hb hc hc' gh)

/-- Two leading terms may be added to any offset up to 91 at every scale starting at 162. -/
theorem high_pair_offset (t r a b g : ℕ) (hr : r ≤ 91) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) : 5 ∈ Nat.digits 10 (3^(r+(a+b*10^g)*10^(162+t))) :=
  stable_five r _ t hr (offsetPair hr ha ha' hb hb')

/-- Adjoining an exponent digit at position j ≥ 2 preserves every place through j. -/
theorem inherit_suffix (r a j : ℕ) (hj : 2 ≤ j) :
    3^(r+a*10^j) ≡ 3^r [MOD 10^(j+1)] := by
  obtain ⟨t,rfl⟩ : ∃ t, j=2+t := ⟨j-2,by omega⟩
  obtain ⟨z,hz⟩ := period t
  have p : 3^(10^(2+t)) ≡ 1 [MOD 10^(2+t+1)] := by
    rw [hz,show 3+t=2+t+1 by omega]; exact Nat.add_mul_mod_self_left _ _ _
  rw [pow_add 3 r,Nat.mul_comm a (10^(2+t)),pow_mul]
  simpa only [one_pow,Nat.mul_one] using (p.pow a).mul_left (3^r)

/-- The three bounded assertions checked by the two independent integer replays. -/
def FiniteCertificate : Prop :=
  (∀ a i : ℕ, 0<a → a<10 → i<162 → 91<a*10^i →
     ∃ p<200, 3^(a*10^i)/10^p%10=5) ∧
  (∀ a b i j : ℕ, 0<a → a<10 → 0<b → b<10 → i<162 → i<j → j<200 →
     91<a*10^i+b*10^j → ∃ p<266, 3^(a*10^i+b*10^j)/10^p%10=5) ∧
  (∀ a b c i j l : ℕ, 0<a → a<10 → 0<b → b<10 → 0<c → c<10 →
     i<162 → i<j → j<200 → j<l → l<266 → 5 ∈ Nat.digits 10 (3^(a*10^i+b*10^j+c*10^l)))

/-- The finite bounds are on parameters of certificates, while the three positions in the conclusion are arbitrary. -/
theorem three_from_certificate (cert : FiniteCertificate) (a b c i j l : ℕ)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10)
    (ij : i<j) (jl : j<l) : 5 ∈ Nat.digits 10 (3^(a*10^i+b*10^j+c*10^l)) := by
  by_cases hi : 162 ≤ i
  · obtain ⟨t,rfl⟩ : ∃ t, i=162+t := ⟨i-162,by omega⟩
    obtain ⟨g,hg⟩ : ∃ g, j=(162+t)+g := ⟨j-(162+t),by omega⟩
    obtain ⟨h,hh⟩ : ∃ h, l=(162+t)+h := ⟨l-(162+t),by omega⟩
    have e : a*10^(162+t)+b*10^j+c*10^l=(a+b*10^g+c*10^h)*10^(162+t) := by
      rw [hg,hh,pow_add 10 (162+t),pow_add 10 (162+t)]; ring
    rw [e]; exact high_three t a b c g h ha ha' hb' hc hc' (by omega)
  by_cases hj : 200 ≤ j
  · by_cases low : a*10^i ≤ 91
    · obtain ⟨t,ht⟩ : ∃ t, j=162+t := ⟨j-162,by omega⟩
      obtain ⟨h,hh⟩ : ∃ h, l=j+h := ⟨l-j,by omega⟩
      have e : a*10^i+b*10^j+c*10^l=a*10^i+(b+c*10^h)*10^(162+t) := by
        rw [← ht,hh,pow_add 10 j]; ring
      rw [e]; exact high_pair_offset t _ b c h low hb hb' hc hc'
    · obtain ⟨p,hp,hd⟩ := cert.1 a i ha ha' (by omega) (by omega)
      have old : Seen (j+1) (3^(a*10^i)) := ⟨p,by omega,hd⟩
      have mid := seen_congr (inherit_suffix (a*10^i) b j (by omega)).symm old
      obtain ⟨q,hq,hv⟩ := mid
      exact inherit_position _ _ _ q (by omega) (by omega) hv
  by_cases hl : 266 ≤ l
  · by_cases small : a*10^i+b*10^j ≤ 91
    · apply small_remainder _ c l small hc hc'
      have t : 100 ≤ (10:ℕ)^l := by
        exact Nat.pow_le_pow_right (n:=10) (by decide) (show 2≤l by omega)
      have le := Nat.le_mul_of_pos_left (10^l) hc
      omega
    · obtain ⟨p,hp,hd⟩ := cert.2.1 a b i j ha ha' hb hb' (by omega) ij (by omega) (by omega)
      exact inherit_position _ _ _ p (by omega) (by omega) hd
  exact cert.2.2 a b c i j l ha ha' hb hb' hc hc' (by omega) ij (by omega) jl (by omega)

end A131617ThreeDigits
