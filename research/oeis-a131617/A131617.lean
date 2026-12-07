/-
Copyright 2026 mohui666. Licensed under the Apache License, Version 2.0.
Moving decimal digits in 3^(u*10^m), partial results on OEIS A131617.
-/
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.NormNum

namespace A131617MovingBlock

private lemma linearTerm (x m : ℕ) :
    ∃ q : ℕ, (1+x)^m = 1 + m*x + q*x^2 := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨q, h⟩ := ih
    exact ⟨m+q+q*x, by rw [pow_succ, h]; ring⟩

/-- Starting with exponent 1000, the three digits after the growing zero block are 522. -/
private lemma step (r : ℕ) :
    ∃ q : ℕ, 3^(1000*10^r) = 1 + (10000*10^r)*(522+1000*q) := by
  induction r with
  | zero =>
    refine ⟨3^1000/10000000, ?_⟩
    decide +kernel
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨w, hw⟩ := linearTerm ((10000*10^r)*(522+1000*q)) 10
    refine ⟨q+10^r*(522+1000*q)^2*w, ?_⟩
    rw [pow_succ, ← Nat.mul_assoc, pow_mul, hq, hw]
    ring

private lemma seed (r : ℕ) :
    ∃ q : ℕ, 3^(100*10^r) = 1 + (1000*10^r)*(522+1000*q) := by
  cases r with
  | zero =>
    refine ⟨3^100/1000000, ?_⟩
    decide +kernel
  | succ r =>
    have h100 : 100*10^(r+1) = 1000*10^r := by rw [pow_succ]; ring
    have h1000 : 1000*10^(r+1) = 10000*10^r := by rw [pow_succ]; ring
    simpa only [h100, h1000] using step r

/-- An exact expansion before taking the moving block of digits. -/
theorem power_form (r m : ℕ) : ∃ c : ℕ,
    3^(100*10^r*m) = 1 + (1000*10^r)*(522*m + 1000*c) := by
  obtain ⟨q, hq⟩ := seed r
  obtain ⟨w, hw⟩ := linearTerm ((1000*10^r)*(522+1000*q)) m
  refine ⟨m*q + w*10^r*(522+1000*q)^2, ?_⟩
  rw [pow_mul, hq, hw]
  ring

/-- The block of three digits at positions r+3, r+4, r+5 is exactly 522*m modulo 1000.
The units digit is at position zero. -/
theorem block (r m : ℕ) :
    (3^(100*10^r*m) / 10^(r+3)) % 1000 = (522*m) % 1000 := by
  obtain ⟨q, expand⟩ := power_form r m
  have large : 1 < 1000*10^r := by
    have : 0 < (10 : ℕ)^r := by positivity
    omega
  rw [expand, pow_add, show (10 : ℕ)^3 = 1000 by decide, Nat.mul_comm (10^r) 1000,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt large, Nat.zero_add,
    Nat.add_mul_mod_self_left]

/-- An arbitrary exponent offset shifts the moving block by a computable carry. -/
theorem shifted_block (r m h : ℕ) :
    (3^(100*10^r*m+h) / 10^(r+3)) % 1000 =
    (3^h / 10^(r+3) + 522*m*3^h) % 1000 := by
  obtain ⟨q, hq⟩ := power_form r m
  have den : (10 : ℕ)^(r+3) = 1000*10^r := by rw [pow_add]; ring
  have expand : 3^(100*10^r*m+h) =
      3^h + (1000*10^r)*(522*m*3^h + 1000*(q*3^h)) := by
    rw [pow_add, hq]
    ring
  rw [den, expand, Nat.add_mul_div_left _ _ (by positivity), ← Nat.add_assoc,
    Nat.add_mul_mod_self_left]

private lemma digit_of_position (x j : ℕ) (h : x / 10^j % 10 = 5) : 5 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    have hx : 0 < x := by
      cases x with
      | zero => simp at h
      | succ y => exact Nat.succ_pos y
    rw [Nat.digits_def' (by decide) hx]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    have hx : 0 < x := by
      cases x with
      | zero => simp at h
      | succ y => exact Nat.succ_pos y
    rw [Nat.digits_def' (by decide) hx]
    apply List.mem_cons_of_mem
    apply ih (x/10)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

set_option maxRecDepth 4096 in
/-- Whenever the last three digits of 522*m contain a 5, every exponent 100*10^r*m works. -/
theorem contains_five (r m : ℕ) (h : 5 ∈ Nat.digits 10 ((522*m) % 1000)) :
    5 ∈ Nat.digits 10 (3^(100*10^r*m)) := by
  let x := 3^(100*10^r*m)
  let d := r+3
  have hb : x / 10^d % 1000 = (522*m) % 1000 := block r m
  let b := (522*m) % 1000
  have bl : b < 1000 := Nat.mod_lt _ (by decide)
  have test : ∀ i : Fin 1000, 5 ∈ Nat.digits 10 i.val →
      i.val%10 = 5 ∨ i.val/10%10 = 5 ∨ i.val/100%10 = 5 := by decide +kernel
  rcases test ⟨b, bl⟩ h with h0|h1|h2
  · apply digit_of_position x d
    change b % 10 = 5 at h0
    rw [← show x/10^d % 1000 = b from hb, Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 1000)] at h0
    exact h0
  · apply digit_of_position x (d+1)
    change b/10%10 = 5 at h1
    rw [← show x/10^d % 1000 = b from hb, show 1000 = 10*100 by decide,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100),
      Nat.div_div_eq_div_mul, ← pow_succ] at h1
    exact h1
  · apply digit_of_position x (d+2)
    change b/100%10 = 5 at h2
    rw [← show x/10^d % 1000 = b from hb, show 1000 = 100*10 by decide,
      Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.div_div_eq_div_mul,
      show 100 = (10 : ℕ)^2 by decide, ← pow_add] at h2
    exact h2

/-- In particular every 3^(10^s) with s≥2 has a decimal 5 in the specified moving block. -/
theorem powers_of_ten (r : ℕ) : 5 ∈ Nat.digits 10 (3 ^ (10 ^ (r+2))) := by
  simpa only [Nat.mul_one, pow_add, show (10 : ℕ)^2 = 100 by decide,
    Nat.mul_comm 100] using contains_five r 1 (by decide)

end A131617MovingBlock

/-! Decimal blocks of arbitrary width in powers with exponents u · 10^m.
The index r in the code corresponds to m - 2 in the accompanying note. -/

namespace A131617Stable

private theorem linear (x n : ℕ) : ∃ z : ℕ, (1 + x)^n = 1 + n*x + x^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨n + z + x*z, by rw [pow_succ, hz]; ring⟩

def scale (r : ℕ) := 1000 * 10^r
def coefficient (r : ℕ) := 3^(100 * 10^r) / scale r

private theorem scale_large (r : ℕ) : 1 < scale r := by
  have : 0 < (10 : ℕ)^r := by positivity
  unfold scale
  omega

private theorem recover (r n a : ℕ) (h : n = 1 + scale r*a) : n / scale r = a := by
  have hs := scale_large r
  rw [h, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]

private theorem lift (r a : ℕ) (h : 3^(100*10^r) = 1 + scale r*a) :
    ∃ z : ℕ, 3^(100*10^(r+1)) = 1 + scale (r+1)*(a + (100*10^r)*z) := by
  obtain ⟨z, hz⟩ := linear (scale r*a) 10
  refine ⟨a^2*z, ?_⟩
  calc
    _ = (3^(100*10^r))^10 := by rw [pow_succ, ← Nat.mul_assoc, pow_mul]
    _ = _ := by rw [h, hz]; simp only [scale, pow_succ]; ring

theorem expansion (r : ℕ) : 3^(100*10^r) = 1 + scale r * coefficient r := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    obtain ⟨z, hz⟩ := lift r _ ih
    exact hz.trans (congrArg (fun a => 1 + scale (r+1)*a) (recover _ _ _ hz).symm)

theorem coefficient_step (r : ℕ) :
    ∃ z : ℕ, coefficient (r+1) = coefficient r + (100*10^r)*z := by
  obtain ⟨z, hz⟩ := lift r _ (expansion r)
  exact ⟨z, recover _ _ _ hz⟩

/-- All coefficients are twice a unit congruent to 1 modulo 10. -/
theorem coefficient_unit (r : ℕ) : ∃ z : ℕ, coefficient r = 2 * (1+10*z) := by
  induction r with
  | zero =>
    refine ⟨coefficient 0 / 20, ?_⟩
    decide +kernel
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨z, hz⟩ := coefficient_step r
    exact ⟨t+5*10^r*z, by rw [hz, ht]; ring⟩

/-- After scale w, the retained w-digit coefficient ceases to change. -/
theorem stable (w t : ℕ) : coefficient (w+t) ≡ coefficient w [MOD 10^w] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨z, hz⟩ := coefficient_step (w+t)
    have hs : coefficient (w+t+1) = coefficient (w+t) + 10^w*(100*10^t*z) := by
      rw [hz, pow_add]; ring
    change coefficient (w+t+1) ≡ coefficient w [MOD 10^w]
    rw [hs, Nat.add_modulus_mul_modEq_iff]
    exact ih

/-- For every multiplier u, the same w digits occur at all later scales. -/
theorem stable_block (w t u : ℕ) :
    (3^(100*10^(w+t)*u) / scale (w+t)) % 10^w = (u*coefficient w) % 10^w := by
  let r := w+t
  obtain ⟨z, hz⟩ := linear (scale r * coefficient r) u
  have hx : 3^(100*10^r*u) =
      1 + scale r*(u*coefficient r + scale r*(coefficient r)^2*z) := by
    rw [pow_mul, expansion, hz]; ring
  have hd := recover _ _ _ hx
  change (3^(100*10^r*u) / scale r) % 10^w = _
  rw [hd]
  have hs : scale r * (coefficient r)^2*z =
      10^w * (1000*10^t*(coefficient r)^2*z) := by
    conv_lhs => lhs; lhs; unfold scale; rw [show r = w+t from rfl, pow_add]
    ring
  change _ ≡ _ [MOD 10^w]
  rw [hs, Nat.add_modulus_mul_modEq_iff]
  exact (stable w t).mul_left u

end A131617Stable

namespace A131617BlockCount

private abbrev Avoid (w n : ℕ) := ∀ i : Fin w, n / 10^i.val % 10 ≠ 5

private def allowed (w : ℕ) : Finset ℕ :=
  (Finset.range (10^w)).filter (Avoid w)

/-- Forgetting the unit digit embeds the allowed words into shorter words paired with
one of the nine allowable unit digits. Leading zeroes are included. -/
theorem word_count (w : ℕ) :
    ((Finset.range (10^w)).filter (fun n => ∀ i : Fin w, n / 10^i.val % 10 ≠ 5)).card ≤ 9^w := by
  change (allowed w).card ≤ 9^w
  induction w with
  | zero =>
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  | succ w ih =>
    let digits := (Finset.range 10).erase 5
    have lower := Finset.card_le_card_of_injOn (s := allowed (w+1))
      (t := (allowed w) ×ˢ digits) (fun n : ℕ => (n/10, n%10))
    have maps : Set.MapsTo (fun n : ℕ => (n/10,n%10))
        ↑(allowed (w+1)) ↑((allowed w) ×ˢ digits) := by
      intro n hn
      obtain ⟨hl, ha⟩ := Finset.mem_filter.mp hn
      have hnlt := Finset.mem_range.mp hl
      apply Finset.mem_product.mpr
      constructor
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using hnlt)
        · intro i
          simpa only [Fin.val_succ, Nat.div_div_eq_div_mul, ← pow_succ'] using ha i.succ
      · apply Finset.mem_erase.mpr
        exact ⟨by simpa using ha (0 : Fin (w+1)), Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    have inj : Set.InjOn (fun n : ℕ => (n/10, n%10)) (↑(allowed (w+1)) : Set ℕ) := by
      intro x _ y _ hp
      have hd := congrArg Prod.fst hp
      have hr := congrArg Prod.snd hp
      change x/10 = y/10 at hd
      change x%10 = y%10 at hr
      omega
    have hd : digits.card = 9 := by decide
    simpa only [Finset.card_product, hd, pow_succ] using
      (lower maps inj).trans (by
        rw [Finset.card_product, hd]
        exact Nat.mul_le_mul_right 9 ih)

/-- Multiplication by 2*(1+10*z) modulo 10^w takes at most twice 9^w inputs
into words whose first w digits avoid 5. -/
theorem avoid_count (w z : ℕ) :
    ((Finset.range (10^w)).filter (fun u => ∀ i : Fin w,
      ((2*(1+10*z)*u) % 10^w) / 10^i.val % 10 ≠ 5)).card ≤ 2*9^w := by
  let q := 10^w
  let b := 1+10*z
  let source := (Finset.range q).filter (fun u => Avoid w ((2*b*u)%q))
  let v := fun u : ℕ => (b*u)%q
  let f := fun u : ℕ => ((2*v u)%q, (2*v u)/q)
  have hq : 0 < q := Nat.pow_pos (by decide : 0 < 10)
  have hc : Nat.Coprime q b := (show Nat.Coprime 10 b by simp [b]).pow_left w
  have key (u : ℕ) : (2*v u)%q = (2*b*u)%q := by
    dsimp only [v]
    rw [Nat.mul_mod_mod, Nat.mul_assoc]
  have maps : Set.MapsTo f ↑source ↑((allowed w) ×ˢ (Finset.range 2)) := by
    intro u hu
    obtain ⟨_, hgood⟩ := Finset.mem_filter.mp hu
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩,
      Finset.mem_range.mpr ?_⟩
    · change Avoid w ((2*v u)%q)
      simpa only [key] using hgood
    · change (2*v u)/q < 2
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hq) (by decide)
  have inj : Set.InjOn f (↑source : Set ℕ) := by
    intro x hx y hy h
    have hr := congrArg Prod.fst h
    have hd := congrArg Prod.snd h
    change (2*v x)%q = (2*v y)%q at hr
    change (2*v x)/q = (2*v y)/q at hd
    have he : 2*v x = 2*v y := by
      calc
        2*v x = (2*v x)%q + q*((2*v x)/q) := (Nat.mod_add_div _ _).symm
        _ = (2*v y)%q + q*((2*v y)/q) := by rw [hr, hd]
        _ = 2*v y := Nat.mod_add_div _ _
    have hxy : b*x ≡ b*y [MOD q] := show v x = v y by omega
    exact (hxy.cancel_left_of_coprime hc).eq_of_lt_of_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
  change source.card ≤ 2*9^w
  calc
    source.card ≤ ((allowed w) ×ˢ (Finset.range 2)).card := Finset.card_le_card_of_injOn f maps inj
    _ = (allowed w).card*2 := by simp
    _ ≤ 2*9^w := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_right 2 (word_count w)

end A131617BlockCount

/-! A power-saving counting bound at the powers of ten implies natural density zero. -/

open Filter
open scoped Topology

namespace A131617Density

/-- Number of elements of E in the half-open interval [0,n). -/
noncomputable def countBelow (E : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (· ∈ E)).card

theorem ratio_bound (E : Set ℕ)
    (h : ∀ w : ℕ, countBelow E (10^w) ≤ 2 * 9^w) {n : ℕ} (hn : 0 < n) :
    (countBelow E n : ℝ) / n ≤ 18 * (9 / 10 : ℝ) ^ Nat.log 10 n := by
  classical
  let w := Nat.log 10 n
  have hlow : 10 ^ w ≤ n := Nat.pow_log_le_self 10 hn.ne'
  have hhigh : n ≤ 10 ^ (w + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hcount : countBelow E n ≤ countBelow E (10^(w+1)) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hhigh))
  have hnat : countBelow E n ≤ 18 * 9 ^ w := by
    calc
      _ ≤ 2 * 9^(w+1) := hcount.trans (h (w+1))
      _ = _ := by rw [pow_succ]; ring
  calc
    (countBelow E n : ℝ) / n ≤ (18 * 9^w) / 10^w :=
      div_le_div₀ (by positivity) (by exact_mod_cast hnat)
        (by positivity) (by exact_mod_cast hlow)
    _ = 18 * (9 / 10 : ℝ) ^ w := by rw [div_pow, mul_div_assoc]

/-- If the counts below 10^w are at most 2*9^w, E has natural density zero. -/
theorem density_zero (E : Set ℕ)
    (h : ∀ w : ℕ, countBelow E (10^w) ≤ 2 * 9^w) :
    Tendsto (fun n : ℕ => (countBelow E n : ℝ) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (Nat.log 10) atTop atTop := by
    refine tendsto_atTop.2 (fun w => ?_)
    filter_upwards [eventually_ge_atTop (10^w)] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  have hgeom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (9 / 10 : ℝ)) (by norm_num : (9 / 10 : ℝ) < 1)).comp hlog
  refine squeeze_zero' (g := fun n : ℕ => 18 * (9 / 10 : ℝ) ^ Nat.log 10 n)
    (Eventually.of_forall fun n => by positivity) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact ratio_bound E h hn
  · simpa using hgeom.const_mul (18 : ℝ)

end A131617Density

namespace A131617Density

/-- For a fixed multiplier, one offset identifies a five at every later exponent scale.
Positions in this definition are numbered from zero at the units digit. -/
def FixedFive (u : ℕ) : Prop :=
  ∃ j M : ℕ, ∀ m : ℕ, M ≤ m → (3^(u*10^m) / 10^(m+j)) % 10 = 5

private theorem block_digit (N p w i : ℕ) (hi : i < w) :
    (N / 10^p % 10^w) / 10^i % 10 = N / 10^(p+i) % 10 := by
  obtain ⟨t, ht⟩ : ∃ t, w = i+(t+1) := ⟨w-i-1, by omega⟩
  have hd : 10 ∣ (10 : ℕ)^(t+1) := ⟨10^t, by rw [pow_succ']⟩
  rw [ht, pow_add 10 i, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.div_div_eq_div_mul, ← pow_add]

/-- A five appearing at any position of a stable block is a permanent witness. -/
theorem fixed_of_block (w u i : ℕ) (hi : i < w)
    (h : (u * A131617Stable.coefficient w % 10^w) / 10^i % 10 = 5) : FixedFive u := by
  refine ⟨1+i, w+2, ?_⟩
  intro m hm
  obtain ⟨t, rfl⟩ : ∃ t, m = (w+t)+2 := ⟨m-(w+2), by omega⟩
  have hs := A131617Stable.stable_block w t u
  have hp : 10^((w+t)+1+2) = A131617Stable.scale (w+t) := by
    simp only [A131617Stable.scale, pow_add]
    ring
  have he : u*10^((w+t)+2) = 100*10^(w+t)*u := by
    rw [pow_add]; ring
  rw [he, show (w+t+2)+(1+i) = ((w+t)+1+2)+i from by omega,
    ← block_digit _ _ w i hi, hp, hs]
  exact h

end A131617Density

namespace A131617Density

/-- The five is in position m+3 for every exponent 10^m, m ≥ 2 (units position 0). -/
theorem power_of_ten_digit (r : ℕ) : 3^(10^(r+2)) / 10^(r+2+3) % 10 = 5 := by
  have he : 10^(r+2) = 100*10^r*1 := by rw [pow_add]; ring
  have hb := A131617MovingBlock.block r 1
  rw [he, show r+2+3 = (r+3)+2 from by omega, ← block_digit _ _ 3 2 (by decide)]
  change (3^(100*10^r*1) / 10^(r+3) % 1000) / 100 % 10 = 5
  rw [hb]

end A131617Density

namespace A131617Density

/-- At the scale 10^w, at most 2·9^w multipliers fail to have a permanent five. -/
theorem exception_count (w : ℕ) :
    countBelow {u | ¬ FixedFive u} (10^w) ≤ 2*9^w := by
  classical
  obtain ⟨z, hz⟩ := A131617Stable.coefficient_unit w
  refine le_trans ?_ (A131617BlockCount.avoid_count w z)
  unfold countBelow
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hu ⊢
  obtain ⟨hr, hb⟩ := hu
  refine ⟨hr, ?_⟩
  intro i hd
  apply hb
  apply fixed_of_block w u i.val i.isLt
  simpa only [hz, Nat.mul_comm u (2*(1+10*z))] using hd

/-- The exceptional multipliers have natural density zero. -/
theorem exception_density_zero :
    Filter.Tendsto (fun n : ℕ => (countBelow {u | ¬ FixedFive u} n : ℝ) / n)
      Filter.atTop (nhds 0) :=
  density_zero _ exception_count

end A131617Density

namespace A131617MovingBlock

/-- A run of consecutive exponents has a five in the same decimal position.
Positions start at zero. The length of the run grows without bound with j. -/
theorem run_digit (j t r : ℕ) (hr : 3^r < 10^(j+4)) :
    3^(2500 * 10^j * (2*t+1) + r) / 10^(j+4) % 10 = 5 := by
  obtain ⟨c, hc⟩ := power_form j (25*(2*t+1))
  have hbase : 2500 * 10^j * (2*t+1) = 100 * 10^j * (25*(2*t+1)) := by ring
  obtain ⟨v, hv⟩ := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow (n := r)
  let q := v + (130 + 261*t + 10*c) * (2*v+1)
  have he : 3^(2500 * 10^j * (2*t+1) + r) = 3^r + 10^(j+4) * (5+10*q) := by
    rw [pow_add, hbase, hc, hv, pow_add]
    dsimp [q]
    ring
  rw [he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr]
  simp

theorem run_contains_five (j t r : ℕ) (hr : 3^r < 10^(j+4)) :
    5 ∈ Nat.digits 10 (3^(2500 * 10^j * (2*t+1) + r)) :=
  digit_of_position _ (j+4) (run_digit j t r hr)

end A131617MovingBlock

#print axioms A131617MovingBlock.shifted_block
#print axioms A131617Density.power_of_ten_digit
#print axioms A131617Stable.stable_block
#print axioms A131617MovingBlock.run_digit
#print axioms A131617Density.exception_count
#print axioms A131617Density.exception_density_zero
