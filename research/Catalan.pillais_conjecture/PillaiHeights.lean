import OMAReductions.R_Catalan_pillais_conjecture_R3

-- Step Catalan.pillais_conjecture.R3.H2
-- Credit: @mohui666
-- SPDX-License-Identifier: Apache-2.0

/-!
# A sharp two-height estimate for the weighted Pillai reduction

The reduction author's accompanying proof already addresses the baseline H2
(fork commit 2dc1f124514e1faf659b4181c13d649930f133bd). Here we retain the
joint radical of the reduced gap and both coefficients and allow arbitrary
nonnegative exponents on the two heights. No fixed-gap lower bound is assumed.

For the original scale the exponent 5/6 and leading coefficient 1 are
both optimal. This is uniform in the positive gap, which varies through
our examples. The fixed-shift finiteness assertion H1 is left open.
The polynomial pair is in S. Y. Xiao's MathOverflow question 448360.
We use the positive difference x³ − y² and sieve the four factors
simultaneously. For background see Z. Rudnick, Squarefree values of
quadratic polynomials (2015).
-/

open UniqueFactorizationMonoid

namespace PillaiHeights

-- uses note #2421163
-- Adapt the shift divisibility argument to strip both powers together.
theorem shift_radical_dvd {a b x y m n u v : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hv : 0 < v)
    (hu : u ∣ b * y ^ m) (hw : u + v ∣ a * x ^ n) :
    radical (u * v * (u + v)) ∣ radical (a * b * v) * (x * y) := by
  have h : u * v * (u + v) ∣ a * b * v * (x ^ n * y ^ m) := by
    rw [show a * b * v * (x ^ n * y ^ m) = b * y ^ m * v * (a * x ^ n) by ring]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hu (dvd_refl v)) hw
  refine (radical_dvd_radical h (by positivity)).trans (radical_mul_dvd.trans ?_)
  exact Nat.mul_dvd_mul (dvd_refl _) (radical_mul_dvd.trans
    (Nat.mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
      (radical_pow_dvd.trans radical_dvd_self)))

theorem weighted_height {a b x y m n d r s : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hn : d ≤ n * r) (hm : d ≤ m * s) :
    (x * y) ^ d * a ^ r * b ^ s ≤ (a * x ^ n) ^ r * (b * y ^ m) ^ s := by
  calc
    _ = (a ^ r * x ^ d) * (b ^ s * y ^ d) := by rw [mul_pow]; ring
    _ ≤ (a ^ r * x ^ (n*r)) * (b ^ s * y ^ (m*s)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx hn))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy hm))
    _ = _ := by rw [pow_mul, pow_mul, mul_pow a, mul_pow b]

/-- Each endpoint has its own exponent. Primes common to a, b and the
reduced shift incur only one factor in the radical. -/
theorem two_heights {a b x y m n g u v d r s : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hv : 0 < v)
    (hu : g * u = b * y ^ m) (hw : g * (u + v) = a * x ^ n)
    (hn : d ≤ n * r) (hm : d ≤ m * s) :
    (g * radical (u * v * (u + v))) ^ d * a ^ r * b ^ s ≤
      (g * radical (a * b * v)) ^ d * ((a * x ^ n) ^ r * (b * y ^ m) ^ s) := by
  have h := shift_radical_dvd ha hb hx hy hv
    (show u ∣ b * y ^ m from ⟨g, by rw [← hu, mul_comm]⟩)
    (show u + v ∣ a * x ^ n from ⟨g, by rw [← hw, mul_comm]⟩)
  have hrad := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.mul_pos hx hy)) h
  calc
    _ ≤ (g * (radical (a * b * v) * (x * y))) ^ d * a ^ r * b ^ s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hrad) _))
    _ = (g * radical (a * b * v)) ^ d * ((x * y) ^ d * a ^ r * b ^ s) := by
      rw [← mul_assoc g, mul_pow (g * _)]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (weighted_height hx hy hn hm)

/-- The sixth power bound is strict even with the reduced prefactor. -/
theorem sixth_strict {a b x y m n g u v : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hg : 0 < g) (hv : 0 < v) (hm : 1 < m) (hn : 1 < n)
    (hne : (m, n) ≠ (2, 2))
    (hu : g * u = b * y ^ m) (hw : g * (u + v) = a * x ^ n) :
    (g * radical (u * v * (u + v))) ^ 6 <
      (g * radical (a * b * v)) ^ 6 * (a * x ^ n) ^ 5 := by
  obtain ⟨r, s, hr, hs, he, hs0⟩ :
      ∃ r s : ℕ, 6 ≤ n * r ∧ 6 ≤ m * s ∧ r + s = 5 ∧ s ≠ 0 := by
    by_cases h : 3 ≤ n
    · exact ⟨2, 3, by omega, by omega, rfl, by decide⟩
    · have hm' : 3 ≤ m := by
        by_contra h'
        apply hne
        rw [show n = 2 by omega, show m = 2 by omega]
      exact ⟨3, 2, by omega, by omega, rfl, by decide⟩
  have hlt : b * y ^ m < a * x ^ n := by
    rw [← hu, ← hw, mul_add]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hg hv)
  have hgp := Nat.mul_pos hg (Nat.radical_pos (a * b * v))
  calc
    _ ≤ (g * radical (u * v * (u + v))) ^ 6 * a ^ r * b ^ s :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos ha)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb))
    _ ≤ _ := two_heights ha hb hx hy hv hu hw hr hs
    _ < (g * radical (a * b * v)) ^ 6 * ((a * x ^ n) ^ r * (a * x ^ n) ^ s) :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt hs0) (by positivity))
        (Nat.pow_pos hgp)
    _ = _ := by rw [← pow_add, he]

open Finset Filter

/- The polynomial square-cube family, restricted to t ≡ 1 (mod 6).
   Writing the three quadratics with positive coefficients avoids truncation. -/
def T (i : ℕ) := 6 * i + 7
def Q (i : ℕ) := 12 * (3 * i ^ 2 + 7 * i) + 46
def X (i : ℕ) := Q i + 1
def Y (i : ℕ) := T i * Q i
def C (i : ℕ) := 3 * Q i + 1

theorem coordinates (i : ℕ) :
    X i + 2 = T i ^ 2 ∧ Q i + 3 = T i ^ 2 ∧ C i + 8 = 3 * T i ^ 2 := by
  unfold X C T Q
  constructor
  · ring
  constructor <;> ring

theorem hall_identity (i : ℕ) : X i ^ 3 = Y i ^ 2 + C i := by
  unfold X Y C
  rw [mul_pow, ← (coordinates i).2.1]
  ring

theorem factors_coprime (i : ℕ) :
    (T i).Coprime (Q i) ∧ (X i).Coprime (Y i) ∧ (X i * Y i).Coprime (C i) := by
  have aux : ∀ z k : ℕ, z + k = T i ^ 2 → (T i).Coprime k → (T i).Coprime z := by
    intro z k he hk
    apply Nat.coprime_of_dvd
    intro p hp ht hz
    have hpk : p ∣ k := (Nat.dvd_add_iff_right hz).mpr (by
      rw [he]
      exact ht.trans (dvd_pow_self _ (by decide)))
    exact hp.ne_one ((hk.coprime_dvd_left ht).eq_one_of_dvd hpk)
  have htq := aux _ _ (coordinates i).2.1 ((Nat.prime_three.coprime_iff_not_dvd.mpr
    (show ¬3 ∣ T i by unfold T; omega)).symm)
  have htx := aux _ _ (coordinates i).1 ((Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2 ∣ T i by unfold T; omega)).symm)
  have hxy : (X i).Coprime (Y i) :=
    Nat.coprime_mul_iff_right.mpr ⟨htx.symm, by unfold X; simp⟩
  have hxc : (X i).Coprime (C i) := by
    apply Nat.coprime_of_dvd
    intro p hp hpx hpc
    have hpy : p ∣ Y i ^ 2 := (Nat.dvd_add_iff_left hpc).mpr (by
      rw [← hall_identity]
      exact hpx.trans (dvd_pow_self _ (by decide)))
    exact hp.ne_one ((hxy.coprime_dvd_left hpx).eq_one_of_dvd (hp.dvd_of_dvd_pow hpy))
  have hyc : (Y i).Coprime (C i) :=
    (Nat.coprime_add_iff_right (dvd_pow_self (Y i) (n := 2) (by decide))).mp
      (by rw [← hall_identity]; exact hxy.symm.pow_right 3)
  exact ⟨htq, hxy, Nat.coprime_mul_iff_left.mpr ⟨hxc, hyc⟩⟩

/-- For an odd prime p a quadratic congruence a*z² = b with unit
coefficients has at most two roots even modulo p². -/
theorem two_classes {p : ℕ} (hp : Nat.Prime p)
    (h2 : IsUnit (2 : ZMod (p ^ 2))) {a b : ZMod (p ^ 2)}
    (ha : IsUnit a) (hb : IsUnit b) :
    ∃ S : Finset (ZMod (p ^ 2)), S.card ≤ 2 ∧ ∀ z, a * z ^ 2 = b → z ∈ S := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have nonunit : ∀ z : ZMod (p ^ 2), ¬ IsUnit z → (p : ZMod (p ^ 2)) ∣ z := by
    intro z hz
    have hd : p ∣ z.val := by
      by_contra h
      apply hz
      rw [← ZMod.natCast_zmod_val z]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr h
    obtain ⟨w, hw⟩ := hd
    exact ⟨w, by rw [← Nat.cast_mul, ← hw, ZMod.natCast_zmod_val]⟩
  by_cases he : ∃ w, a * w ^ 2 = b
  · obtain ⟨w, hw⟩ := he
    refine ⟨{w, -w}, Finset.card_le_two, ?_⟩
    intro z hz
    have hw2 : IsUnit (w ^ 2) := isUnit_of_mul_isUnit_right (hw.symm ▸ hb : IsUnit (a * w ^ 2))
    have hw1 : IsUnit w := isUnit_of_mul_isUnit_left (by rw [← sq]; exact hw2 : IsUnit (w * w))
    have hpairs : IsUnit (w + z) ∨ IsUnit (w - z) := by
      by_contra! h
      have hd := dvd_add (nonunit _ h.1) (nonunit _ h.2)
      rw [show w + z + (w - z) = 2 * w by ring] at hd
      obtain ⟨k, hk⟩ := hd
      exact ZMod.prime_natCast_not_isUnit_pow hp (d := 2) (by decide)
        (isUnit_of_mul_isUnit_left (show IsUnit ((p : ZMod (p ^ 2)) * k) by
          rw [← hk]; exact h2.mul hw1))
    have hm : (w + z) * (w - z) = 0 := by
      rw [← sq_sub_sq, sub_eq_zero]
      exact ha.mul_left_cancel (hw.trans hz.symm)
    simp only [mem_insert, mem_singleton]
    rcases hpairs with h | h
    · have hz' : w - z = 0 := h.mul_left_cancel (hm.trans (mul_zero _).symm)
      exact Or.inl (sub_eq_zero.mp hz').symm
    · have hz' : w + z = 0 := h.mul_right_cancel (hm.trans (zero_mul _).symm)
      exact Or.inr (eq_neg_of_add_eq_zero_left ((add_comm z w).trans hz'))
  · exact ⟨∅, by simp, fun z hz => (he ⟨z, hz⟩).elim⟩

def Bad (p i : ℕ) : Prop :=
  p ^ 2 ∣ T i ∨ p ^ 2 ∣ X i ∨ p ^ 2 ∣ Q i ∨ p ^ 2 ∣ C i

theorem seven_classes {p : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    ∃ S : Finset (ZMod (p ^ 2)), S.card ≤ 7 ∧ ∀ i, Bad p i → (T i : ZMod (p ^ 2)) ∈ S := by
  have h2 : IsUnit (2 : ZMod (p ^ 2)) := by
    have h : ¬p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d := 2) (by decide)).mpr h
  have h3 : IsUnit (3 : ZMod (p ^ 2)) := by
    have h : ¬p ∣ 3 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d := 2) (by decide)).mpr h
  have h8 : IsUnit (8 : ZMod (p ^ 2)) := by
    rw [show (8 : ZMod (p ^ 2)) = 2 ^ 3 by norm_num]
    exact h2.pow 3
  obtain ⟨A, hA, a⟩ := two_classes hp h2 isUnit_one h2
  obtain ⟨B, hB, b⟩ := two_classes hp h2 isUnit_one h3
  obtain ⟨D, hD, d⟩ := two_classes hp h2 h3 h8
  refine ⟨insert 0 (A ∪ (B ∪ D)), ?_, ?_⟩
  · have := card_union_le B D
    have := card_union_le A (B ∪ D)
    have := card_insert_le 0 (A ∪ (B ∪ D))
    omega
  intro i hi
  have coe : ∀ z : ℕ, p ^ 2 ∣ z → (z : ZMod (p ^ 2)) = 0 :=
    fun z => (ZMod.natCast_eq_zero_iff z _).mpr
  simp only [mem_insert, mem_union]
  rcases hi with h | h | h | h
  · exact Or.inl (coe _ h)
  · right; left; apply a
    have he := congrArg (fun z : ℕ => (z : ZMod (p ^ 2))) (coordinates i).1
    push_cast at he
    simpa only [one_mul, coe _ h, zero_add] using he.symm
  · right; right; left; apply b
    have he := congrArg (fun z : ℕ => (z : ZMod (p ^ 2))) (coordinates i).2.1
    push_cast at he
    simpa only [one_mul, coe _ h, zero_add] using he.symm
  · right; right; right; apply d
    have he := congrArg (fun z : ℕ => (z : ZMod (p ^ 2))) (coordinates i).2.2
    push_cast at he
    simpa only [coe _ h, zero_add] using he.symm

def badIndices (N p : ℕ) : Finset ℕ :=
  letI : DecidablePred (Bad p) := fun _ => by unfold Bad; infer_instance
  (range N).filter (Bad p)

theorem mem_badIndices {N p i : ℕ} :
    i ∈ badIndices N p ↔ i < N ∧ Bad p i := by
  let : DecidablePred (Bad p) := fun _ => by unfold Bad; infer_instance
  unfold badIndices
  rw [mem_filter, mem_range]

theorem bad_count (N : ℕ) {p : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    (badIndices N p).card ≤ 7 * (N / (p ^ 2) + 1) := by
  obtain ⟨S, hS, hmem⟩ := seven_classes hp h5
  have h6 : IsUnit (6 : ZMod (p ^ 2)) := by
    have h : ¬p ∣ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, hp.dvd_mul]
      rintro (d | d)
      · have := Nat.le_of_dvd (by decide : 0 < 2) d
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) d
        omega
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d := 2) (by decide)).mpr h
  calc
    _ ≤ (S ×ˢ range (N / (p ^ 2) + 1)).card := by
      apply card_le_card_of_injOn (fun i : ℕ => ((T i : ZMod (p ^ 2)), i / (p ^ 2)))
      · intro i hi
        obtain ⟨hlt, hbad⟩ := mem_badIndices.mp hi
        exact mem_product.mpr ⟨hmem i hbad,
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le))⟩
      · intro i _ j _ he
        obtain ⟨h, hq⟩ := Prod.mk.inj he
        unfold T at h
        push_cast at h
        have hcast : (i : ZMod (p ^ 2)) = (j : ZMod (p ^ 2)) :=
          h6.mul_left_cancel (add_right_cancel h)
        have hr : i % (p ^ 2) = j % (p ^ 2) :=
          (ZMod.natCast_eq_natCast_iff i j _).mp hcast
        calc
          i = _ := (Nat.mod_add_div i (p ^ 2)).symm
          _ = j := by rw [hr, hq, Nat.mod_add_div]
    _ ≤ _ := by rw [card_product, card_range]; exact Nat.mul_le_mul_right _ hS

def primes (N : ℕ) : Finset ℕ := (Nat.primesLE (14 * N)).filter (fun p => 5 ≤ p)

theorem mem_primes {p N : ℕ} :
    p ∈ primes N ↔ (p ≤ 14 * N ∧ p.Prime) ∧ 5 ≤ p := by
  rw [primes, mem_filter, Nat.mem_primesLE]

theorem prime_range {N i p : ℕ} (hi : i < N) (hp : Nat.Prime p) (h : Bad p i) :
    p ∈ primes N := by
  have h5 : 5 ≤ p := by
    by_contra hlt
    have he : p = 2 ∨ p = 3 := by
      have := hp.two_le
      have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    rcases he with rfl | rfl <;> unfold Bad X C Q T at h <;> norm_num at h <;> omega
  have ht : T i ≤ 7 * N := by unfold T; omega
  have ht' : T i ^ 2 ≤ (7 * N) ^ 2 := Nat.pow_le_pow_left ht _
  have hc : p ^ 2 ≤ 3 * T i ^ 2 := by
    obtain ⟨hx, hq, hc⟩ := coordinates i
    rcases h with h | h | h | h
    · have hle := Nat.le_of_dvd (show 0 < T i by unfold T; omega) h
      have h1 : T i ≤ T i ^ 2 := by nlinarith [show 0 < T i by unfold T; omega]
      omega
    · have := Nat.le_of_dvd (show 0 < X i by unfold X; omega) h
      omega
    · have := Nat.le_of_dvd (show 0 < Q i by unfold Q; omega) h
      omega
    · have := Nat.le_of_dvd (show 0 < C i by unfold C; omega) h
      omega
  refine mem_primes.mpr ⟨⟨?_, hp⟩, h5⟩
  by_contra! hlarge
  have hsq := Nat.pow_lt_pow_left hlarge (by decide : 2 ≠ 0)
  nlinarith

theorem squarefree_outside {N i : ℕ} (hi : i < N)
    (hout : i ∉ (primes N).biUnion (badIndices N)) : Squarefree (X i * Y i * C i) := by
  have avoid : ∀ p : ℕ, Nat.Prime p → ¬ Bad p i := by
    intro p hp h
    exact hout (mem_biUnion.mpr ⟨p, prime_range hi hp h, mem_badIndices.mpr ⟨hi,h⟩⟩)
  obtain ⟨htq, hxy, hxyc⟩ := factors_coprime i
  refine (Nat.squarefree_mul hxyc).mpr ⟨(Nat.squarefree_mul hxy).mpr ⟨?_, ?_⟩, ?_⟩
  · exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp h =>
      avoid p hp (.inr (.inl (by rwa [sq])))
  · unfold Y
    refine (Nat.squarefree_mul htq).mpr ⟨?_, ?_⟩
    · exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp h =>
        avoid p hp (.inl (by rwa [sq]))
    · exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp h =>
        avoid p hp (.inr (.inr (.inl (by rwa [sq]))))
  · exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp h =>
      avoid p hp (.inr (.inr (.inr (by rwa [sq]))))

/-- A telescoping majorant for any finite set of odd numbers at least m. -/
theorem odd_tail (s : Finset ℕ) (m : ℕ) (hm : 5 ≤ m)
    (hs : ∀ p ∈ s, m ≤ p ∧ Odd p) :
    ∑ p ∈ s, 1 / (p : ℝ) ^ 2 ≤ 1 / (2 * ((m : ℝ) - 1)) := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
    by_cases h : s.Nonempty
    · let p := s.min' h
      have hp : p ∈ s := s.min'_mem h
      obtain ⟨hmp, ho⟩ := hs p hp
      have hnext : ∀ q ∈ s.erase p, p + 2 ≤ q ∧ Odd q := by
        intro q hq
        obtain ⟨hne, hq⟩ := mem_erase.mp hq
        have hle : p ≤ q := s.min'_le q hq
        refine ⟨?_, (hs q hq).2⟩
        obtain ⟨a, ha⟩ := ho
        obtain ⟨b, hb⟩ := (hs q hq).2
        omega
      have htail := ih _ (erase_ssubset hp) (p + 2) (by omega) hnext
      have hmp' : (m : ℝ) ≤ p := by exact_mod_cast hmp
      have hm1 : 0 < (m : ℝ) - 1 := by linarith
      have hp1 : 0 < (p : ℝ) - 1 := by linarith
      have hp0 : 0 < (p : ℝ) := by linarith
      rw [← sum_erase_add _ _ hp]
      calc
        _ ≤ 1 / (2 * (((p + 2 : ℕ) : ℝ) - 1)) + 1 / (p : ℝ) ^ 2 :=
          add_le_add htail le_rfl
        _ ≤ 1 / (2 * ((p : ℝ) - 1)) := by
          push_cast
          rw [show (p : ℝ) + 2 - 1 = (p : ℝ) + 1 by ring]
          field_simp
          nlinarith
        _ ≤ _ := by gcongr
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      have : 0 < (m : ℝ) - 1 := by linarith
      positivity

theorem choose_length (M : ℕ) :
    ∃ N : ℕ, 16 * M < N ∧ 112 * Nat.primeCounting (14 * N) ≤ N := by
  have hev := (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (14 * 112 * (Real.log 4 + 1))))
  obtain ⟨r, hr⟩ := eventually_atTop.mp hev
  obtain ⟨N, hN⟩ := exists_nat_gt (max r (16 * (M : ℝ)))
  obtain ⟨hrN, hMN⟩ := max_lt_iff.mp hN
  refine ⟨N, by exact_mod_cast hMN, ?_⟩
  have hnr : r ≤ ((14 * N : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨hpi, hlog⟩ := hr _ hnr
  rw [Nat.floor_natCast] at hpi
  have hpos : 0 < Real.log (((14 * N : ℕ) : ℝ)) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hh : (Nat.primeCounting (14 * N) : ℝ) ≤ (N : ℝ) / 112 := by
    refine hpi.trans ((div_le_iff₀ hpos).mpr ?_)
    have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) N)
    push_cast at hmul ⊢
    linarith
  have hh' : 112 * (Nat.primeCounting (14 * N) : ℝ) ≤ (N : ℝ) := by linarith
  exact_mod_cast hh'

theorem excluded_count (N : ℕ) :
    (((primes N).biUnion (badIndices N)).card : ℝ) ≤
      7 * (N : ℝ) / 8 + 7 * (Nat.primeCounting (14 * N) : ℝ) := by
  have hs : ∀ p ∈ primes N, 5 ≤ p ∧ Odd p := by
    intro p hp
    obtain ⟨⟨_, hpr⟩, h5⟩ := mem_primes.mp hp
    exact ⟨h5, hpr.odd_of_ne_two (by omega)⟩
  have hsum : ∑ p ∈ primes N, 1 / (p : ℝ) ^ 2 ≤ 1 / 8 := by
    have h := odd_tail (primes N) 5 le_rfl hs
    norm_num at h
    simpa only [one_div] using h
  have hcard : (primes N).card ≤ Nat.primeCounting (14 * N) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (filter_subset _ _)
  calc
    _ ≤ ((∑ p ∈ primes N, (badIndices N p).card : ℕ) : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := primes N) (t := badIndices N))
    _ ≤ ∑ p ∈ primes N, (7 * (N : ℝ) * (1 / (p : ℝ) ^ 2) + 7) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨⟨_, hpr⟩, h5⟩ := mem_primes.mp hp
      have h := Nat.cast_le (α := ℝ) |>.mpr (bad_count N hpr h5)
      push_cast at h
      have hd : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
        rw [← Nat.cast_pow]
        exact Nat.cast_div_le
      calc
        _ ≤ 7 * ((N : ℝ) / (p : ℝ) ^ 2 + 1) := by linarith
        _ = _ := by ring
    _ = 7 * (N : ℝ) * (∑ p ∈ primes N, 1 / (p : ℝ) ^ 2) + 7 * (primes N).card := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul, mul_comm _ (7 : ℝ)]
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 7 * (N : ℝ) by positivity)
      have hc : ((primes N).card : ℝ) ≤ Nat.primeCounting (14 * N) := by exact_mod_cast hcard
      linarith

/-- Unbounded simultaneous squarefree values, using only a union bound. -/
theorem squarefree_family (M : ℕ) :
    ∃ i : ℕ, M < T i ∧ Squarefree (X i * Y i * C i) := by
  obtain ⟨N, hN, hpi⟩ := choose_length M
  let U := (primes N).biUnion (badIndices N)
  have hsize : (U ∪ range M).card < (range N).card := by
    rw [card_range]
    apply lt_of_le_of_lt (card_union_le _ _)
    rw [card_range]
    have hN' : (16 : ℝ) * M < N := by exact_mod_cast hN
    have hpi' : (112 : ℝ) * Nat.primeCounting (14 * N) ≤ N := by exact_mod_cast hpi
    have hu : (U.card : ℝ) ≤ 7 * (N : ℝ) / 8 + 7 * Nat.primeCounting (14 * N) :=
      excluded_count N
    have hlt : (U.card : ℝ) + (M : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hlt
  obtain ⟨i, hi, hout⟩ := exists_mem_notMem_of_card_lt_card hsize
  have hmi : ¬ i < M := fun h => hout (mem_union_right _ (mem_range.mpr h))
  exact ⟨i, by unfold T; omega,
    squarefree_outside (mem_range.mp hi) (fun h => hout (mem_union_left _ h))⟩

/-- If xyc is squarefree, the radical meets the elementary support
bound and the common factor in the normalization is forced to be one. -/
theorem radical_exact {x y c : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hf : Squarefree (x * y * c)) :
    (y ^ 2).Coprime c ∧ radical (y ^ 2 * c * x ^ 3) = x * y * c := by
  have hco := Nat.coprime_of_squarefree_mul hf
  refine ⟨(Nat.coprime_mul_iff_left.mp hco).2.pow_left 2, ?_⟩
  have he : radical (x * y * c) = x * y * c := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hf]
  have hd : x * y * c ∣ y ^ 2 * c * x ^ 3 := ⟨x ^ 2 * y, by ring⟩
  have hd' : y ^ 2 * c * x ^ 3 ∣ (x * y * c) ^ 3 := ⟨y * c ^ 2, by ring⟩
  have h₁ := radical_dvd_radical hd (by positivity)
  have h₂ := radical_dvd_radical hd' (by positivity)
  rw [he] at h₁
  rw [radical_pow _ (by decide), he] at h₂
  exact Nat.dvd_antisymm h₂ h₁

theorem normalization_unique {x y c g u v : ℕ} (he : x ^ 3 = y ^ 2 + c)
    (hco : (y ^ 2).Coprime c) (hu : g * u = y ^ 2) (hv : g * v = c) :
    g = 1 ∧ g * radical (u * v * (u + v)) = radical (y ^ 2 * c * x ^ 3) := by
  have hg : g = 1 := by
    have h : g ∣ Nat.gcd (y ^ 2) c :=
      Nat.dvd_gcd ⟨u, hu.symm⟩ ⟨v, hv.symm⟩
    exact Nat.eq_one_of_dvd_one (by rwa [hco.gcd_eq_one] at h)
  rw [hg, one_mul] at hu hv
  exact ⟨hg, by rw [hg, one_mul, hu, hv, he]⟩

theorem near_cube (A B c L : ℕ) (he : A = B + c)
    (hgap : 3 * (L + 1) * c < A) :
    L * A ^ 3 < (L + 1) * B ^ 3 := by
  have hba : B ≤ A := by omega
  have hsum : A ^ 2 + A * B + B ^ 2 ≤ 3 * A ^ 2 := by
    nlinarith [Nat.mul_le_mul_left A hba, Nat.pow_le_pow_left hba 2]
  have hprod : (L + 1) * c * (A ^ 2 + A * B + B ^ 2) < A ^ 3 := by
    calc
      _ ≤ (L + 1) * c * (3 * A ^ 2) := Nat.mul_le_mul_left _ hsum
      _ = (3 * (L + 1) * c) * A ^ 2 := by ring
      _ < A * A ^ 2 := Nat.mul_lt_mul_of_pos_right hgap (Nat.pow_pos (by omega))
      _ = _ := by ring
  have hid : (L+1) * A ^ 3 =
      (L+1) * B ^ 3 + (L+1) * c * (A ^ 2 + A * B + B ^ 2) := by
    rw [he]; ring
  nlinarith

theorem scaled_gap {x y c L : ℕ} (hx : 1 < x) (hc : 0 < c)
    (he : x ^ 3 = y ^ 2 + c) (hgap : 3 * (L + 1) * c < x ^ 3)
    (hr : radical (y ^ 2 * c * x ^ 3) = x * y * c) :
    L * c ^ 6 * (x ^ 3) ^ 5 < (L + 1) * radical (y ^ 2 * c * x ^ 3) ^ 6 := by
  rw [hr]
  calc
    _ = (L * (x ^ 3) ^ 3) * (c ^ 6 * (x ^ 3) ^ 2) := by ring
    _ < ((L + 1) * (y ^ 2) ^ 3) * (c ^ 6 * (x ^ 3) ^ 2) :=
      Nat.mul_lt_mul_of_pos_right (near_cube _ _ _ _ he hgap) (by positivity)
    _ = _ := by ring

/-- The ratio of the two sides of H2 can exceed L/(L+1) arbitrarily
far out, even with a=b=1, m=2 and n=3. The shift c varies. -/
theorem sharp_example (L M : ℕ) :
    ∃ x y c : ℕ, M < x ∧ 1 < x ∧ 1 < y ∧ 0 < c ∧ x ^ 3 = y ^ 2 + c ∧
      Squarefree (x * y * c) ∧ (y ^ 2).Coprime c ∧
      L * c ^ 6 * (x ^ 3) ^ 5 < (L + 1) * radical (y ^ 2 * c * x ^ 3) ^ 6 := by
  obtain ⟨i, ht, hf⟩ := squarefree_family (M + 9 * (L + 1))
  have htx : T i ≤ X i := by
    have ht7 : 7 ≤ T i := by unfold T; omega
    nlinarith [(coordinates i).1]
  have hx : 1 < X i := by omega
  have hy : 1 < Y i := by
    have hq : 1 < Q i := by unfold Q; omega
    exact hq.trans_le (Nat.le_mul_of_pos_left _ (show 0 < T i by omega))
  have hc : 0 < C i := by unfold C; omega
  have he := hall_identity i
  obtain ⟨hco, hr⟩ := radical_exact (show 0 < X i by omega) (show 0 < Y i by omega) hc hf
  have hgap : 3 * (L + 1) * C i < X i ^ 3 := by
    calc
      _ ≤ 3 * (L + 1) * (3 * T i ^ 2) := Nat.mul_le_mul_left _ (by
        have := (coordinates i).2.2
        omega)
      _ = 9 * (L + 1) * T i ^ 2 := by ring
      _ < T i * T i ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega)
        (Nat.pow_pos (show 0 < T i by omega))
      _ = T i ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left htx _
  refine ⟨X i, Y i, C i, by omega, hx, hy, hc, he, hf, hco, ?_⟩
  exact scaled_gap hx hc he hgap hr

theorem smaller_power {A c R d e K : ℕ} (hc : 0 < c) (hd : 6 * e < 5 * d)
    (hA : 2 ^ d * K ^ 6 < A) (hnear : c ^ 6 * A ^ 5 < 2 * R ^ 6) :
    K * c ^ d * A ^ e < R ^ d := by
  have ha : 0 < A := by omega
  have hscale : 2 ^ d * K ^ 6 * A ^ (6 * e) < A ^ (5 * d) := by
    calc
      _ < A * A ^ (6 * e) := Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos ha)
      _ = A ^ (6 * e + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right ha hd
  by_contra! h
  apply (lt_irrefl ((2 * R ^ 6) ^ d))
  calc
    _ = 2 ^ d * (R ^ d) ^ 6 := by rw [mul_pow, ← pow_mul, mul_comm 6 d, pow_mul]
    _ ≤ 2 ^ d * (K * c ^ d * A ^ e) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = c ^ (6 * d) * (2 ^ d * K ^ 6 * A ^ (6 * e)) := by
      simp only [mul_pow, ← pow_mul]
      rw [mul_comm d 6, mul_comm e 6]
      ring
    _ < c ^ (6 * d) * A ^ (5 * d) :=
      Nat.mul_lt_mul_of_pos_left hscale (Nat.pow_pos hc)
    _ = (c ^ 6 * A ^ 5) ^ d := by rw [mul_pow, pow_mul, pow_mul]
    _ < _ := Nat.pow_lt_pow_left hnear (by omega)

/-- No uniform estimate with height exponent e/d < 5/6 survives even
an arbitrary multiplier K. The witnesses force every normalization to
have g=1. In particular, the bound cannot be saved by choosing g. -/
theorem exponent_optimal (d e K M : ℕ) (hd : 6 * e < 5 * d) :
    ∃ x y c : ℕ, M < x ∧ 1 < x ∧ 1 < y ∧ 0 < c ∧ x ^ 3 = y ^ 2 + c ∧
      (y ^ 2).Coprime c ∧
      ∀ g u v : ℕ, g * u = y ^ 2 → g * v = c →
        K * c ^ d * (x ^ 3) ^ e < (g * radical (u * v * (u + v))) ^ d := by
  obtain ⟨x, y, c, hbig, hx, hy, hc, he, _, hco, hnear⟩ :=
    sharp_example 1 (M + 2 ^ d * K ^ 6)
  have hA : 2 ^ d * K ^ 6 < x ^ 3 := by
    have hx3 : x ≤ x ^ 3 := by
      simpa using Nat.pow_le_pow_right (show 0 < x by omega) (show 1 ≤ 3 by decide)
    omega
  refine ⟨x, y, c, by omega, hx, hy, hc, he, hco, ?_⟩
  intro g u v hu hv
  rw [(normalization_unique he hco hu hv).2]
  exact smaller_power hc hd hA (by simpa only [one_mul] using hnear)

/-- At the critical exponent every rational coefficient strictly below
one fails, although the upper bound holds strictly at each point. -/
theorem constant_optimal (k l M : ℕ) (hkl : k < l) :
    ∃ x y c : ℕ, M < x ∧ 1 < x ∧ 1 < y ∧ 0 < c ∧ x ^ 3 = y ^ 2 + c ∧
      (y ^ 2).Coprime c ∧
      ∀ g u v : ℕ, g * u = y ^ 2 → g * v = c →
        k * c ^ 6 * (x ^ 3) ^ 5 < l * (g * radical (u * v * (u + v))) ^ 6 := by
  obtain ⟨x, y, c, hbig, hx, hy, hc, he, _, hco, hnear⟩ := sharp_example k M
  refine ⟨x, y, c, hbig, hx, hy, hc, he, hco, ?_⟩
  intro g u v hu hv
  rw [(normalization_unique he hco hu hv).2]
  exact hnear.trans_le (Nat.mul_le_mul_right _ hkl)

end PillaiHeights

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R3.H2 := by
  intro a b c x y m n ha hb hc hx hy hm hn hne he
  let g := Nat.gcd (b * y ^ m) c
  let u := b * y ^ m / g
  let v := c / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hc
  have du : g ∣ b * y ^ m := Nat.gcd_dvd_left _ _
  have dv : g ∣ c := Nat.gcd_dvd_right _ _
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (by positivity) du) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hc dv) hg
  have eu : g * u = b * y ^ m := Nat.mul_div_cancel' du
  have ev : g * v = c := Nat.mul_div_cancel' dv
  have ew : g * (u + v) = a * x ^ n := by rw [mul_add, eu, ev, he]
  refine ⟨g, u, v, hg, hu, hv, Nat.coprime_div_gcd_div_gcd hg, eu, ev, ew, ?_⟩
  have hsmall : g * radical (a * b * v) ≤ a * b * c := by
    calc
      _ ≤ g * (a * b * v) := Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr (by positivity))
      _ = _ := by rw [← ev]; ring
  exact (PillaiHeights.sixth_strict ha hb (by omega) (by omega) hg hv hm hn hne eu ew).le.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall _))
