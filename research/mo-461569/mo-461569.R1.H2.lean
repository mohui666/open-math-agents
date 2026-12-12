import OMAReductions.R_mo_461569_R1

/-
# Two decimal powers and sixteen

We exclude squares 10^A + 10^B + 16 for A,B at least two.  The pairs
(1,1) and (1,-2) give rational squares, defeating any fixed finite sieve.
We first put (A,B) very close to one of those pairs in the 2-adic sense,
then choose a modulus depending on the exact common power of two in
the two displacements. Quadratic reciprocity detects the next bits.

Source: https://mathoverflow.net/questions/461569
Registered step: https://lefttosolve.com/p/mo-461569.R1.H2
-/

namespace DecimalSixteen

/- Finite sieve. Each row uses only primes for which the previous pair
of powers can be reduced to exponents modulo the new period. -/
def test (x y p : ℕ) : Bool :=
  decide ((((10 ^ x + 10 ^ y + 16) % p) ^ ((p - 1) / 2)) % p ≤ 1)

lemma per {p d : ℕ} (hp : 1 < p) (h : 10 ^ d % p = 1) (a : ℕ) :
    10 ^ a ≡ 10 ^ (a % d) [MOD p] := by
  have he : 10 ^ d ≡ 1 [MOD p] := h.trans (Nat.mod_eq_of_lt hp).symm
  calc
    10 ^ a = 10 ^ (a % d) * (10 ^ d) ^ (a / d) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 10 ^ (a % d) * 1 ^ (a / d) [MOD p] := (he.pow _).mul_left _
    _ = _ := by simp

lemma test_true {n A B p d : ℕ} (sq : n ^ 2 = 10 ^ A + 10 ^ B + 16)
    (hp : p.Prime) (h2 : p % 2 = 1) (h : 10 ^ d % p = 1) :
    test (A % d) (B % d) p = true := by
  have hmod : n ^ 2 ≡ 10 ^ (A%d) + 10 ^ (B%d) + 16 [MOD p] := by
    rw [sq]
    exact ((per hp.one_lt h A).add (per hp.one_lt h B)).add_right _
  unfold test
  apply decide_eq_true
  rw [← show n ^ 2 % p = _ from hmod, ← Nat.pow_mod, ← pow_mul,
    show 2 * ((p - 1) / 2) = p - 1 by omega]
  by_cases he : p ∣ n
  · rw [Nat.pow_mod, Nat.mod_eq_zero_of_dvd he, zero_pow (by have := hp.two_le; omega)]
    simp
  · have heq := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr he).symm
    exact le_of_eq (Eq.trans (show n ^ (p-1) % p = 1 % p from heq) (Nat.mod_eq_of_lt hp.one_lt))

def liftCheck (m k : ℕ) (ps : List ℕ) (s t : List (ℕ × ℕ)) : Bool :=
  s.all fun z => (List.range k).all fun i => (List.range k).all fun j =>
    let a := z.1 + m*i
    let b := z.2 + m*j
    !(ps.all (test a b)) || t.contains (a,b)

lemma lift_good {n A B m : ℕ} (sq : n ^ 2 = 10 ^ A + 10 ^ B + 16)
    {s : List (ℕ × ℕ)} (hs : (A % m, B % m) ∈ s)
    (k : ℕ) (ps : List ℕ) (t : List (ℕ × ℕ)) (hk : 0 < k)
    (good : ∀ p ∈ ps, Nat.Prime p ∧ p % 2 = 1 ∧ 10 ^ (m*k) % p = 1)
    (check : liftCheck m k ps s t = true) :
    (A % (m*k), B % (m*k)) ∈ t := by
  have e (a : ℕ) : a%m + m*(a/m%k) = a%(m*k) := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod a m k]
    exact Nat.mod_add_div _ _
  have f : ps.all (test (A%(m*k)) (B%(m*k))) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨h₁, h₂, h₃⟩ := good p hp
    exact test_true sq h₁ h₂ h₃
  have c := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check _ hs)
    _ (List.mem_range.mpr (Nat.mod_lt (A/m) hk))) _
    (List.mem_range.mpr (Nat.mod_lt (B/m) hk))
  simpa only [e, f, Bool.not_true, Bool.false_or, List.contains_iff_mem] using c

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sieve {n A B : ℕ} (sq : n ^ 2 = 10 ^ A + 10 ^ B + 16) :
    (A % 5040 = 1 ∧ B % 5040 = 1) ∨
    (A % 20160 = 1 ∧ B % 20160 = 20158) ∨
    (B % 20160 = 1 ∧ A % 20160 = 20158) := by
  have h0 : (A % 1, B % 1) ∈ [(0,0)] := by simp [Nat.mod_one]
  have h1 : (A % 6, B % 6) ∈
      [(1,1), (1,3), (1,4), (3,1), (4,1)] := by
    refine lift_good sq h0 6 [37,7,11] _ (by decide) ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide +kernel⟩
    · decide +kernel
  have h2 : (A % 30, B % 30) ∈
      [(1,1), (1,16), (1,28), (16,1), (28,1)] := by
    refine lift_good sq h1 5 [41,9091,2161,31] _ (by decide) ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide +kernel⟩
    · decide +kernel
  have h3 : (A % 60, B % 60) ∈
      [(1,1), (1,31), (1,58), (31,1), (31,31), (58,1)] := by
    refine lift_good sq h2 2 [61,3541,9901] _ (by decide) ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide +kernel⟩
    · decide +kernel
  have h4 : (A % 420, B % 420) ∈
      [(1,1), (1,211), (1,418), (118,181), (181,118), (211,1), (211,211), (418,1)] := by
    refine lift_good sq h3 7 [239,43,127,71,29,421] _ (by decide) ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide +kernel⟩
    · decide +kernel
  have h5 : (A % 1260, B % 1260) ∈
      [(1,1), (1,631), (1,1258), (631,1), (631,631), (1258,1)] := by
    refine lift_good sq h4 3 [2521,631,19,1009] _ (by decide) ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide +kernel⟩
    · decide +kernel
  have h6 : (A % 2520, B % 2520) ∈
      [(1,1), (1,631), (1,1261), (1,2518), (631,1), (631,1891), (1261,1), (1261,1261), (1891,631), (2518,1)] := by
    refine lift_good sq h5 2 [137,73] _ (by decide) ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by norm_num, by decide, by decide +kernel⟩
    · decide +kernel
  have h7 : (A % 5040, B % 5040) ∈
      [(1,1), (1,2521), (1,5038), (1261,3781), (2521,1), (2521,2521), (3781,1261), (5038,1)] := by
    refine lift_good sq h6 2 [337,113,3361,8929] _ (by decide) ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide +kernel⟩
    · decide +kernel
  have h8 : (A % 10080, B % 10080) ∈
      [(1,1), (1,5041), (1,10078), (2521,7561), (5041,1), (5041,5041), (7561,2521), (10078,1)] := by
    refine lift_good sq h7 2 [2017,641,353] _ (by decide) ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide +kernel⟩
    · decide +kernel
  have h9 : (A % 20160, B % 20160) ∈
      [(1,1), (1,10081), (1,20158), (5041,5041), (5041,15121), (10081,1), (10081,10081), (15121,5041), (20158,1)] := by
    refine lift_good sq h8 2 [4481,193,577,769] _ (by decide) ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide +kernel⟩
    · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h9
  omega

/- A bounded evaluator for units of the Jacobi symbol. A zero can also
mean that the recursion budget was exhausted. Only a nonzero output is
used as a certificate. -/
def charTest : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | k+1, a, b =>
    if b = 1 then 1 else
    if a = 0 then 0 else
    if a % 2 = 0 then
      let v := charTest k (a/2) b
      if b%8 = 3 ∨ b%8 = 5 then -v else v
    else
      let v := charTest k (b%a) a
      if a%4 = 3 ∧ b%4 = 3 then -v else v

lemma charTest_ok (k a b : ℕ) (hb : b % 2 = 1) (h : charTest k a b ≠ 0) :
    jacobiSym a b = charTest k a b := by
  induction k generalizing a b with
  | zero => simp [charTest] at h
  | succ k ih =>
    rw [charTest] at h ⊢
    split
    · subst b
      exact jacobiSym.one_right _
    split
    · simp_all
    split
    · next ha =>
      rw [← jacobiSym.even_odd (a := (a : ℤ)) (by exact_mod_cast ha) hb]
      have hn : charTest k (a / 2) b ≠ 0 := by
        intro ec
        rename_i hb₁ ha₁
        simp [ec, hb₁, ha₁, ha] at h
      have hh := ih (a/2) b hb hn
      simp only [Int.natCast_ediv, Nat.cast_ofNat] at hh
      simp only [hh]
    · next ha =>
      have ha' : a % 2 = 1 := by omega
      have hn : charTest k (b % a) a ≠ 0 := by
        intro ec
        rename_i hb₁ ha₁
        simp [ec, hb₁, ha₁, ha] at h
      have hh := ih (b % a) a ha' hn
      rw [← jacobiSym.quadratic_reciprocity_if ha' hb, jacobiSym.mod_left (b : ℤ) a]
      rw [Int.natCast_emod] at hh
      simp only [hh]

def shifts : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

/-- Closure under squaring checks all exponents that are powers of two. -/
def orbitCheck (c : ℕ) (rs : List ℕ) : Bool :=
  rs.contains (10 % c) && rs.all fun r =>
    rs.contains (r^2 % c) &&
      shifts.any fun v => charTest 32 ((r^v + 1) % c) c == -1

lemma orbit_ok (c : ℕ) (hc : c % 2 = 1) (rs : List ℕ) (hs : orbitCheck c rs = true)
    (k : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v ∣ 315 ∧
      jacobiSym ((((10 : ℕ) ^ (2^k)) ^ v + 1 : ℕ) : ℤ) c = -1 := by
  obtain ⟨h0, hh⟩ := Bool.and_eq_true_iff.mp hs
  have mem : 10 ^ (2^k) % c ∈ rs := by
    induction k with
    | zero => simpa using List.contains_iff_mem.mp h0
    | succ k ih =>
      have he := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh _ ih)).1
      rw [pow_succ, pow_mul, Nat.pow_mod]
      exact List.contains_iff_mem.mp he
  obtain ⟨v,hv,ev⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hh _ mem)).2
  have hv' : 0 < v ∧ v ∣ 315 := by
    have hc' : ∀ v ∈ shifts, 0 < v ∧ v ∣ 315 := by
      simp [shifts]
    exact hc' v hv
  refine ⟨v,hv'.1,hv'.2,?_⟩
  have ee := eq_of_beq ev
  have hj := charTest_ok 32 (((10 ^ (2^k) % c) ^ v + 1) % c) c hc (by omega)
  rw [jacobiSym.mod_left, ← Int.natCast_emod]
  have he : (10 ^ (2^k) % c) ^ v + 1 ≡ (10 ^ (2^k)) ^ v + 1 [MOD c] :=
    (Nat.ModEq.pow v (Nat.mod_mod (10 ^ (2^k)) c : 10 ^ (2^k) % c ≡ 10 ^ (2^k) [MOD c])).add_right 1
  rw [← show ((10 ^ (2^k) % c) ^ v + 1) % c = _ from he, hj, ee]

lemma choose_shift {c : ℕ} (hc : c = 601 ∨ c = 2599 ∨ c = 599) (k : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v ∣ 315 ∧
      jacobiSym ((((10 : ℕ) ^ (2^k)) ^ v + 1 : ℕ) : ℤ) c = -1 := by
  rcases hc with rfl | rfl | rfl
  · exact orbit_ok 601 (by decide)
      [10, 100, 384, 211, 47, 406, 162, 401, 334, 371, 12, 144, 302, 453,
       268, 305, 471, 72, 376, 141, 48, 501] (by decide +kernel) k
  · exact orbit_ok 2599 (by decide)
      [10, 100, 2203, 876, 671, 614, 141, 1688, 840, 1271, 1462, 1066, 593, 784,
       1292, 706, 2027, 2309, 932, 558, 2083, 1158, 2479, 1405, 1384, 2592, 49, 2401,
       219, 1179, 2175, 445, 501, 1497] (by decide +kernel) k
  · exact orbit_ok 599 (by decide)
      [10, 100, 416, 544, 30, 301, 152, 342, 159, 123, 154, 355, 235, 117,
       511, 556, 52, 308, 222, 166, 2, 4, 16, 256, 245, 125, 51, 205,
       95, 40, 402, 473, 302, 156, 376, 12, 144, 370, 328, 363, 588, 121,
       265, 142, 397, 72, 392, 320, 570, 242, 461, 475, 401, 269, 481, 147,
       45, 228, 470, 468, 389, 373, 161, 164, 540, 486, 190, 160, 442, 90,
       313, 332, 8, 64, 502, 424, 76, 385, 272, 307, 206, 506, 263, 284,
       390, 553, 319, 530, 568, 362, 462, 200, 466, 318, 492, 68, 431, 71,
       249, 304, 170, 148, 340, 592, 49, 5, 25, 26, 77, 538, 127, 555,
       139, 153, 48, 507, 78, 94, 450, 38, 246, 17, 289, 260, 512, 381,
       203, 477, 508, 494, 243, 347] (by decide +kernel) k

/-- Remove the largest power of two common to a pair with positive first term. -/
lemma strip (u v : ℕ) (hu : 0 < u) :
    ∃ k i j : ℕ, u = 2^k * i ∧ v = 2^k * j ∧ (i % 2 = 1 ∨ j % 2 = 1) := by
  induction u using Nat.strong_induction_on generalizing v with
  | h u ih =>
    by_cases h : u % 2 = 1 ∨ v % 2 = 1
    · exact ⟨0, u, v, by simp, by simp, h⟩
    obtain ⟨k,i,j,ei,ej,odd⟩ := ih (u/2) (by omega) (v/2) (by omega)
    refine ⟨k+1,i,j,?_,?_,odd⟩
    · rw [pow_succ', mul_assoc, ← ei]
      omega
    · rw [pow_succ', mul_assoc, ← ej]
      omega

def base (k : ℕ) : ℕ := 10 ^ 2 ^ (k+4)

lemma base_div (k : ℕ) : 65536 ∣ base k := by
  unfold base
  exact dvd_trans (show 65536 ∣ (10:ℕ)^16 by decide)
    (Nat.pow_dvd_pow 10 (show 2^4 ≤ 2^(k+4) by
      exact Nat.pow_le_pow_right (by decide) (by omega)))

lemma base_pos (k : ℕ) : 0 < base k := by unfold base; positivity

lemma J_eq {m : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (m : ℤ)]) :
    jacobiSym x m = jacobiSym y m := jacobiSym.mod_left' h

lemma J_square {m : ℕ} {a b : ℤ} (h : a ^ 2 ≡ b [ZMOD (m : ℤ)]) :
    0 ≤ jacobiSym b m := by
  rw [← J_eq h, jacobiSym.pow_left]
  exact sq_nonneg _

lemma neg_power (x v i : ℕ) (hv : v ∣ 315) :
    (x : ℤ)^(315*i) ≡ (-1:ℤ)^(i%2) [ZMOD ((x^v+1 : ℕ) : ℤ)] := by
  obtain ⟨w,hw⟩ := hv
  have hw' : Odd w := (Nat.odd_mul.mp (show Odd (v*w) by rw [← hw]; decide)).2
  have h : (x : ℤ)^v ≡ -1 [ZMOD ((x^v+1 : ℕ) : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1, ?_⟩
    push_cast
    ring
  rw [hw, mul_assoc, pow_mul]
  refine (h.pow (w*i)).trans ?_
  rw [pow_mul, hw'.neg_one_pow]
  have e : (-1:ℤ)^i = (-1:ℤ)^(i%2) := by
    calc
      _ = (-1:ℤ)^(i%2) * ((-1:ℤ)^2)^(i/2) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ = _ := by norm_num
  rw [e]

/-- The mixed branch uses the square of ten times the original root.
The three possible residues are 601, 2599 and 599. -/
lemma mixed {k i j n : ℕ} (odd : i%2 = 1 ∨ j%2 = 1)
    (sq : (n:ℤ)^2 = 1000 * (base k:ℤ)^(315*i) + (base k:ℤ)^(315*j) + 1600) :
    False := by
  obtain ⟨c,hc,ec⟩ : ∃ c : ℕ, (c = 601 ∨ c = 2599 ∨ c = 599) ∧
      (1000:ℤ) * (-1:ℤ)^(i%2) + (-1:ℤ)^(j%2) + 1600 = c := by
    rcases (show i%2 = 1 ∨ i%2 = 0 by omega) with hi|hi <;>
      rcases (show j%2 = 1 ∨ j%2 = 0 by omega) with hj|hj
    · exact ⟨599, by omega, by rw [hi,hj]; norm_num⟩
    · exact ⟨601, by omega, by rw [hi,hj]; norm_num⟩
    · exact ⟨2599, by omega, by rw [hi,hj]; norm_num⟩
    · omega
  obtain ⟨v,hv,hdiv,hneg⟩ := choose_shift hc (k+4)
  let M := base k ^ v + 1
  have hm : M % 4 = 1 := by
    have hd : 4 ∣ base k ^ v :=
      dvd_trans (show 4 ∣ 65536 by decide) ((base_div k).trans (dvd_pow_self _ hv.ne'))
    unfold M
    omega
  have he : (n:ℤ)^2 ≡ c [ZMOD (M:ℤ)] := by
    rw [sq, ← ec]
    exact (((neg_power (base k) v i hdiv).mul_left 1000).add
      (neg_power (base k) v j hdiv)).add_right 1600
  have hn : 0 ≤ jacobiSym c M := J_square he
  rw [jacobiSym.quadratic_reciprocity_one_mod_four'
    (Nat.odd_iff.mpr (by omega)) hm] at hn
  change jacobiSym M c = -1 at hneg
  omega

/- Linear factors at fourth roots of unity. -/
lemma at8 {m : ℕ} (h : m % 8 = 1) :
    jacobiSym (-1) m = 1 ∧ jacobiSym 2 m = 1 ∧ jacobiSym (-2) m = 1 := by
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have h4 : m % 4 = 1 := by omega
  constructor
  · rw [jacobiSym.mod_right _ ho]
    norm_num [h4]
  constructor <;> rw [jacobiSym.mod_right _ ho] <;> norm_num [h]

lemma Jneg {x : ℤ} {m : ℕ} (hm : m % 8 = 1) :
    jacobiSym (-x) m = jacobiSym x m := by
  rw [← neg_one_mul x, jacobiSym.mul_left, (at8 hm).1, one_mul]

lemma Jsquare_mul {x y : ℤ} {m : ℕ} (h : 0 ≤ jacobiSym y m) :
    0 ≤ jacobiSym (x^2*y) m := by
  rw [jacobiSym.mul_left, jacobiSym.pow_left]
  exact mul_nonneg (sq_nonneg _) h

/-- For a positive odd linear form L = ax + b, reciprocity replaces
the modulus x^2 + 1 by L. The numerator then reduces to its norm. -/
lemma linear_test {x r M : ℕ} (a b : ℤ) (hx : x ≡ r [MOD M])
    (hm : (x^2+1)%4 = 1) (hp : 0 ≤ a*x+b) (ho : (a*x+b)%2 = 1)
    (hd : 4 * (a^2+b^2).natAbs ∣ M)
    (neg : jacobiSym (a^2+b^2) (((a*r+b) % (4*(a^2+b^2).natAbs : ℕ) : ℤ).natAbs) = -1)
    (h : 0 ≤ jacobiSym (a*x+b) (x^2+1)) : False := by
  let v := (a*x+b).toNat
  have ev : (v:ℤ) = a*x+b := Int.toNat_of_nonneg hp
  have hvo : Odd v := by
    rw [Nat.odd_iff]
    exact_mod_cast (show (v:ℤ)%2 = 1 by rw [ev, ho])
  rw [← ev, jacobiSym.quadratic_reciprocity_one_mod_four' hvo hm] at h
  have hr : a ^ 2 * ((x^2+1:ℕ):ℤ) ≡ a^2+b^2 [ZMOD (v:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨b - a*x, ?_⟩
    rw [ev]
    push_cast
    ring
  have he := Jsquare_mul (x := a) h
  rw [J_eq hr, jacobiSym.mod_right _ hvo] at he
  have e : (v:ℤ) ≡ a*r+b [ZMOD ((4*(a^2+b^2).natAbs : ℕ):ℤ)] := by
    rw [ev]
    exact ((Int.natCast_modEq_iff.mpr (hx.of_dvd hd)).mul_left a).add_right b
  have ee := congrArg Int.natAbs (show (v:ℤ) % ((4*(a^2+b^2).natAbs:ℕ):ℤ) =
    (a*r+b) % ((4*(a^2+b^2).natAbs:ℕ):ℤ) from e)
  rw [← Int.natCast_emod, Int.natAbs_natCast] at ee
  rw [ee, neg] at he
  omega

lemma rem_congr {x r m : ℕ} (h : x % m = r) : x ≡ r [MOD m] := by
  subst r
  exact (Nat.mod_mod x m).symm

lemma base_even (k : ℕ) : base k % 8 = 0 :=
  Nat.mod_eq_zero_of_dvd ((by decide : 8 ∣ 65536).trans (base_div k))

lemma even_mod (k : ℕ) :
    base k % 13192 = 256 ∨ base k % 13192 = 12768 ∨ base k % 13192 = 8280 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : base (k+1) = (base k)^2 := by
      unfold base
      rw [show k+1+4 = k+4+1 by omega, pow_succ, pow_mul]
    rcases ih with h|h|h <;> rw [e, Nat.pow_mod, h] <;> decide

lemma aligned_mod (k : ℕ) :
    base k % 164 = 92 ∨ base k % 164 = 100 ∨
    base k % 164 = 160 ∨ base k % 164 = 16 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : base (k+1) = (base k)^2 := by
      unfold base
      rw [show k+1+4 = k+4+1 by omega, pow_succ, pow_mul]
    rcases ih with h|h|h|h <;> rw [e, Nat.pow_mod, h] <;> decide

/-- The four cases in which exactly one of the divided exponents is odd. -/
lemma opposed_parity {k : ℕ} {b : ℤ}
    (hb : b = 13 ∨ b = -13 ∨ b = 3 ∨ b = -3)
    (h : 0 ≤ jacobiSym (5*(base k:ℤ)+b) (base k^2+1)) : False := by
  have hx := base_even k
  have hp : 8 ≤ base k := by have := base_pos k; omega
  have hm : (base k^2+1)%4 = 1 := by
    rw [Nat.add_mod, Nat.pow_mod, show base k%4 = 0 by omega]
  rcases hb with rfl|rfl|rfl|rfl <;> rcases even_mod k with e|e|e <;>
    exact linear_test 5 _ (rem_congr e) hm
      (by omega) (by omega) (by decide) (by norm_num) h

lemma aligned_linear {k : ℕ} {b : ℤ} (hb : b = 5 ∨ b = -5)
    (h : 0 ≤ jacobiSym (4*(base k:ℤ)+b) (base k^2+1))
    (h' : 0 ≤ jacobiSym (4*((base k^9:ℕ):ℤ)+b) ((base k^9)^2+1)) : False := by
  have hx := base_even k
  have hy : (base k ^ 9)%8 = 0 := by rw [Nat.pow_mod,hx]
  have hp : 8 ≤ base k := by have := base_pos k; omega
  have hq : 8 ≤ base k^9 := hp.trans (Nat.le_self_pow (by decide) _)
  have hm : (base k^2+1)%4 = 1 := by
    rw [Nat.add_mod, Nat.pow_mod, show base k%4 = 0 by omega]
  have hn : ((base k^9)^2+1)%4 = 1 := by
    rw [Nat.add_mod, Nat.pow_mod, show (base k^9)%4 = 0 by omega]
  rcases hb with rfl|rfl <;> rcases aligned_mod k with e|e|e|e
  · exact linear_test 4 _ (Nat.ModEq.pow 9 (rem_congr e)) hn
      (by omega) (by omega) (by decide) (by norm_num) h'
  · exact linear_test 4 _ (Nat.ModEq.pow 9 (rem_congr e)) hn
      (by omega) (by omega) (by decide) (by norm_num) h'
  · exact linear_test 4 _ (rem_congr e) hm (by omega) (by omega) (by decide) (by norm_num) h
  · exact linear_test 4 _ (rem_congr e) hm (by omega) (by omega) (by decide) (by norm_num) h
  · exact linear_test 4 _ (rem_congr e) hm (by omega) (by omega) (by decide) (by norm_num) h
  · exact linear_test 4 _ (rem_congr e) hm (by omega) (by omega) (by decide) (by norm_num) h
  · exact linear_test 4 _ (Nat.ModEq.pow 9 (rem_congr e)) hn
      (by omega) (by omega) (by decide) (by norm_num) h'
  · exact linear_test 4 _ (Nat.ModEq.pow 9 (rem_congr e)) hn
      (by omega) (by omega) (by decide) (by norm_num) h'

/- Eighth roots. All the reciprocity signs below are kept explicit.
In particular, the common factor three is removed only in one case. -/
def moveSign (u q : ℕ) : ℤ :=
  jacobiSym 32 (u%128) * if q%4 = 3 ∧ u%4 = 3 then -1 else 1

lemma move_eq {u q : ℕ} (hu : Odd u) (hq : Odd q) :
    jacobiSym (32*(q:ℤ)) u = moveSign u q * jacobiSym u q := by
  rw [jacobiSym.mul_left, jacobiSym.mod_right 32 hu,
    ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hq) (Nat.odd_iff.mp hu)]
  unfold moveSign
  change jacobiSym 32 (u % 128) * _ = _
  split <;> ring

lemma oct_mod (k : ℕ) : (base k ^ 9) % 51072 = 6784 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have e : base (k+1)^9 = (base k^9)^2 := by
      unfold base
      rw [show k+1+4 = k+4+1 by omega, pow_succ 2 (k+4), pow_mul]
      ring
    rw [e, Nat.pow_mod, ih]

lemma oct_x (k : ℕ) : ∃ y : ℤ, ((base k ^ 9 : ℕ):ℤ) = y^2 := by
  refine ⟨((10:ℤ)^2^(k+3))^9, ?_⟩
  unfold base
  push_cast
  rw [show k+4 = k+3+1 by omega, pow_succ 2 (k+3), pow_mul]
  ring

lemma mult_t {x : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hx : x%8 = 0) (hp : 8 ≤ x) (hxx : ∃ y : ℤ, (x:ℤ) = y^2) :
    0 ≤ jacobiSym ((x:ℤ)^3+s*x) (x^4+1) := by
  obtain ⟨y,hy⟩ := hxx
  let v := ((x:ℤ)^2+s).toNat
  have hle : 64 ≤ (x:ℤ)^2 := by exact_mod_cast (Nat.pow_le_pow_left hp 2)
  have ev : (v:ℤ) = (x:ℤ)^2+s := Int.toNat_of_nonneg (by omega)
  have hm : (x^4+1)%4 = 1 := by rw [Nat.add_mod,Nat.pow_mod,show x%4 = 0 by omega]
  have hx' : (x:ℤ)^2 % 8 = 0 := by
    exact_mod_cast (show x^2%8 = 0 by rw [Nat.pow_mod, hx])
  have hvo : Odd v := Nat.odd_iff.mpr (by omega)
  have he : ((x^4+1:ℕ):ℤ) ≡ 2 [ZMOD (v:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨s-(x:ℤ)^2,?_⟩
    rw [ev]
    push_cast
    rcases hs with rfl|rfl <;> ring
  have hv : jacobiSym v (x^4+1) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hvo hm, J_eq he,
      jacobiSym.mod_right _ hvo]
    change jacobiSym 2 (v % 8) = 1
    rcases (show v%8 = 1 ∨ v%8 = 7 by omega) with h|h <;> rw [h] <;> norm_num
  rw [show (x:ℤ)^3 + s*x = y^2 * (v:ℤ) by rw [← hy, ev]; ring]
  exact Jsquare_mul (by rw [hv]; decide)

lemma oct_step {x u v q d : ℕ} {s w R : ℤ}
    (hs : s = 1 ∨ s = -1) (hw : w = 1 ∨ w = -1)
    (hd : d ≠ 0)
    (eu : (d:ℤ)*u = 4*((x:ℤ)^3+s*x) - 5*s*w)
    (ev : (d:ℤ)*v = 4*x + 5*w)
    (eq : 2*(d:ℤ)*q = (x:ℤ)^2 + 2*s)
    (er : (d:ℤ)*R = 25 + 32*s)
    (hu : Odd u) (hv : Odd v) (hq : Odd q)
    (hm : (x^4+1)%4 = 1)
    (sm : moveSign u q * jacobiSym (-s) q = moveSign v q)
    (hJ : jacobiSym d (x^4+1) * jacobiSym R u = -jacobiSym R v)
    (hn : jacobiSym R v ≠ 0) :
    jacobiSym (4*((x:ℤ)^3+s*x) - 5*s*w) (x^4+1) = -1 := by
  have dd : (d:ℤ) ≠ 0 := by exact_mod_cast hd
  have ss : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  have ww : w^2 = 1 := by rcases hw with rfl|rfl <;> norm_num
  have e₁ : (u:ℤ) ≡ -s * v [ZMOD (q:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-8*(x:ℤ),?_⟩
    apply mul_left_cancel₀ dd
    linear_combination -eu - s * ev + 4 * (x:ℤ) * eq
  have ha : jacobiSym (32*(q:ℤ)) u = jacobiSym (32*(q:ℤ)) v := by
    rw [move_eq hu hq, move_eq hv hq, J_eq e₁, jacobiSym.mul_left, ← mul_assoc, sm]
  have e₂ : 32*(q:ℤ) ≡ R [ZMOD (v:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨5*w-4*x,?_⟩
    apply mul_left_cancel₀ dd
    linear_combination er - 16 * eq - (5*w-4*x)*ev - 25*ww
  have e₃ : 32*(q:ℤ)*((x^4+1:ℕ):ℤ) ≡ R [ZMOD (u:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(4*((x:ℤ)^3+s*x) + 5*s*w),?_⟩
    push_cast
    apply mul_left_cancel₀ dd
    linear_combination er - 16*((x:ℤ)^4+1)*eq +
      (4*((x:ℤ)^3+s*x) + 5*s*w)*eu + (16*(x:ℤ)^2 - 25*w^2)*ss - 25*ww
  rw [← J_eq e₃, jacobiSym.mul_left, ha, J_eq e₂] at hJ
  rw [← eu, jacobiSym.mul_left,
    jacobiSym.quadratic_reciprocity_one_mod_four' hu hm]
  apply mul_left_cancel₀ hn
  linear_combination hJ

lemma oct_data (x : ℕ) (h : x % 51072 = 6784) :
    (x:ℤ) % 51072 = 6784 ∧ (x:ℤ)^2 % 51072 = 6784 ∧
    (x:ℤ)^3 % 51072 = 6784 ∧ (x^4+1)%51072 = 6785 ∧ (x:ℤ)^3 ≥ 2*x := by
  have h' : (x:ℤ) % 51072 = 6784 := by exact_mod_cast h
  have h₂ : x^2 % 51072 = 6784 := by rw [Nat.pow_mod,h]
  have h₃ : x^3 % 51072 = 6784 := by rw [Nat.pow_mod,h]
  have h₄ : (x^4+1)%51072 = 6785 := by rw [Nat.add_mod,Nat.pow_mod,h]
  refine ⟨h', by exact_mod_cast h₂, by exact_mod_cast h₃, h₄, ?_⟩
  have hx : (2:ℤ) ≤ x := by omega
  nlinarith [mul_nonneg (show 0 ≤ (x:ℤ) by omega) (show 0 ≤ (x:ℤ)^2 - 2 by nlinarith)]

set_option maxHeartbeats 900000 in
lemma oct_case1 (x : ℕ) (h : x % 51072 = 6784) :
    jacobiSym (4*((x:ℤ)^3+(1)*x) - 5*(1)*(1)) (x^4+1) = -1 := by
  obtain ⟨hx,hx₂,hx₃,hm,hge⟩ := oct_data x h
  let u := ((4*((x:ℤ)^3+(1)*x) - 5*(1)*(1)) / 3).toNat
  let v := ((4*(x:ℤ) + 5*(1)) / 3).toNat
  have hsq := sq_nonneg (x:ℤ)
  let q := (((x:ℤ)^2 + 2*(1)) / 6).toNat
  have eu : (3:ℤ)*u = (4*((x:ℤ)^3+(1)*x) - 5*(1)*(1)) := by unfold u; omega
  have ev : (3:ℤ)*v = (4*(x:ℤ) + 5*(1)) := by unfold v; omega
  have eq : 2*(3:ℤ)*q = ((x:ℤ)^2 + 2*(1)) := by unfold q; omega
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have hv : Odd v := Nat.odd_iff.mpr (by omega)
  have hq : Odd q := Nat.odd_iff.mpr (by omega)
  have hm' : Odd (x^4+1) := Nat.odd_iff.mpr (by omega)
  have ju : jacobiSym (19) u = jacobiSym (19) 1 := by
    rw [jacobiSym.mod_right _ hu]
    change jacobiSym (19) (u % 76) = _
    rw [show u % 76 = 1 by omega]
  have jv : jacobiSym (19) v = jacobiSym (19) 3 := by
    rw [jacobiSym.mod_right _ hv]
    change jacobiSym (19) (v % 76) = _
    rw [show v % 76 = 3 by omega]
  refine oct_step (d := 3) (R := 19) (s := 1) (w := 1)
    (by decide) (by decide) (by decide) eu ev eq (by norm_num) hu hv hq (by omega) ?_ ?_ ?_
  · unfold moveSign
    rw [jacobiSym.mod_right _ hq]
    norm_num [show q%4 = 3 by omega, show u%4 = 1 by omega, show v%4 = 3 by omega,
      show u%128 = 41 by omega, show v%128 = 87 by omega]
  · rw [ju, jv, jacobiSym.mod_right _ hm']
    norm_num [show (x^4+1)%12 = 5 by omega]
  · rw [jv]
    norm_num

set_option maxHeartbeats 900000 in
lemma oct_case2 (x : ℕ) (h : x % 51072 = 6784) :
    jacobiSym (4*((x:ℤ)^3+(1)*x) - 5*(1)*(-1)) (x^4+1) = -1 := by
  obtain ⟨hx,hx₂,hx₃,hm,hge⟩ := oct_data x h
  let u := ((4*((x:ℤ)^3+(1)*x) - 5*(1)*(-1)) / 1).toNat
  let v := ((4*(x:ℤ) + 5*(-1)) / 1).toNat
  have hsq := sq_nonneg (x:ℤ)
  let q := (((x:ℤ)^2 + 2*(1)) / 2).toNat
  have eu : (1:ℤ)*u = (4*((x:ℤ)^3+(1)*x) - 5*(1)*(-1)) := by unfold u; omega
  have ev : (1:ℤ)*v = (4*(x:ℤ) + 5*(-1)) := by unfold v; omega
  have eq : 2*(1:ℤ)*q = ((x:ℤ)^2 + 2*(1)) := by unfold q; omega
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have hv : Odd v := Nat.odd_iff.mpr (by omega)
  have hq : Odd q := Nat.odd_iff.mpr (by omega)
  have hm' : Odd (x^4+1) := Nat.odd_iff.mpr (by omega)
  have ju : jacobiSym (57) u = jacobiSym (57) 13 := by
    rw [jacobiSym.mod_right _ hu]
    change jacobiSym (57) (u % 228) = _
    rw [show u % 228 = 13 by omega]
  have jv : jacobiSym (57) v = jacobiSym (57) 227 := by
    rw [jacobiSym.mod_right _ hv]
    change jacobiSym (57) (v % 228) = _
    rw [show v % 228 = 227 by omega]
  refine oct_step (d := 1) (R := 57) (s := 1) (w := -1)
    (by decide) (by decide) (by decide) eu ev eq (by norm_num) hu hv hq (by omega) ?_ ?_ ?_
  · unfold moveSign
    rw [jacobiSym.mod_right _ hq]
    norm_num [show q%4 = 1 by omega, show u%4 = 1 by omega, show v%4 = 3 by omega,
      show u%128 = 5 by omega, show v%128 = 123 by omega]
  · rw [ju, jv, jacobiSym.mod_right _ hm']
    norm_num [show (x^4+1)%4 = 1 by omega]
  · rw [jv]
    norm_num

set_option maxHeartbeats 900000 in
lemma oct_case3 (x : ℕ) (h : x % 51072 = 6784) :
    jacobiSym (4*((x:ℤ)^3+(-1)*x) - 5*(-1)*(1)) (x^4+1) = -1 := by
  obtain ⟨hx,hx₂,hx₃,hm,hge⟩ := oct_data x h
  let u := ((4*((x:ℤ)^3+(-1)*x) - 5*(-1)*(1)) / 1).toNat
  let v := ((4*(x:ℤ) + 5*(1)) / 1).toNat
  have hsq := sq_nonneg (x:ℤ)
  let q := (((x:ℤ)^2 + 2*(-1)) / 2).toNat
  have eu : (1:ℤ)*u = (4*((x:ℤ)^3+(-1)*x) - 5*(-1)*(1)) := by unfold u; omega
  have ev : (1:ℤ)*v = (4*(x:ℤ) + 5*(1)) := by unfold v; omega
  have eq : 2*(1:ℤ)*q = ((x:ℤ)^2 + 2*(-1)) := by unfold q; omega
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have hv : Odd v := Nat.odd_iff.mpr (by omega)
  have hq : Odd q := Nat.odd_iff.mpr (by omega)
  have hm' : Odd (x^4+1) := Nat.odd_iff.mpr (by omega)
  have ju : jacobiSym (-7) u = jacobiSym (-7) 5 := by
    rw [jacobiSym.mod_right _ hu]
    change jacobiSym (-7) (u % 28) = _
    rw [show u % 28 = 5 by omega]
  have jv : jacobiSym (-7) v = jacobiSym (-7) 9 := by
    rw [jacobiSym.mod_right _ hv]
    change jacobiSym (-7) (v % 28) = _
    rw [show v % 28 = 9 by omega]
  refine oct_step (d := 1) (R := -7) (s := -1) (w := 1)
    (by decide) (by decide) (by decide) eu ev eq (by norm_num) hu hv hq (by omega) ?_ ?_ ?_
  · unfold moveSign
    rw [jacobiSym.mod_right _ hq]
    norm_num [show q%4 = 3 by omega, show u%4 = 1 by omega, show v%4 = 1 by omega,
      show u%128 = 5 by omega, show v%128 = 5 by omega]
  · rw [ju, jv, jacobiSym.mod_right _ hm']
    norm_num [show (x^4+1)%4 = 1 by omega]
  · rw [jv]
    norm_num

set_option maxHeartbeats 900000 in
lemma oct_case4 (x : ℕ) (h : x % 51072 = 6784) :
    jacobiSym (4*((x:ℤ)^3+(-1)*x) - 5*(-1)*(-1)) (x^4+1) = -1 := by
  obtain ⟨hx,hx₂,hx₃,hm,hge⟩ := oct_data x h
  let u := ((4*((x:ℤ)^3+(-1)*x) - 5*(-1)*(-1)) / 1).toNat
  let v := ((4*(x:ℤ) + 5*(-1)) / 1).toNat
  have hsq := sq_nonneg (x:ℤ)
  let q := (((x:ℤ)^2 + 2*(-1)) / 2).toNat
  have eu : (1:ℤ)*u = (4*((x:ℤ)^3+(-1)*x) - 5*(-1)*(-1)) := by unfold u; omega
  have ev : (1:ℤ)*v = (4*(x:ℤ) + 5*(-1)) := by unfold v; omega
  have eq : 2*(1:ℤ)*q = ((x:ℤ)^2 + 2*(-1)) := by unfold q; omega
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have hv : Odd v := Nat.odd_iff.mpr (by omega)
  have hq : Odd q := Nat.odd_iff.mpr (by omega)
  have hm' : Odd (x^4+1) := Nat.odd_iff.mpr (by omega)
  have ju : jacobiSym (-7) u = jacobiSym (-7) 23 := by
    rw [jacobiSym.mod_right _ hu]
    change jacobiSym (-7) (u % 28) = _
    rw [show u % 28 = 23 by omega]
  have jv : jacobiSym (-7) v = jacobiSym (-7) 27 := by
    rw [jacobiSym.mod_right _ hv]
    change jacobiSym (-7) (v % 28) = _
    rw [show v % 28 = 27 by omega]
  refine oct_step (d := 1) (R := -7) (s := -1) (w := -1)
    (by decide) (by decide) (by decide) eu ev eq (by norm_num) hu hv hq (by omega) ?_ ?_ ?_
  · unfold moveSign
    rw [jacobiSym.mod_right _ hq]
    norm_num [show q%4 = 3 by omega, show u%4 = 3 by omega, show v%4 = 3 by omega,
      show u%128 = 123 by omega, show v%128 = 123 by omega]
  · rw [ju, jv, jacobiSym.mod_right _ hm']
    norm_num [show (x^4+1)%4 = 1 by omega]
  · rw [jv]
    norm_num

/-- Multiplying by t = x^3 + s x replaces 16 + 10 w t by four
times the cubic expression evaluated above, since t^2 = -2s modulo
x^4 + 1. -/
lemma oct_exclude {x : ℕ} {s w : ℤ} (hs : s = 1 ∨ s = -1)
    (hw : w = 1 ∨ w = -1) (hx : x%51072 = 6784)
    (hxx : ∃ y : ℤ, (x:ℤ) = y^2)
    (h : 0 ≤ jacobiSym (16+10*w*((x:ℤ)^3+s*x)) (x^4+1)) : False := by
  have j : jacobiSym (4*((x:ℤ)^3+s*x) - 5*s*w) (x^4+1) = -1 := by
    rcases hs with rfl|rfl <;> rcases hw with rfl|rfl
    · exact oct_case1 x hx
    · exact oct_case2 x hx
    · exact oct_case3 x hx
    · exact oct_case4 x hx
  have hmul := mul_nonneg (mult_t hs (by omega : x%8 = 0) (by omega) hxx) h
  have he : ((x:ℤ)^3+s*x)*(16+10*w*((x:ℤ)^3+s*x)) ≡
      4*(4*((x:ℤ)^3+s*x) - 5*s*w) [ZMOD ((x^4+1:ℕ):ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-10*w*((x:ℤ)^2+2*s),?_⟩
    push_cast
    rcases hs with rfl|rfl <;> ring
  have ho : Odd (x^4+1) := by
    obtain ⟨_,_,_,hm,_⟩ := oct_data x hx
    exact Nat.odd_iff.mpr (by omega)
  rw [← jacobiSym.mul_left, J_eq he, jacobiSym.mul_left, j,
    jacobiSym.at_four ho] at hmul
  norm_num at hmul

/-- Reduce an exponent using x^d = -1 modulo x^d+1. -/
def shortPow (x : ℤ) (d i : ℕ) : ℤ :=
  if i < d then x^i else -(x^(i-d))

lemma shorten (x d i : ℕ) (_hd : 0 < d) :
    (x:ℤ)^i ≡ shortPow x d (i%(2*d)) [ZMOD ((x^d+1:ℕ):ℤ)] := by
  have hm : (x:ℤ)^d ≡ -1 [ZMOD ((x^d+1:ℕ):ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1,?_⟩
    push_cast
    ring
  have hf : (x:ℤ)^(2*d) ≡ 1 [ZMOD ((x^d+1:ℕ):ℤ)] := by
    rw [Nat.mul_comm, pow_mul]
    simpa using hm.pow 2
  have he : (x:ℤ)^i ≡ (x:ℤ)^(i%(2*d)) [ZMOD ((x^d+1:ℕ):ℤ)] := by
    calc
      _ = (x:ℤ)^(i%(2*d))*((x:ℤ)^(2*d))^(i/(2*d)) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ (x:ℤ)^(i%(2*d))*1^(i/(2*d)) [ZMOD ((x^d+1:ℕ):ℤ)] := (hf.pow _).mul_left _
      _ = _ := by simp
  refine he.trans ?_
  unfold shortPow
  split
  · exact Int.ModEq.refl _
  · next h =>
    have hh := hm.mul_right ((x:ℤ)^(i%(2*d)-d))
    rw [← pow_add, Nat.add_sub_of_le (le_of_not_gt h), neg_one_mul] at hh
    exact hh

lemma residue {x i j : ℕ} {n : ℤ}
    (h : n^2 = 16 + 10*((x:ℤ)^i + (x:ℤ)^j)) (d : ℕ) (hd : 0 < d) :
    0 ≤ jacobiSym (16 + 10*(shortPow x d (i%(2*d)) + shortPow x d (j%(2*d)))) (x^d+1) := by
  apply J_square (a := n)
  rw [h]
  exact (((shorten x d i hd).add (shorten x d j hd)).mul_left 10).add_left 16

lemma remove_two {x : ℕ} {c z : ℤ} (hc : c=2 ∨ c= -2) (hx : x%8 = 0)
    (h : 0 ≤ jacobiSym (c*z) (x^2+1)) :
    0 ≤ jacobiSym z (x^2+1) := by
  have hm : (x^2+1)%8 = 1 := by rw [Nat.add_mod, Nat.pow_mod, hx]
  have he : jacobiSym c (x^2+1) = 1 := by
    rcases hc with rfl|rfl
    · exact (at8 hm).2.1
    · exact (at8 hm).2.2
  rwa [jacobiSym.mul_left, he, one_mul] at h

lemma lin_transform {x : ℕ} {b : ℤ} (hx : x%8=0) (hxx : ∃ y : ℤ, (x:ℤ) = y^2)
    (h : 0 ≤ jacobiSym (16-4*b*x) (x^2+1)) :
    0 ≤ jacobiSym (4*(x:ℤ)+b) (x^2+1) := by
  have hm : (x^2+1)%8 = 1 := by rw [Nat.add_mod, Nat.pow_mod, hx]
  have e : (x:ℤ)*(16-4*b*x) ≡ 4*(4*(x:ℤ)+b) [ZMOD ((x^2+1:ℕ):ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨4*b,?_⟩
    push_cast
    ring
  obtain ⟨y,hy⟩ := hxx
  have hg := Jsquare_mul (x := y) h
  rw [← hy, J_eq e, jacobiSym.mul_left, jacobiSym.at_four
    (show Odd (x^2+1) from Nat.odd_iff.mpr (by omega)), one_mul] at hg
  exact hg

lemma one_odd {k i j : ℕ} {n : ℤ}
    (hi : i%2 = 1) (he : j%4 ≠ i%4) (hd : (i+j)%4 ≠ 0)
    (h : n^2 = 16+10*((base k:ℤ)^(9*i)+(base k:ℤ)^(9*j))) : False := by
  have ha := residue h 2 (by decide)
  have hj : j % 4 = 0 ∨ j % 4 = 2 := by omega
  rw [show 9*i%(2*2) = i%4 by omega, show 9*j%(2*2) = j%4 by omega] at ha
  rcases (show i%4 = 1 ∨ i%4 = 3 by omega) with a|a <;>
    rcases hj with b|b <;> rw [a,b] at ha <;> norm_num [shortPow] at ha
  · apply opposed_parity (k:=k) (b:=13) (by decide)
    apply remove_two (c:=2) (by decide) (base_even k)
    convert ha using 2
    ring
  · apply opposed_parity (k:=k) (b:=3) (by decide)
    apply remove_two (c:=2) (by decide) (base_even k)
    convert ha using 2
    ring
  · apply opposed_parity (k:=k) (b:= -13) (by decide)
    apply remove_two (c:= -2) (by decide) (base_even k)
    convert ha using 2
    ring
  · apply opposed_parity (k:=k) (b:= -3) (by decide)
    apply remove_two (c:= -2) (by decide) (base_even k)
    convert ha using 2
    ring

lemma base_square (k : ℕ) : ∃ y : ℤ, (base k : ℤ) = y^2 := by
  refine ⟨(10:ℤ)^2^(k+3), ?_⟩
  unfold base
  push_cast
  rw [show k+4 = k+3+1 by omega, pow_succ 2 (k+3), pow_mul]

lemma both_aligned {k i j : ℕ} {n : ℤ}
    (hi : i%2 = 1) (he : j%4 = i%4)
    (h : n^2 = 16+10*((base k:ℤ)^(9*i)+(base k:ℤ)^(9*j))) : False := by
  have ha := residue h 2 (by decide)
  have h' : n^2 = 16+10*((((base k)^9:ℕ):ℤ)^i+(((base k)^9:ℕ):ℤ)^j) := by
    simpa only [Nat.cast_pow, pow_mul] using h
  have hb := residue h' 2 (by decide)
  have hy : base k ^ 9 % 8 = 0 := by rw [Nat.pow_mod, base_even]
  rw [show 9*i%(2*2) = i%4 by omega, show 9*j%(2*2) = j%4 by omega, he] at ha
  rw [show j%(2*2) = i%(2*2) from he] at hb
  rcases (show i%4 = 1 ∨ i%4 = 3 by omega) with a|a
  · apply aligned_linear (k:=k) (b:= -5) (by decide)
    · apply lin_transform (base_even k) (base_square k)
      rw [a] at ha
      norm_num [shortPow] at ha
      convert ha using 2
      ring
    · apply lin_transform hy (oct_x k)
      rw [show i%(2*2) = 1 from a] at hb
      norm_num [shortPow] at hb
      convert hb using 2
      push_cast
      ring
  · apply aligned_linear (k:=k) (b:=5) (by decide)
    · apply lin_transform (base_even k) (base_square k)
      rw [a] at ha
      norm_num [shortPow] at ha
      convert ha using 2
      ring
    · apply lin_transform hy (oct_x k)
      rw [show i%(2*2) = 3 from a] at hb
      norm_num [shortPow] at hb
      convert hb using 2
      push_cast
      ring

lemma both_opposite {k i j : ℕ} {n : ℤ}
    (hi : i%2 = 1) (he : (i+j)%4 = 0)
    (h : n^2 = 16+10*((base k:ℤ)^(9*i)+(base k:ℤ)^(9*j))) : False := by
  have h' : n^2 = 16+10*((((base k)^9:ℕ):ℤ)^i+(((base k)^9:ℕ):ℤ)^j) := by
    simpa only [Nat.cast_pow, pow_mul] using h
  have hb := residue h' 4 (by decide)
  have cases : (i%8=1 ∧ j%8=3) ∨ (i%8=3 ∧ j%8=1) ∨
      (i%8=5 ∧ j%8=7) ∨ (i%8=7 ∧ j%8=5) ∨
      (i%8=3 ∧ j%8=5) ∨ (i%8=5 ∧ j%8=3) ∨
      (i%8=1 ∧ j%8=7) ∨ (i%8=7 ∧ j%8=1) := by omega
  rw [show (2*4:ℕ) = 8 by decide] at hb
  rcases cases with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rw [a,b] at hb <;> norm_num [shortPow] at hb
  · apply oct_exclude (s:=1) (w:=1) (by decide) (by decide) (oct_mod k) (oct_x k)
    convert hb using 2
    push_cast
    ring
  · apply oct_exclude (s:=1) (w:=1) (by decide) (by decide) (oct_mod k) (oct_x k)
    convert hb using 2
    push_cast
    ring
  · apply oct_exclude (s:=1) (w:=-1) (by decide) (by decide) (oct_mod k) (oct_x k)
    convert hb using 2
    push_cast
    ring
  · apply oct_exclude (s:=1) (w:=-1) (by decide) (by decide) (oct_mod k) (oct_x k)
    convert hb using 2
    push_cast
    ring
  · apply oct_exclude (s:=-1) (w:=1) (by decide) (by decide) (oct_mod k) (oct_x k)
    convert hb using 2
    push_cast
    ring
  · apply oct_exclude (s:=-1) (w:=1) (by decide) (by decide) (oct_mod k) (oct_x k)
    convert hb using 2
    push_cast
    ring
  · apply oct_exclude (s:=-1) (w:=-1) (by decide) (by decide) (oct_mod k) (oct_x k)
    convert hb using 2
    push_cast
    ring
  · apply oct_exclude (s:=-1) (w:=-1) (by decide) (by decide) (oct_mod k) (oct_x k)
    convert hb using 2
    push_cast
    ring

lemma same_with_odd {k i j : ℕ} {n : ℤ} (hi : i%2 = 1)
    (h : n^2 = 16+10*((base k:ℤ)^(9*i)+(base k:ℤ)^(9*j))) : False := by
  by_cases he : j%4 = i%4
  · exact both_aligned hi he h
  by_cases hd : (i+j)%4 = 0
  · exact both_opposite hi hd h
  exact one_odd hi he hd h

/-- The sieve puts the displacements in 5040 times the integers.
Here 5040 = 315 * 2^4 and 315 = 9 * 35. -/
lemma normalise {u v : ℕ} (hu : 0 < u) :
    ∃ k i j : ℕ, (i%2 = 1 ∨ j%2 = 1) ∧
      (10:ℤ)^(5040*u) = (base k:ℤ)^(315*i) ∧
      (10:ℤ)^(5040*v) = (base k:ℤ)^(315*j) := by
  obtain ⟨k,i,j,ei,ej,ho⟩ := strip u v hu
  refine ⟨k,i,j,ho,?_,?_⟩
  · unfold base
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ei, pow_add]
    congr 1
    ring
  · unfold base
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ej, pow_add]
    congr 1
    ring

lemma mixed_end {A B n : ℕ} (hA : 2 ≤ A) (a : A%20160 = 1)
    (b : B%20160 = 20158) (sq : n^2 = 10^A + 10^B + 16) : False := by
  let u := (A-1)/5040
  let v := (B+2)/5040
  have ea : A = 5040*u+1 := by unfold u; omega
  have eb : B+2 = 5040*v := by unfold v; omega
  obtain ⟨k,i,j,ho,ei,ej⟩ := normalise (v:=v) (u:=u) (by omega)
  apply mixed (k:=k) (n:=10*n) ho
  have h : (n:ℤ)^2 = 10^A + 10^B + 16 := by exact_mod_cast sq
  push_cast
  rw [← ei, ← ej, ← eb, pow_add (10:ℤ) B]
  rw [show (10*(n:ℤ))^2 = 100*(n:ℤ)^2 by ring, h, ea, pow_add]
  ring

/-- No square has this form, without any size bound on the root. -/
theorem no_square (n A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    n^2 ≠ 10^A + 10^B + 16 := by
  intro sq
  rcases sieve sq with ⟨a,b⟩ | ⟨a,b⟩ | ⟨b,a⟩
  · let u := (A-1)/5040
    let v := (B-1)/5040
    have ea : A = 5040*u+1 := by unfold u; omega
    have eb : B = 5040*v+1 := by unfold v; omega
    obtain ⟨k,i,j,ho,ei,ej⟩ := normalise (v:=v) (u:=u) (by omega)
    have h : (n:ℤ)^2 = 10^A + 10^B + 16 := by exact_mod_cast sq
    rw [ea, eb, pow_succ (10:ℤ) (5040*u), pow_succ (10:ℤ) (5040*v), ei, ej,
      show 315*i = 9*(35*i) by omega, show 315*j = 9*(35*j) by omega] at h
    rcases ho with hi|hj
    · apply same_with_odd (k:=k) (i:=35*i) (j:=35*j) (n:=n) (by omega)
      rw [h]
      ring
    · apply same_with_odd (k:=k) (i:=35*j) (j:=35*i) (n:=n) (by omega)
      rw [h]
      ring
  · exact mixed_end hA a b sq
  · exact mixed_end (n:=n) hB b a (by rw [add_comm (10^B : ℕ)]; exact sq)

end DecimalSixteen

theorem OMA.solution : OMA.R_mo_461569_R1.H2 := by
  intro n a b _ _ he
  apply DecimalSixteen.no_square n (a+2) (b+2) (by omega) (by omega)
  rw [he, pow_add, pow_add (10:ℕ) b]
  ring
