import OMAReductions.R_mo_282159_R1_H2_R1

/-!
# Binary carries in Bogdanov's recurrence

Source: MathOverflow 282159 (Ilya Bogdanov). The parent by @parton69
uses the valuation of a binomial coefficient after entry into a reserve.
This argument works on arbitrary aligned blocks, without a reserve or an
assumption on earlier blocks. The numerical observations on dyadic
blocks by @sashaMSU motivated this analysis.

Write x,y for the two factors in either order. Their difference is a fixed
odd integer and i*x(i+1) = x(i)*(i+y(i)). In a block s+1,...,s+2^q
with 2^q dividing s, seek a gain of at least q in the order at 2 of x,
starting with an even x(s+1).

* high_block proves this when the initial order is at least q-1. Truncate
  the order at q-1 and count binary carries. Equality at that lower bound
  would force the same residue at two indices half a block apart.
* sixteen gives divisibility by 16 at every multiple of eight.
* A minimal failure would require two adjacent halves both tight, meaning
  their order gains equal the half-block exponent k. H1 isolates one
  possible configuration of three offset bits for a tight right half.
  H2 rules out a tight left half in that configuration. Both remain open.
-/
namespace OMA.R_mo_282159_R1_H2_R1_H2_R1

open Finset

lemma order_iff {x : ℕ} (hx : 0 < x) {a : ℕ} : 2^a ∣ x ↔ a ≤ x.factorization 2 :=
  Nat.prime_two.pow_dvd_iff_le_factorization hx.ne'

lemma shift_mod (m a : ℕ) (hm : 0 < m) :
    (a+1)%m = if m ∣ a+1 then 0 else a%m+1 := by
  split
  · exact Nat.mod_eq_zero_of_dvd ‹_›
  · have h := Nat.mod_lt a hm
    have ne : (a+1)%m ≠ 0 := mt Nat.dvd_of_mod_eq_zero ‹_›
    rw [← Nat.mod_add_mod] at ne ⊢
    have : a%m + 1 < m := by
      by_contra! hh
      rw [show a%m + 1 = m by omega, Nat.mod_self] at ne
      contradiction
    exact Nat.mod_eq_of_lt this

lemma carry_bit (M D : ℕ) (hM : 0 < M) (hd : 0 < D%M) :
    ∃ b : ℕ → ℕ, b 1 = 0 ∧
      (∀ j : ℕ, 0 < j → M ∣ j → b j = 1) ∧
      (∀ j : ℕ, 0 < j → M ∣ j + D → b j = 0) ∧
      ∀ j : ℕ, 0 < j → b (j+1) + (if M ∣ j then 1 else 0) =
        b j + (if M ∣ j + D then 1 else 0) := by
  let b := fun j : ℕ => if (j-1+D)%M < D%M then 1 else 0
  have core (i : ℕ) :
      (M ∣ i+1 → b (i+1) = 1) ∧ (M ∣ i+1+D → b (i+1) = 0) ∧
      b (i+1+1) + (if M ∣ i+1 then 1 else 0) =
        b (i+1) + (if M ∣ i+1+D then 1 else 0) := by
    simp only [b, Nat.add_sub_cancel, show i+1+D = i+D+1 by omega]
    have h := Nat.mod_lt (i+D) hM
    have k := Nat.mod_lt D hM
    have u : (i+D+1)%M = D%M ↔ M ∣ i+1 := by
      rw [show i+D+1=i+1+D by omega]
      constructor
      · intro e
        have eq : i+1+D ≡ 0+D [MOD M] := by simpa [Nat.ModEq] using e
        exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' D eq)
      · intro e
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd e]
        simp
    have step := shift_mod M (i+D) hM
    by_cases e : M ∣ i+D+1
    · rw [if_pos e] at step
      have ne : ¬ M ∣ i+1 := fun h => (by have := u.mpr h; omega)
      have near : M ≤ (i+D)%M+1 := by
        by_contra! lt
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt lt] at step
        omega
      simp only [if_pos e, if_neg ne, step]
      split_ifs <;> omega
    · rw [if_neg e] at step
      by_cases e' : M ∣ i+1
      · have vv := u.mpr e'
        simp only [if_neg e, if_pos e']
        split_ifs <;> omega
      · have vv := mt u.mp e'
        simp only [if_neg e, if_neg e']
        split_ifs <;> omega
  refine ⟨b, by simp [b], ?_, ?_, ?_⟩
  · rintro (_|i) hi
    · omega
    exact (core i).1
  · rintro (_|i) hi
    · omega
    exact (core i).2.1
  · rintro (_|i) hi
    · omega
    exact (core i).2.2

lemma truncation (k a : ℕ) (ha : 0 < a) :
    min (k+1) (a.factorization 2) =
      min k (a.factorization 2) + (if 2^(k+1) ∣ a then 1 else 0) := by
  simp only [order_iff ha]
  split <;> omega

/-- Count the binary carries in the lowest k positions of (j-1)+D. -/
lemma carries (k D : ℕ) (hd : D%2 = 1) :
    ∃ C : ℕ → ℕ, C 1 = 0 ∧
      (∀ j : ℕ, 0 < j → 2^k ∣ j → C j = k) ∧
      (∀ j : ℕ, 0 < j → 2^k ∣ j+D → C j = 0) ∧
      ∀ j : ℕ, 0 < j → C (j+1) + min k (j.factorization 2) =
        C j + min k ((j+D).factorization 2) := by
  induction k with
  | zero => exact ⟨fun _ => 0, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, by simp⟩
  | succ k ih =>
    have hn : 0 < D % 2^(k+1) := by
      by_contra! e
      have h' : 2^(k+1) ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
      have h'' := (dvd_pow_self (2 : ℕ) (Nat.succ_ne_zero k)).trans h'
      have := Nat.mod_eq_zero_of_dvd h''
      omega
    obtain ⟨C,c0,c1,c2,cs⟩ := ih
    obtain ⟨b,b0,b1,b2,bs⟩ := carry_bit _ _ (by positivity) hn
    have sub : 2^k ∣ 2^(k+1) := pow_dvd_pow _ (by omega)
    refine ⟨fun j => C j + b j, by simp [c0,b0], ?_, ?_, ?_⟩
    · intro j hj he
      dsimp only
      rw [c1 _ hj (sub.trans he), b1 _ hj he]
    · intro j hj he
      dsimp only
      rw [c2 _ hj (sub.trans he), b2 _ hj he, Nat.add_zero]
    · intro j hj
      dsimp only
      rw [truncation k j hj, truncation k (j+D) (by omega)]
      have hcs := cs j hj
      have := bs j hj
      omega

lemma same_divisors (x y k : ℕ) (he : x ≡ y [MOD 2^k]) (r : ℕ) (hr : r ≤ k) :
    2^r ∣ x ↔ 2^r ∣ y := by
  have h' : x ≡ y [MOD 2^r] := he.of_dvd (pow_dvd_pow 2 hr)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  exact iff_of_eq (congrArg (· = 0) (show x % 2^r = y % 2^r from h'))

lemma mod_order (x y k : ℕ) (hx : 0 < x) (hy : 0 < y) (he : x ≡ y [MOD 2^k]) :
    min k (x.factorization 2) = min k (y.factorization 2) := by
  apply le_antisymm_iff.mpr
  have same : ∀ i, i ≤ min k (x.factorization 2) ↔ i ≤ min k (y.factorization 2) := by
    intro i
    rw [le_min_iff, le_min_iff, ← order_iff hx, ← order_iff hy]
    exact ⟨fun h => ⟨h.1,(same_divisors _ _ _ he i h.1).mp h.2⟩,
           fun h => ⟨h.1,(same_divisors _ _ _ he i h.1).mpr h.2⟩⟩
  exact ⟨(same _).mp le_rfl, (same _).mpr le_rfl⟩

lemma index_order (k s j : ℕ) (hs : 2^(k+1) ∣ s) (hj : 0 < j) (hb : j < 2^(k+1)) :
    (s+j).factorization 2 = min k (j.factorization 2) := by
  have he : s+j ≡ j [MOD 2^(k+1)] := by
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hs]
    simp
  have v : j.factorization 2 < k+1 := by
    by_contra! h
    exact (Nat.not_le.mpr hb) (Nat.le_of_dvd hj ((order_iff hj).mpr h))
  have h := mod_order _ _ _ (by omega) hj he
  omega

lemma mod_at_order (x k : ℕ) (hx : 0 < x) (h : x.factorization 2 = k) :
    x % 2^(k+1) = 2^k := by
  have ha := (order_iff hx (a := k)).mpr h.ge
  have hn : ¬ 2^(k+1) ∣ x := by rw [order_iff hx, h]; omega
  have hm : 2^k ∣ x % 2^(k+1) := (Nat.dvd_mod_iff (pow_dvd_pow 2 (by omega : k ≤ k+1))).mpr ha
  have hh := Nat.mod_lt x (by positivity : 0 < 2^(k+1))
  have hp : 0 < x % 2^(k+1) := by
    have h' := mt Nat.dvd_of_mod_eq_zero hn
    omega
  have hq := Nat.le_of_dvd hp hm
  rw [pow_succ] at hh
  by_contra! hne
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne hq (Ne.symm hne)))
    (Nat.dvd_sub hm (dvd_refl _))
  omega

lemma law_order {j w w' y : ℕ} (hj : 0 < j) (hw : 0 < w)
    (h : j*w' = w*(j+y)) :
    0 < w' ∧ w'.factorization 2 + j.factorization 2 =
      w.factorization 2 + (j+y).factorization 2 := by
  have hu : 0 < w' := by
    by_contra! h'
    rw [show w' = 0 by omega, Nat.mul_zero] at h
    exact (show 0 < w*(j+y) by positivity).ne h
  have eq := congrArg (fun x : ℕ => x.factorization 2) h
  simp only [Nat.factorization_mul hj.ne' hu.ne', Nat.factorization_mul hw.ne'
    (by omega : j+y ≠ 0), Finsupp.add_apply] at eq
  exact ⟨hu,by omega⟩

lemma carry_bound {k D h : ℕ} (hk : 0 < k) (hd : D%2 = 1) (hh : k ≤ h)
    (X V : ℕ → ℕ) (xp : ∀ j : ℕ, 0 < j → j ≤ 2^(k+1) → 0 < X j)
    (vp : ∀ j : ℕ, 0 < j → j < 2^(k+1) → 0 < V j)
    (start : h ≤ (X 1).factorization 2)
    (cong : ∀ j : ℕ, 0 < j → j < 2^(k+1) → V j ≡ j+D+X j [MOD 2^(k+1)])
    (step : ∀ j : ℕ, 0 < j → j < 2^(k+1) →
      (X (j+1)).factorization 2 + min k (j.factorization 2) =
      (X j).factorization 2 + (V j).factorization 2) :
    h+(k+1) ≤ (X (2^(k+1))).factorization 2 := by
  obtain ⟨C,c0,c1,c2,cs⟩ := carries k D hd
  have M : 0 < 2^k := by positivity
  have N : 0 < 2^(k+1) := by positivity
  have reg : C (2^(k+1)) = k := c1 _ N (pow_dvd_pow _ (by omega))
  have grow (j r : ℕ) (hj : 0 < j) (hr : k ≤ r) (he : r + C j ≤ (X j).factorization 2)
      (i : ℕ) (hji : j ≤ i) (hi : i ≤ 2^(k+1)) : r + C i ≤ (X i).factorization 2 := by
    induction i, hji using Nat.le_induction with
    | base => exact he
    | succ i hji ih =>
      have hi' : i < 2^(k+1) := hi
      have pi : 0 < i := by omega
      have last := ih hi'.le
      have hx : 2^k ∣ X i := (order_iff (xp i pi hi'.le)).mpr (by omega)
      have hc : V i ≡ i+D [MOD 2^k] := by
        apply Nat.ModEq.trans ((cong i pi hi').of_dvd (pow_dvd_pow 2 (by omega)))
        rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hx]
        simp
      have eq := mod_order _ _ _ (vp i pi hi') (by omega) hc
      have diff := cs i pi
      have law := step i pi hi'
      omega
  by_contra! bad
  have tight (i : ℕ) (pi : 0 < i) (hi : i ≤ 2^(k+1)) :
      (X i).factorization 2 = h + C i := by
    have ge := grow 1 h (by decide) hh (by simpa [c0]) i pi hi
    by_contra! hn
    have lt := grow i (h+1) pi (by omega) (by omega) _ hi le_rfl
    omega
  have key (i : ℕ) (pi : 0 < i) (hi : i < 2^(k+1)) (top : 2^k ∣ i+D) :
      (V i).factorization 2 = k ∧ (X i).factorization 2 = h := by
    have ti := tight i pi hi.le
    have tn := tight (i+1) (by omega) hi
    have bot := c2 _ pi top
    have v := (order_iff (by omega : 0 < i+D)).mp top
    have diff := cs i pi
    have law := step i pi hi
    constructor <;> omega
  have two : 2 ∣ (2:ℕ)^k := dvd_pow_self _ (by omega)
  have dr : 0 < D%2^k := by
    by_contra! he
    have hd' : 2^k ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (two.trans hd')
    omega
  let i := 2^k - D%2^k
  have small := Nat.mod_lt D M
  have pi : 0 < i := by dsimp [i]; omega
  have hi : i < 2^k := by dsimp [i]; omega
  have hi' : i+2^k < 2^(k+1) := by rw [pow_succ]; omega
  have top : 2^k ∣ i+D := by
    refine ⟨1+D/2^k, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div D (2^k)
    dsimp [i]
    omega
  have top' : 2^k ∣ i+2^k+D := by
    rw [show i+2^k+D=i+D+2^k by omega]
    exact dvd_add top (dvd_refl _)
  obtain ⟨v₁,x₁⟩ := key i pi (by omega) top
  obtain ⟨v₂,x₂⟩ := key (i+2^k) (by omega) hi' top'
  have xv : X i ≡ X (i+2^k) [MOD 2^(k+1)] := by
    have e : X i ≡ X (i+2^k) [MOD 2^(h+1)] :=
      (mod_at_order _ _ (xp i pi (by omega)) x₁).trans
        (mod_at_order _ _ (xp _ (by omega) hi'.le) x₂).symm
    exact e.of_dvd (pow_dvd_pow _ (by omega))
  have vv : V i ≡ V (i+2^k) [MOD 2^(k+1)] :=
    (mod_at_order _ _ (vp i pi (by omega)) v₁).trans
      (mod_at_order _ _ (vp _ (by omega) hi') v₂).symm
  have both := (cong i pi (by omega)).symm.trans
    (vv.trans (cong (i+2^k) (by omega) hi'))
  have hz := Nat.ModEq.add_right_cancel' D (Nat.ModEq.add_right_cancel xv both)
  change i % 2^(k+1) = (i+2^k) % 2^(k+1) at hz
  rw [Nat.mod_eq_of_lt (show i < 2^(k+1) by omega), Nat.mod_eq_of_lt hi'] at hz
  omega

/-- For an aligned block of length 2^(k+1), a starting order h at least k
forces a gain of k+1, without any hypothesis on the size of the odd offset. -/
theorem high_block (x y : ℕ → ℕ) (s k h : ℕ)
    (hk : 0 < k) (hh : k ≤ h) (hs : 2^(k+1) ∣ s)
    (par : (x 0+y 0)%2 = 1) (fixed : ∀ i : ℕ, x i+y 0 = y i+x 0)
    (pos : ∀ i : ℕ, s < i → i ≤ s+2^(k+1) → 0 < x i)
    (law : ∀ i : ℕ, s < i → i < s+2^(k+1) → i*x (i+1) = x i*(i+y i))
    (start : h ≤ (x (s+1)).factorization 2) :
    h+(k+1) ≤ (x (s+2^(k+1))).factorization 2 := by
  let M := 2^(k+1)
  let D := y 0 + (M - x 0%M)
  have mp : 0 < M := by dsimp [M]; positivity
  have mc : x 0 + D ≡ y 0 [MOD M] := by
    have small := Nat.mod_lt (x 0) mp
    dsimp [D]
    rw [show x 0 + (y 0 + (M - x 0%M)) = (x 0 + (M - x 0%M)) + y 0 by omega]
    rw [Nat.ModEq,Nat.add_mod (x 0 + _), Nat.add_mod (x 0),
      Nat.add_mod_mod _ (M - x 0%M) M, Nat.add_sub_of_le small.le,Nat.mod_self,zero_add,Nat.mod_mod]
  have low : x 0+D ≡ y 0 [MOD 2] := mc.of_dvd (dvd_pow_self _ (by omega : k+1 ≠ 0))
  have odd : D%2 = 1 := by
    change (x 0+D)%2 = y 0%2 at low
    omega
  refine carry_bound hk odd hh (fun j => x (s+j)) (fun j => s+j+y (s+j))
    (fun j hj e => pos _ (by omega) (by omega)) (fun j hj e => by omega) start ?_ ?_
  · intro j hj e
    have eq : x (s+j)+D ≡ y (s+j) [MOD M] := by
      apply Nat.ModEq.add_right_cancel' (x 0)
      rw [fixed (s+j) |>.symm, show x (s+j)+D+x 0=x (s+j)+(x 0+D) by omega]
      exact mc.add_left _
    have es : s ≡ 0 [MOD M] := by exact Nat.mod_eq_zero_of_dvd hs
    have comb := (es.add_right j).add eq.symm
    rw [zero_add, show j + (x (s+j)+D) = j+D+x (s+j) by omega] at comb
    exact comb
  · intro j hj e
    have he := (law_order (by omega : 0 < s+j) (pos (s+j) (by omega) (by omega))
      (law _ (by omega) (by omega))).2
    rw [index_order k s j hs hj e, Nat.add_assoc s j 1] at he
    exact he

set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 2000000 in
lemma residue16 : ∀ i : ℕ, i < 16 → i%8 = 5 →
    ∀ a : ℕ, a < 16 → a%2 = 0 → ∀ D : ℕ, D < 16 → D%2 = 1 →
    ∀ c : ℕ, c < 16 →
    i*(i+1)*c % 16 = a*(i+a+D)*(i+1+D) % 16 →
    c*(i+2+c+D) % 16 = 0 := by
  decide

lemma reduce16 (i a D c : ℕ) (hi : i%8 = 5) (ha : a%2 = 0) (hd : D%2 = 1)
    (e : i*(i+1)*c ≡ a*(i+a+D)*(i+1+D) [MOD 16]) :
    c*(i+2+c+D) ≡ 0 [MOD 16] := by
  have ri : i ≡ i%16 [MOD 16] := by simp [Nat.ModEq]
  have ra : a ≡ a%16 [MOD 16] := by simp [Nat.ModEq]
  have rd : D ≡ D%16 [MOD 16] := by simp [Nat.ModEq]
  have rc : c ≡ c%16 [MOD 16] := by simp [Nat.ModEq]
  have left := (ri.mul (ri.add_right 1)).mul rc
  have right := (ra.mul ((ri.add ra).add rd)).mul ((ri.add_right 1).add rd)
  have core := left.symm.trans (e.trans right)
  have endp := rc.mul (((ri.add_right 2).add rc).add rd)
  exact endp.trans (residue16 _ (Nat.mod_lt i (by decide)) (by omega) _
    (Nat.mod_lt a (by decide)) (by omega) _ (Nat.mod_lt D (by decide)) (by omega)
    _ (Nat.mod_lt c (by decide)) core)

lemma last_three (i a b c e D u v z : ℕ) (hi : i%8 = 5)
    (ha : a%2 = 0) (hd : D%2 = 1)
    (au : u ≡ a+D [MOD 16]) (bv : v ≡ b+D [MOD 16]) (cz : z ≡ c+D [MOD 16])
    (ab : i*b = a*(i+u)) (bc : (i+1)*c = b*(i+1+v)) (ce : (i+2)*e = c*(i+2+z)) :
    16 ∣ e := by
  have ub : u%2 = 1 := by
    have t := au.of_dvd (by decide : 2 ∣ 16)
    rw [Nat.ModEq] at t
    omega
  have bb : 4 ∣ b := by
    have rel : 2*2 ∣ i*b := by
      rw [ab]
      exact Nat.mul_dvd_mul (by omega) (by omega)
    have c2 : Nat.Coprime 2 i := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact (c2.pow_left 2).dvd_of_dvd_mul_left rel
  have bz : i*(b*b) ≡ 0 [MOD 16] := by
    have dvd : 16 ∣ i*(b*b) := dvd_mul_of_dvd_right (Nat.mul_dvd_mul bb bb) _
    exact Nat.mod_eq_zero_of_dvd dvd
  have eq : i*(i+1)*c ≡ a*(i+a+D)*(i+1+D) [MOD 16] := by
    calc
      i*(i+1)*c = i*b*(i+1+v) := by rw [Nat.mul_assoc,bc,Nat.mul_assoc]
      _ ≡ i*b*(i+1+(b+D)) [MOD 16] := (bv.add_left _).mul_left _
      _ = i*b*(i+1+D) + i*(b*b) := by ring
      _ ≡ i*b*(i+1+D) + 0 [MOD 16] := bz.add_left _
      _ = a*(i+u)*(i+1+D) := by rw [Nat.add_zero, ab]
      _ ≡ a*(i+a+D)*(i+1+D) [MOD 16] := by
        rw [Nat.add_assoc i a D]
        exact ((au.add_left i).mul_left a).mul_right _
  have eq' : (i+2)*e ≡ 0 [MOD 16] := by
    rw [ce]
    apply Nat.ModEq.trans ((cz.add_left (i+2)).mul_left c)
    rw [← Nat.add_assoc (i+2) c D]
    exact reduce16 _ _ _ _ hi ha hd eq
  have cop : Nat.Coprime 16 (i+2) := by
    have c2 : Nat.Coprime 2 (i+2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact c2.pow_left 4
  exact cop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero eq')

theorem four_end (x y : ℕ → ℕ) (s : ℕ)
    (hs : 8 ∣ s+4)
    (par : (x 0+y 0)%2 = 1) (fixed : ∀ i : ℕ, x i+y 0 = y i+x 0)
    (law : ∀ i : ℕ, s < i → i < s+4 → i*x (i+1) = x i*(i+y i))
    (ev : 2 ∣ x (s+1)) :
    16 ∣ x (s+4) := by
  let D := y 0 + (16-x 0%16)
  have con (i : ℕ) : y i ≡ x i+D [MOD 16] := by
    apply Nat.ModEq.add_right_cancel' (x 0)
    rw [← fixed i, show x i+D+x 0=x i+y 0+(16-x 0%16+x 0) by dsimp [D];omega]
    have u : 16-x 0%16+x 0 ≡ 0 [MOD 16] := by
      change (16-x 0%16+x 0)%16 = 0
      omega
    exact (u.add_left _).symm
  have odd : D%2=1 := by dsimp [D]; omega
  exact last_three (s+1) (x (s+1)) (x (s+2)) (x (s+3)) (x (s+4)) D
    (y (s+1)) (y (s+2)) (y (s+3)) (by omega) (by omega) odd
    (con _) (con _) (con _) (law (s+1) (by omega) (by omega))
    (law (s+2) (by omega) (by omega)) (law (s+3) (by omega) (by omega))

/-- An even multiple endpoint can be tight only at distance three from the
input order, with three specified low bits in the offset. -/
def H1 : Prop :=
  ∀ (x y : ℕ → ℕ) (s k h : ℕ), 0 < h → h < k → 3 ≤ k →
    2^(k+1) ∣ s+2^k →
    (x 0+y 0)%2 = 1 → (∀ i : ℕ, x i+y 0 = y i+x 0) →
    (∀ i : ℕ, s < i → i ≤ s+2^k → 0 < x i) →
    (∀ i : ℕ, s < i → i < s+2^k → i*x (i+1) = x i*(i+y i)) →
    (x (s+1)).factorization 2 = h →
    (x (s+2^k)).factorization 2 = h+k →
    k = h+3 ∧ (y 0 + (2^(h+2) - x 0%2^(h+2)))/2^(h-1)%8 = 7

/-- The exceptional alignment rules out a tight block ending at an odd multiple. -/
def H2 : Prop :=
  ∀ (x y : ℕ → ℕ) (s k h : ℕ), 0 < h → k = h+3 →
    2^(k+1) ∣ s →
    (x 0+y 0)%2 = 1 → (∀ i : ℕ, x i+y 0 = y i+x 0) →
    (∀ i : ℕ, s < i → i ≤ s+2^k → 0 < x i) →
    (∀ i : ℕ, s < i → i < s+2^k → i*x (i+1) = x i*(i+y i)) →
    (x (s+1)).factorization 2 = h →
    (y 0 + (2^(h+2) - x 0%2^(h+2)))/2^(h-1)%8 = 7 →
    (x (s+2^k)).factorization 2 ≠ h+k

lemma one_bit (x y : ℕ → ℕ) (s h : ℕ)
    (hh : 0 < h) (hs : 2 ∣ s)
    (par : (x 0+y 0)%2 = 1) (fixed : ∀ i : ℕ, x i+y 0 = y i+x 0)
    (pos : 0 < x (s+1)) (law : (s+1)*x (s+2) = x (s+1)*(s+1+y (s+1)))
    (start : h ≤ (x (s+1)).factorization 2) :
    h+1 ≤ (x (s+2)).factorization 2 := by
  have even : 2 ∣ x (s+1) := (order_iff pos (a := 1)).mpr (by omega)
  have lin := fixed (s+1)
  have other : 2^1 ∣ s+1+y (s+1) := by norm_num; omega
  have above := (order_iff (by omega : 0 < s+1+y (s+1))).mp other
  have low : (s+1).factorization 2 < 1 := by
    by_contra! e
    have hc : 2 ∣ s+1 := (order_iff (by omega : 0 < s+1) (a := 1)).mpr e
    omega
  have := (law_order (by omega : 0 < s+1) pos law).2
  omega

theorem block_gain (A : H1) (B : H2) (x y : ℕ → ℕ)
    (par : (x 0+y 0)%2 = 1) (fixed : ∀ i : ℕ, x i+y 0 = y i+x 0)
    (q s h : ℕ) (hh : 0 < h) (hs : 2^q ∣ s)
    (pos : ∀ i : ℕ, s < i → i ≤ s+2^q → 0 < x i)
    (law : ∀ i : ℕ, s < i → i < s+2^q → i*x (i+1) = x i*(i+y i))
    (start : h ≤ (x (s+1)).factorization 2) :
    h+q ≤ (x (s+2^q)).factorization 2 := by
  induction q generalizing s h with
  | zero => simpa using start
  | succ k ih =>
    by_cases kz : k = 0
    · subst k
      exact one_bit x y s h hh hs par fixed (pos _ (by omega) (by omega))
        (law _ (by omega) (by omega)) start
    by_cases hk : k ≤ h
    · exact high_block x y s k h (by omega) hk hs par fixed pos law start
    let m := s+2^k
    have pow : 0 < (2:ℕ)^k := by positivity
    have left : s < m := by dsimp [m]; omega
    have right : m+2^k = s+2^(k+1) := by dsimp [m]; rw [pow_succ]; omega
    have se := (pow_dvd_pow 2 (by omega : k ≤ k+1)).trans hs
    have me : 2^k ∣ m := dvd_add se (dvd_refl _)
    have mp : 0 < m := by omega
    have mid : m.factorization 2 = k := by
      have ge := (order_iff mp).mp me
      by_contra! e
      have hn := (order_iff mp (a := k+1)).mpr (by omega)
      have lt := Nat.le_of_dvd pow ((Nat.dvd_add_iff_right hs (n := 2^k)).mpr hn)
      rw [pow_succ] at lt
      omega
    have f := (law_order mp (pos _ left (by omega)) (law _ left (by omega))).2
    rw [mid] at f
    have lpos : ∀ i, s < i → i ≤ s+2^k → 0 < x i := fun i a b => pos i a (by omega)
    have llaw : ∀ i, s < i → i < s+2^k → i*x (i+1) = x i*(i+y i) :=
      fun i a b => law i a (by omega)
    have rpos : ∀ i, m < i → i ≤ m+2^k → 0 < x i :=
      fun i a b => pos i (by omega) (by omega)
    have rlaw : ∀ i, m < i → i < m+2^k → i*x (i+1) = x i*(i+y i) :=
      fun i a b => law i (by omega) (by omega)
    have l := ih s h hh se lpos llaw start
    change h+k ≤ (x m).factorization 2 at l
    have r := ih m h hh me rpos rlaw (by omega)
    rw [← right]
    by_contra! bad
    have s0 : (x (s+1)).factorization 2 = h := by
      by_contra! e
      have l' := ih s (h+1) (by omega) se lpos llaw (by omega)
      change h+1+k ≤ (x m).factorization 2 at l'
      have r' := ih m (h+1) (by omega) me rpos rlaw (by omega)
      omega
    have m0 : (x (m+1)).factorization 2 = h := by
      by_contra! e
      have r' := ih m (h+1) (by omega) me rpos rlaw (by omega)
      omega
    have k3 : 3 ≤ k := by
      by_contra! e
      have k2 : k = 2 := by omega
      have kt : (2:ℕ)^k = 4 := by rw [k2]; norm_num
      have ed : 8 ∣ m+4 := by
        rw [← kt, right]
        have hh8 : 2^(k+1) ∣ s+2^(k+1) := dvd_add hs (dvd_refl _)
        rw [k2] at hh8 ⊢
        exact hh8
      rw [kt] at rpos rlaw bad
      have even : 2 ∣ x (m+1) :=
        (order_iff (rpos (m+1) (by omega) (by omega)) (a:=1)).mpr (by omega)
      have last := four_end x y m ed par fixed rlaw even
      have lower := (order_iff (rpos (m+4) (by omega) le_rfl) (a:=4)).mp last
      omega
    obtain ⟨ke, bits⟩ := A x y m k h hh (by omega) k3 (by rw [right]; exact dvd_add hs (dvd_refl _))
      par fixed rpos rlaw m0 (by omega)
    exact B x y s k h hh ke hs par fixed lpos llaw s0 bits (by change (x m).factorization 2 = _; omega)

/-- Cover the final block using whichever of the two factors starts even. -/
theorem gain_to_product (q r d n : ℕ) (hd : d%2 = 1) (hn : 0 < n) (div : 2^q ∣ n)
    (w : ℕ → ℕ) (ini : 0 < w 1)
    (law : ∀ i, 0 < i → i < n → i*w (i+1) = w i*(w i+i+d))
    (gain : ∀ (x y : ℕ → ℕ) (s : ℕ), (x 0+y 0)%2 = 1 →
      (∀ i : ℕ, x i+y 0 = y i+x 0) → 2^q ∣ s →
      (∀ i : ℕ, s < i → i ≤ s+2^q → 0 < x i) →
      (∀ i : ℕ, s < i → i < s+2^q → i*x (i+1) = x i*(i+y i)) →
      1 ≤ (x (s+1)).factorization 2 → r ≤ (x (s+2^q)).factorization 2) :
    2^r ∣ w n*(w n+d) := by
  have pos (i : ℕ) (pi : 0 < i) (hi : i ≤ n) : 0 < w i := by
    induction i, pi using Nat.le_induction with
    | base => exact ini
    | succ i pi ih =>
      have last := ih (by omega)
      have rel := law i pi hi
      by_contra! e
      rw [show w (i+1)=0 by omega, Nat.mul_zero] at rel
      exact (show 0 < w i*(w i+i+d) by positivity).ne rel
  let s := n-2^q
  have eq : s+2^q = n := Nat.sub_add_cancel (Nat.le_of_dvd hn div)
  have ds : 2^q ∣ s := Nat.dvd_sub div (dvd_refl _)
  have hq : 0 < (2:ℕ)^q := by positivity
  by_cases ev : 2 ∣ w (s+1)
  · have vg := gain w (fun i => w i+d) s (by omega) (by intro i;omega) ds
      (fun i hi h => pos i (by omega) (by omega))
      (fun i hi h => by rw [law i (by omega) (by omega)]; congr 1; omega)
      ((order_iff (pos (s+1) (by omega) (by omega)) (a:=1)).mp ev)
    rw [eq] at vg
    exact dvd_mul_of_dvd_left ((order_iff (pos n hn le_rfl)).mpr (by omega)) _
  · have eve : 2^1 ∣ w (s+1)+d := by norm_num; omega
    have vg := gain (fun i => w i+d) w s (by omega) (by intro i; omega) ds
      (fun i hi h => Nat.add_pos_left (pos i (by omega) (by omega)) _)
      (fun i hi h => by
        have he := law i (by omega) (by omega)
        rw [Nat.mul_add i, he]
        ring)
      ((order_iff (show 0 < w (s+1)+d from
        Nat.add_pos_left (pos (s+1) (by omega) (by omega)) _) (a:=1)).mp eve)
    rw [eq] at vg
    exact dvd_mul_of_dvd_right ((order_iff (Nat.add_pos_left (pos n hn le_rfl) d)).mpr
      (by omega)) _

/-- No hypothesis on the offset beyond oddness is needed at any multiple of eight. -/
theorem sixteen (d n : ℕ) (hd : d%2 = 1) (hn : 0 < n) (div : 8 ∣ n)
    (w : ℕ → ℕ)
    (law : ∀ i, 0 < i → i < n → i*w (i+1) = w i*(w i+i+d)) :
    16 ∣ w n*(w n+d) := by
  let s := n-4
  have eq : s+4=n := by dsimp [s]; omega
  by_cases h : 2 ∣ w (s+1)
  · rw [← eq]
    exact dvd_mul_of_dvd_left (four_end w (fun i => w i+d) s (by omega)
      (by omega) (by intro i;omega)
      (fun i hi hu => by rw [law i (by omega) (by omega)]; congr 1;omega) h) _
  · have e := four_end (fun i => w i+d) w s (by omega) (by omega)
      (by intro i; omega)
      (fun i hi hu => by
        rw [Nat.mul_add i, law i (by omega) (by omega)]
        ring) (by omega)
    rw [eq] at e
    exact dvd_mul_of_dvd_right e _

theorem main : H1 → H2 → OMA.R_mo_282159_R1_H2_R1.H2 := by
  intro A B d w n e hd _ ini hn law _ _ div
  cases e with
  | zero => simp
  | succ q =>
    rw [show q+1 = 1+q by omega]
    apply gain_to_product q (1+q) d n hd hn ((pow_dvd_pow 2 (by omega : q ≤ q+1)).trans div)
      w ini law
    intro x y s par fixed ds pos rel start
    exact block_gain A B x y par fixed q s 1 (by decide) ds pos rel start

end OMA.R_mo_282159_R1_H2_R1_H2_R1
