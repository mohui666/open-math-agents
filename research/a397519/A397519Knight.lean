import OMAReductions.R_oeis_a397519_R1

/-!
# A397519 via isolated gaps in the displayed zero set

A knight attacking column j from column j+d can also attack j+2d.
Thus either displayed zero in that pair forbids the attacker. At the
left edge an attacker may have only one available target, accounting
for the three exceptional columns 1, 2 and 3.

H1 asks for one row per scale. It allows a one at every third column
starting with column 6 and also at column 0, for example. Positions
beyond the last bit are not treated as displayed zeros. H2 is a
finite incidence statement independent of the greedy construction.
We prove H2 below, giving an equivalence between H1 and the registered step.
The last section proves an unconditional bound for the first occurrence of
each number 2^L - 2.

Source: https://oeis.org/A397519
Formalization: https://lefttosolve.com/p/oeis-a397519.R1.H1
-/

open OMA.S_oeis_a397519

namespace OMA.R_oeis_a397519_R1_H1_R2

/-- No requirement on how late the row occurs, or on the lower bits
being a single block of zeros. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (∀ n : ℕ, IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ K : ℕ, ∃ n : ℕ,
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ZeroBit (a n) j) ∧
      (∀ j < K, ZeroBit (a n) j ∨ ZeroBit (a n) (j + 2)) ∧
      (∀ j < K, ZeroBit (a n) j ∨ ZeroBit (a n) (j + 4))

/-- Exactly when every possible attacker of a column below K has a
target in Z, on the half-line of nonnegative columns. -/
def H2 : Prop :=
  ∀ (Z : ℕ → Prop) (K d : ℕ), 0 < d →
    ((∀ j < K, ∀ i : ℕ, Nat.dist i j = d → ∃ u, Z u ∧ Nat.dist i u = d) ↔
     ((∀ j < K, d ≤ j → j < 2 * d → Z j) ∧
      (∀ j < K, Z j ∨ Z (j + 2 * d))))

/-- The old target also implies the new arithmetic condition. Indeed,
every sufficiently high power of two supplies a witness. -/
lemma necessary (parent : OMA.R_oeis_a397519_R1.H1) : H1 := by
  intro a h K
  let v := 2 ^ (K + 4)
  have inj : Function.Injective a := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with hi | hi
    · exact (h j).1.1 i hi eq
    · exact (h i).1.1 j hi eq.symm
  obtain ⟨N, bound⟩ := Filter.tendsto_atTop_atTop.mp inj.nat_tendsto_atTop (v + 1)
  obtain ⟨t, ht, free⟩ := parent a h (K + 4) N
  have occurs : ∃ n < t, a n = v := by
    by_contra! unused
    have le : a t ≤ v := (h t).2 ⟨unused, free⟩
    exact (Nat.not_succ_le_self v) ((bound t ht).trans le)
  obtain ⟨n, _, en⟩ := occurs
  have zeros (j : ℕ) (hj : j < K + 4) : ZeroBit (a n) j := by
    rw [en]
    unfold v ZeroBit
    rw [Nat.log2_two_pow, Nat.testBit_two_pow]
    simp [Ne.symm hj.ne, hj.le]
  exact ⟨n, fun j _ _ => zeros j (by omega), fun j hj => Or.inl (zeros j (by omega)),
    fun j hj => Or.inl (zeros j (by omega))⟩

/-- A single row with these separated gaps rules out every attack on
the entire prefix, including attacks on bits not zero in the row. -/
lemma shield (geometry : H2) {a : ℕ → ℕ}
    (h : ∀ n : ℕ, IsLeast {v : ℕ | Eligible a n v} (a n))
    {n K : ℕ} (edge : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ZeroBit (a n) j)
    (near : ∀ j < K, ZeroBit (a n) j ∨ ZeroBit (a n) (j + 2))
    (far : ∀ j < K, ZeroBit (a n) j ∨ ZeroBit (a n) (j + 4)) :
    ∀ r < n, ∀ i j : ℕ, ZeroBit (a r) i → j < K →
      ¬ ((n = r + 1 ∧ Nat.dist i j = 2) ∨ (n = r + 2 ∧ Nat.dist i j = 1)) := by
  intro r hr i j hi hj attack
  rcases attack with ⟨eq, hd⟩ | ⟨eq, hd⟩
  · have cover := (geometry (ZeroBit (a n)) K 2 (by decide)).mpr
      ⟨fun u _ _ _ => edge u (by omega) (by omega), far⟩
    obtain ⟨u, hu, e⟩ := cover j hj i hd
    exact (h n).1.2 r hr i u hi hu (Or.inl ⟨eq, e⟩)
  · have cover := (geometry (ZeroBit (a n)) K 1 (by decide)).mpr
      ⟨fun u _ _ _ => edge u (by omega) (by omega), near⟩
    obtain ⟨u, hu, e⟩ := cover j hj i hd
    exact (h n).1.2 r hr i u hi hu (Or.inr ⟨eq, e⟩)

theorem main : H1 → H2 → OMA.R_oeis_a397519_R1.H1 := by
  intro rows geometry a h k N
  let L := (Finset.range N).sup (fun r => (a r).log2)
  let K := max k L + 2
  obtain ⟨n, edge, near, far⟩ := rows a h K
  have late : N ≤ n := by
    by_contra! early
    have le : (a n).log2 ≤ L :=
      Finset.le_sup (f := fun r => (a r).log2) (Finset.mem_range.mpr early)
    have lt : L + 1 < K := by unfold K; omega
    rcases near (L + 1) lt with e | e <;> have := e.1 <;> omega
  refine ⟨n, late, ?_⟩
  intro r hr i j hi hj
  have le := hj.1
  rw [Nat.log2_two_pow] at le
  exact shield geometry h edge near far r hr i j hi (by unfold K; omega)

/-- Determine all potential attackers of a finite prefix. -/
theorem geometry : H2 := by
  intro Z K d hd
  constructor
  · intro cover
    constructor
    · intro j hj lo hi
      have dist : Nat.dist (j - d) j = d := by unfold Nat.dist; omega
      obtain ⟨u, hu, e⟩ := cover j hj (j - d) dist
      have eq : u = j := by unfold Nat.dist at e; omega
      exact eq ▸ hu
    · intro j hj
      have dist : Nat.dist (j + d) j = d := by unfold Nat.dist; omega
      obtain ⟨u, hu, e⟩ := cover j hj (j + d) dist
      have eq : u = j ∨ u = j + 2 * d := by unfold Nat.dist at e; omega
      rcases eq with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr hu
  · rintro ⟨edge, pairs⟩ j hj i eq
    unfold Nat.dist at eq
    by_cases hit : Z j
    · exact ⟨j, hit, eq⟩
    by_cases right : i = j + d
    · exact ⟨j + 2 * d, (pairs j hj).resolve_left hit, by unfold Nat.dist; omega⟩
    have step : i + d = j := by omega
    have left : 2 * d ≤ j := by
      by_contra! short
      exact hit (edge j hj (by omega) short)
    have missed : ¬ Z (j - 2 * d + 2 * d) := by rwa [Nat.sub_add_cancel left]
    exact ⟨j - 2 * d, (pairs _ (by omega)).resolve_right missed, by unfold Nat.dist; omega⟩

/-- The digit criterion is equivalent to the target. -/
theorem criterion : H1 ↔ OMA.R_oeis_a397519_R1.H1 := ⟨fun a => main a geometry, necessary⟩

end OMA.R_oeis_a397519_R1_H1_R2

/-! ## Unconditional hits and an explicit index bound -/

open OMA.R_oeis_a397519_R1

namespace KnightTail

variable {a : ℕ → ℕ}
    (h : ∀ n : ℕ, IsLeast {v : ℕ | Eligible a n v} (a n))

include h

lemma injective : Function.Injective a := by
  intro i j eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with hi | hi
  · exact (h j).1.1 i hi eq
  · exact (h i).1.1 j hi eq.symm

lemma earlier {n v : ℕ} (lt : v < a n)
    (safe : ∀ r < n, ∀ i j : ℕ, ZeroBit (a r) i → ZeroBit v j →
      ¬ ((n = r + 1 ∧ Nat.dist i j = 2) ∨ (n = r + 2 ∧ Nat.dist i j = 1))) :
    ∃ r < n, a r = v := by
  by_contra! unused
  exact lt.not_ge ((h n).2 ⟨unused, safe⟩)

/-- Each smaller subpattern is exhausted before the current row. -/
lemma subpatterns {n v : ℕ} (lt : v < a n)
    (sub : ∀ i, ZeroBit v i → ZeroBit (a n) i) : ∃ r < n, a r = v :=
  earlier h lt fun r hr i j hi hj => (h n).1.2 r hr i j hi (sub j hj)

/-- All-ones rows occur arbitrarily late. -/
lemma exhaust (N : ℕ) : ∃ n, N ≤ n ∧ ∀ i, ¬ ZeroBit (a n) i := by
  let L := (Finset.range N).sup a
  have hL : L < 2 ^ (L + 1) - 1 := by
    have hpow : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨t, ht⟩ := Filter.tendsto_atTop_atTop.mp (injective h).nat_tendsto_atTop (2 ^ (L + 1))
  have lt : 2 ^ (L + 1) - 1 < a t := by specialize ht t le_rfl; omega
  obtain ⟨n, _, hn⟩ := subpatterns h lt (fun i hi => (noZeroBit_ones _ i (by omega) hi).elim)
  refine ⟨n, le_of_not_gt fun small => ?_, ?_⟩
  · have le : a n ≤ L := Finset.le_sup (f := a) (Finset.mem_range.mpr small)
    exact hL.not_ge (hn ▸ le)
  · rw [hn]
    exact fun i => noZeroBit_ones _ i (by omega)

/-- After a zero-free row, one of the next two rows is safe in column zero. -/
lemma next_or_second {t : ℕ} (empty : ∀ i, ¬ ZeroBit (a t) i) :
    ∃ n, (n = t + 1 ∨ n = t + 2) ∧
      ∀ r < n, ∀ i, ZeroBit (a r) i →
        ¬ ((n = r + 1 ∧ Nat.dist i 0 = 2) ∨ (n = r + 2 ∧ Nat.dist i 0 = 1)) := by
  by_cases hr : ∃ r, t = r + 1 ∧ ZeroBit (a r) 1
  · obtain ⟨r, rt, e⟩ := hr
    refine ⟨t + 2, Or.inr rfl, ?_⟩
    intro s hs i hi bad
    rw [Nat.dist_zero_right] at bad
    rcases bad with ⟨h1, rfl⟩ | ⟨h2, _⟩
    · exact (h s).1.2 r (by omega) 1 2 e hi (Or.inr ⟨by omega, rfl⟩)
    · exact empty i (by rwa [show t = s by omega])
  · refine ⟨t + 1, Or.inl rfl, ?_⟩
    intro s hs i hi bad
    rw [Nat.dist_zero_right] at bad
    rcases bad with ⟨h1, _⟩ | ⟨h2, rfl⟩
    · exact empty i (by rwa [show t = s by omega])
    · exact hr ⟨s, by omega, hi⟩

/-- Every value with no displayed zeros outside column zero occurs. -/
lemma single_zero_appears (v : ℕ) (hz : ∀ j, ZeroBit v j → j = 0) :
    ∃ r, a r = v := by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (injective h).nat_tendsto_atTop (v + 1)
  obtain ⟨t, ht, free⟩ := exhaust h N
  obtain ⟨n, hn, safe⟩ := next_or_second h free
  obtain ⟨r, _, hr⟩ := earlier h (show v < a n from hN n (by omega))
    (fun s hs i j hi hj => by rw [hz j hj]; exact safe s hs i hi)
  exact ⟨r, hr⟩

/-- Among N+1 distinct values, at least one is at least N. -/
lemma high (N : ℕ) : ∃ n ≤ N, N ≤ a n := by
  by_contra! small
  let f : Fin (N + 1) → Fin N := fun i => ⟨a i, small i (by omega)⟩
  have hf : Function.Injective f := by
    intro i j eq
    exact Fin.ext (injective h (congrArg Fin.val eq))
  have bad := Fintype.card_le_of_injective f hf
  simp at bad

/-- An explicit upper bound for the first occurrence of every value whose
only possible displayed zero is at the units position. -/
theorem bounded_hit (v : ℕ) (hz : ∀ j, ZeroBit v j → j = 0) :
    ∃ r ≤ 2 ^ (2 * v + 1) + 1, a r = v := by
  let M := 2 * v + 1
  obtain ⟨t, ht, large⟩ := high h (2 ^ M)
  have row (i : Fin M) : ∃ r < t, a r = 2 ^ (i.val + 1) - 1 := by
    have le : 2 ^ (i.val + 1) ≤ (2 : ℕ) ^ M :=
      Nat.pow_le_pow_right (by decide) i.isLt
    have hp : 0 < (2 : ℕ) ^ (i.val + 1) := by positivity
    exact subpatterns h (by omega) (fun j hj => (noZeroBit_ones _ j (by omega) hj).elim)
  choose r rt he using row
  have distinct : Function.Injective r := by
    intro i j eq
    have e := he i
    rw [eq, he j] at e
    have pi : 0 < (2 : ℕ) ^ (i.val + 1) := by positivity
    have pj : 0 < (2 : ℕ) ^ (j.val + 1) := by positivity
    have ij : (2 : ℕ) ^ (j.val + 1) = 2 ^ (i.val + 1) := by omega
    have same := (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective ij
    exact Fin.ext (by omega)
  have step (i : Fin M) := next_or_second h (t := r i)
    (by rw [he i]; exact fun j => noZeroBit_ones _ j (by omega))
  choose s near safe using step
  by_contra! missing
  have small (i : Fin M) : a (s i) < v := by
    have limit : s i ≤ 2 ^ (2 * v + 1) + 1 := by
      have := near i
      have := rt i
      change s i ≤ 2 ^ M + 1
      omega
    have allowed : Eligible a (s i) v := by
      refine ⟨fun j hj => missing j (by omega), ?_⟩
      intro j hj b c hb hc
      rw [hz c hc]
      exact safe i j hj b hb
    exact lt_of_le_of_ne ((h (s i)).2 allowed) (missing _ limit)
  let f : Fin M → Fin v × Fin 2 := fun i =>
    (⟨a (s i), small i⟩, ⟨s i - r i - 1, by have := near i; omega⟩)
  have inj : Function.Injective f := by
    intro i j eq
    have es : s i = s j :=
      injective h (congrArg (fun x : Fin v × Fin 2 => x.1.val) eq)
    have ed : s i - r i - 1 = s j - r j - 1 :=
      congrArg (fun x : Fin v × Fin 2 => x.2.val) eq
    have := near i
    have := near j
    apply distinct
    omega
  have card := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin, Fintype.card_prod, M] at card
  omega

/-- The even neighbour below each positive power of two must occur. -/
theorem almost_ones (L : ℕ) (pos : 0 < L) :
    ∃ r ≤ 2 ^ (2 * (2 ^ L - 2) + 1) + 1, a r = 2 ^ L - 2 := by
  apply bounded_hit h
  intro j hj
  rcases hj with ⟨lo, bit⟩
  have big : 1 < (2 : ℕ) ^ L := one_lt_pow₀ (by decide) pos.ne'
  have lt : (2 ^ L - 2 : ℕ).log2 < L := by
    by_cases e : 2 ^ L - 2 = (0 : ℕ)
    · rw [e]
      exact pos
    · exact (Nat.log2_lt e).mpr (by omega)
  cases j with
  | zero => rfl
  | succ i =>
    rw [Nat.testBit_two_pow_sub_succ (x := 1) big, decide_eq_true (by omega),
      Nat.testBit_succ] at bit
    simp at bit

end KnightTail
