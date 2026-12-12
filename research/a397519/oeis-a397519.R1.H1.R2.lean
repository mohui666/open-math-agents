import OMAReductions.R_oeis_a397519_R1

-- Reduction oeis-a397519.R1.H1.R2 of step oeis-a397519.R1.H1
-- Credit: @mohui666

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

end OMA.R_oeis_a397519_R1_H1_R2
