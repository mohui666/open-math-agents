import OMAStatements.S_mo_244949

/-!
Threshold strategies for the Snake and the Hunter (OEIS A394517).
The imported game is the original rectangular-grid definition from MO 244949.
The two 7 × 7 policies replayed in computations/A394517 use the existential
and universal steps below. No theorem uses the imported 6 × 6 assertion.
-/
namespace A394517Seven

open OMA.S_mo_244949

abbrev Cell (R C : ℕ) := Fin R × Fin C

private theorem maxFold {α : Type*} (xs : List α) (f : α → ℕ) (q acc : ℕ) :
    q ≤ xs.foldl (fun a x => max a (f x)) acc ↔ q ≤ acc ∨ ∃ x ∈ xs, q ≤ f x := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, or_assoc]

private theorem minFold {α : Type*} (xs : List α) (f : α → ℕ) (q acc : ℕ) :
    q ≤ xs.foldl (fun a x => min a (f x)) acc ↔ q ≤ acc ∧ ∀ x ∈ xs, q ≤ f x := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, and_assoc]

/-- Whether the snake can force at least `q` edges. -/
def reaches {R C : ℕ} (q : ℕ) : ℕ → List (Cell R C) → Bool → Bool
  | 0, path, _ => decide (q ≤ path.length - 1)
  | fuel + 1, path, snake =>
    match extensions path with
    | [] => decide (q ≤ path.length - 1)
    | e :: es =>
      if snake then (e :: es).any (fun child => reaches q fuel child false)
      else (e :: es).all (fun child => reaches q fuel child true)

/-- Threshold play agrees with the integer minimax from every path and turn. -/
theorem reaches_iff {R C : ℕ} (q k : ℕ) (s : List (Cell R C)) (turn : Bool) :
    reaches q k s turn = true ↔ q ≤ value k s turn := by
  induction k generalizing s turn with
  | zero => simp [reaches, value]
  | succ k ih =>
    cases h : extensions s with
    | nil => simp [reaches, value, h]
    | cons e es =>
      cases turn <;> simp [reaches, value, h, maxFold, minFold, ih]

def openings (R C : ℕ) : List (Cell R C × Cell R C) :=
  (((points R C).flatMap fun a => (points R C).map fun b => (a, b)).filter
    (fun e => Adj e.1 e.2))

def canForce (R C q : ℕ) : Bool :=
  (openings R C).any fun e => reaches q (R*C) [e.1, e.2] false

theorem canForce_iff (R C q : ℕ) (hq : 0 < q) :
    canForce R C q = true ↔ q ≤ gameValue R C := by
  change ((openings R C).any _) = true ↔ q ≤ (openings R C).foldl _ 0
  simp [maxFold, reaches_iff, Nat.not_le_of_gt hq]

private theorem extension_step {R C : ℕ} {s t : List (Cell R C)}
    (h : t ∈ extensions s) :
    ∃ u v, v ∉ s ∧ Adj u v = true ∧
      ((s.head? = some u ∧ t = v :: s) ∨ (s.getLast? = some u ∧ t = s ++ [v])) := by
  cases hh : s.head? with
  | none => simp [extensions, hh] at h
  | some a =>
    cases ht : s.getLast? with
    | none => simp [extensions, hh, ht] at h
    | some b =>
      simp only [extensions, hh, ht, List.mem_append, List.mem_map, List.mem_filter,
        Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨v, ⟨_, hAdj, hv⟩, rfl⟩ | ⟨v, ⟨_, hAdj, hv⟩, rfl⟩
      · exact ⟨a, v, by simpa using hv, hAdj, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, v, by simpa using hv, hAdj, Or.inr ⟨rfl, rfl⟩⟩

private theorem value_lower {R C : ℕ} (k : ℕ) (s : List (Cell R C)) (turn : Bool) :
    s.length - 1 ≤ value k s turn := by
  induction k generalizing s turn with
  | zero => rfl
  | succ k ih =>
    cases h : extensions s with
    | nil => simp [value, h]
    | cons e es =>
      have allChildren (z) (hz : z ∈ e :: es) (b : Bool) : s.length - 1 ≤ value k z b := by
        rw [← h] at hz
        obtain ⟨_, v, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := extension_step hz
        · exact le_trans (by simp) (ih (v :: s) b)
        · exact le_trans (by simp) (ih (s ++ [v]) b)
      cases turn with
      | false =>
        simp only [value, h, Bool.false_eq_true, if_false, minFold]
        exact ⟨allChildren e (.head _) true, fun z hz => allChildren z (.tail _ hz) true⟩
      | true =>
        simp only [value, h, if_true, maxFold]
        exact Or.inl (allChildren e (.head _) false)

/-- Any predicate on paths preserved by extension bounds all future scores
if it bounds the current length. This justifies cutting a trapped region. -/
theorem value_le_of_invariant {R C B : ℕ} (P : List (Cell R C) → Prop)
    (bound : ∀ s, P s → s.length - 1 ≤ B)
    (closed : ∀ s, P s → ∀ t ∈ extensions s, P t)
    (k : ℕ) (s : List (Cell R C)) (hs : P s) (turn : Bool) : value k s turn ≤ B := by
  have hfalse : ∀ (l : ℕ) (p : List (Cell R C)), P p → ∀ b, reaches (B+1) l p b = false := by
    intro l
    induction l with
    | zero =>
      intro p hp b
      simpa [reaches] using Nat.not_lt.mpr (bound p hp)
    | succ l ih =>
      intro p hp b
      cases h : extensions p with
      | nil => simpa [reaches, h] using Nat.not_lt.mpr (bound p hp)
      | cons e es =>
        have child (z) (hz : z ∈ e :: es) (b : Bool) : reaches (B+1) l z b = false :=
          ih z (closed p hp z (h ▸ hz)) b
        cases b <;> simp [reaches, h, child]
        exact fun z hz => child z (.tail _ hz) false
  have h : ¬ B+1 ≤ value k s turn := fun hv =>
    (Bool.eq_false_iff.mp (hfalse k s hs turn)) ((reaches_iff (B+1) k s turn).mpr hv)
  omega

/-- The lower policy can stop as soon as its target has been reached. -/
theorem reached_stays_reached {R C q : ℕ} (k : ℕ) (s : List (Cell R C)) (turn : Bool)
    (h : q ≤ s.length - 1) : q ≤ value k s turn := h.trans (value_lower k s turn)

/-- Let `tips` contain both current ends and be closed under steps to vertices
unused by the current path. Every future path fits inside the old path plus
`tips`. The upper replay takes the old endpoints and their reachable free cells. -/
theorem value_le_of_enclosure {R C : ℕ} (k : ℕ) (s : List (Cell R C)) (turn : Bool)
    (tips : Finset (Cell R C)) (hs : s.Nodup)
    (ends : ∀ u, s.head? = some u ∨ s.getLast? = some u → u ∈ tips)
    (step : ∀ u ∈ tips, ∀ v, Adj u v = true → v ∉ s → v ∈ tips) :
    value k s turn ≤ (s.toFinset ∪ tips).card - 1 := by
  let P (p : List (Cell R C)) := p.Nodup ∧ (∀ x ∈ s, x ∈ p) ∧
    (∀ x ∈ p, x ∈ s.toFinset ∪ tips) ∧
    (∀ u, p.head? = some u ∨ p.getLast? = some u → u ∈ tips)
  apply value_le_of_invariant P _ _ k s _ turn
  · intro p hp
    obtain ⟨nd, _, within, _⟩ := hp
    have sub : p.toFinset ⊆ s.toFinset ∪ tips :=
      fun x hx => within x (List.mem_toFinset.mp hx)
    have card := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at card
    omega
  · intro p hp t ht
    obtain ⟨nd, old, within, tip⟩ := hp
    obtain ⟨u, v, fresh, adjacent, hmove⟩ := extension_step ht
    have unused : v ∉ s := fun h => fresh (old v h)
    rcases hmove with ⟨hfirst, rfl⟩ | ⟨hlast, rfl⟩
    · have vk := step u (tip u (.inl hfirst)) v adjacent unused
      have ne : p ≠ [] := by rintro rfl; simp at hfirst
      refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, fun x hx => .tail _ (old x hx), ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact Finset.mem_union_right _ vk
        · exact within _ h
      · intro x hx
        rcases hx with hx | hx
        · simpa using (Option.some.inj hx ▸ vk)
        · exact tip x (.inr ((List.getLast?_cons_of_ne_nil ne).symm.trans hx))
    · have vk := step u (tip u (.inr hlast)) v adjacent unused
      have ne : p ≠ [] := by rintro rfl; simp at hlast
      have nd' : (p ++ [v]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh, nd⟩)
      refine ⟨nd', fun x hx => List.mem_append_left _ (old x hx), ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact within _ h
        · have eq : x = v := List.mem_singleton.mp h
          exact eq ▸ Finset.mem_union_right _ vk
      · intro x hx
        rcases hx with hx | hx
        · exact tip x (.inl ((List.head?_append_of_ne_nil p ne).symm.trans hx))
        · have eq : v = x := by simpa using hx
          exact eq ▸ vk
  · exact ⟨hs, fun _ h => h, fun _ h => Finset.mem_union_left _ (List.mem_toFinset.mpr h), ends⟩

/-- The two consecutive thresholds determine the exact finite-board score. -/
theorem seven_thresholds :
    gameValue 7 7 = 38 ↔ canForce 7 7 38 = true ∧ canForce 7 7 39 = false := by
  have lo := canForce_iff 7 7 38 (by decide)
  have hi := canForce_iff 7 7 39 (by decide)
  constructor
  · intro he
    refine ⟨lo.mpr (by omega), Bool.eq_false_iff.mpr (fun h => ?_)⟩
    have := hi.mp h
    omega
  · rintro ⟨hl, hu⟩
    have := lo.mp hl
    have hlt : ¬ 39 ≤ gameValue 7 7 := fun h => (Bool.eq_false_iff.mp hu) (hi.mpr h)
    omega

end A394517Seven
