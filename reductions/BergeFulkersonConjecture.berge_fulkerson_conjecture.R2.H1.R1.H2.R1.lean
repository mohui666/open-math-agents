import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1

/-
# Two independent switches at a four-edge cut

Boundary types and the two acyclic completions are from E. Mačajová and
G. Mazzuoccolo, Reduction of the Berge-Fulkerson conjecture to cyclically
5-edge-connected snarks. The argument here uses normalized boundary colours
and an involution on the vertex-colour incidences of each alternating path.
-/

-- Credit: @mohui666
namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1_H2_R1
open SimpleGraph Finset BergeFulkersonConjecture Function

/-- Shore states for joining the dangling ends in two pairs, indexed by
the partner of the first end. Only one shore occurs in this hypothesis. -/
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
    IsCubic K → K.IsBridgeless →
    (∀ T : Finset W, 1 < T.card → T.card + 1 < Fintype.card W →
      4 ≤ ((T.product univ).filter (fun p : W × W => p.2 ∉ T ∧ K.Adj p.1 p.2)).card) →
    ∀ S : Finset W, 2 < S.card → S.card + 2 < Fintype.card W →
    ∀ e : Fin 4 → W × W, Injective e →
    (∀ v w, (∃ j, e j = (v,w)) ↔ v ∈ S ∧ w ∉ S ∧ K.Adj v w) →
    let A := fun a b : Fin 4 =>
      ∃ (P Q : Bool → W → W) (D : W → W),
        (∀ i x, x ∈ S → K.Adj x (P i x) ∧ (P i x ∈ S → P i (P i x) = x)) ∧
        (∀ i x, x ∈ S → K.Adj x (Q i x) ∧ (Q i x ∈ S → Q i (Q i x) = x)) ∧
        (∀ x, x ∈ S → K.Adj x (D x) ∧ D x ∈ S ∧ D (D x) = x) ∧
        (∀ x, x ∈ S → ∀ y, (univ.filter fun i => P i x = y).card +
          (univ.filter fun i => Q i x = y).card + (if D x = y then 1 else 0) ≤ 2) ∧
        (∀ j i, P i (e j).1 = (e j).2 ↔ i = decide (a ≠ 0 ∧ j ≠ 0 ∧ j ≠ a)) ∧
        (∀ j i, Q i (e j).1 = (e j).2 ↔ i = decide (b ≠ 0 ∧ j ≠ 0 ∧ j ≠ b))
    ∀ a b : Fin 4, a = 0 ∨ b = 0 → a ≠ b → A a a ∨ A a b ∨ A b b

/-- Shore states for the two-vertex completions, indexed by the two
nonconstant pair types avoiding the grouping at the new vertices. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
    IsCubic K → K.IsBridgeless →
    (∀ T : Finset W, 1 < T.card → T.card + 1 < Fintype.card W →
      4 ≤ ((T.product univ).filter (fun p : W × W => p.2 ∉ T ∧ K.Adj p.1 p.2)).card) →
    ∀ S : Finset W, 2 < S.card → S.card + 2 < Fintype.card W →
    ∀ e : Fin 4 → W × W, Injective e →
    (∀ v w, (∃ j, e j = (v,w)) ↔ v ∈ S ∧ w ∉ S ∧ K.Adj v w) →
    let A := fun a b : Fin 4 =>
      ∃ (P Q : Bool → W → W) (D : W → W),
        (∀ i x, x ∈ S → K.Adj x (P i x) ∧ (P i x ∈ S → P i (P i x) = x)) ∧
        (∀ i x, x ∈ S → K.Adj x (Q i x) ∧ (Q i x ∈ S → Q i (Q i x) = x)) ∧
        (∀ x, x ∈ S → K.Adj x (D x) ∧ D x ∈ S ∧ D (D x) = x) ∧
        (∀ x, x ∈ S → ∀ y, (univ.filter fun i => P i x = y).card +
          (univ.filter fun i => Q i x = y).card + (if D x = y then 1 else 0) ≤ 2) ∧
        (∀ j i, P i (e j).1 = (e j).2 ↔ i = decide (a ≠ 0 ∧ j ≠ 0 ∧ j ≠ a)) ∧
        (∀ j i, Q i (e j).1 = (e j).2 ↔ i = decide (b ≠ 0 ∧ j ≠ 0 ∧ j ≠ b))
    ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b → A a a ∨ A a b ∨ A b b

/-- The orbit of an exposed slot has just two exposed slots. The two
involutions are the edge traversal and the colour change at a vertex. -/
lemma alternating_orbit {α : Type} [Finite α] (u v : α → α)
    (hu : Involutive u) (hv : Involutive v) (hne : ∀ t, v t ≠ t)
    (x : α) (hx : u x = x) :
    ∃ (C : α → Prop) (y : α), y ≠ x ∧ u y = y ∧
      (∀ t, C (u t) ↔ C t) ∧ (∀ t, C (v t) ↔ C t) ∧
      (∀ t, u t = t → (C t ↔ t = x ∨ t = y)) := by
  let f := u ∘ v
  let p := minimalPeriod f x
  have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts
    ((hu.injective.comp hv.injective).mem_periodicPts x)
  have cyc : f^[p] x = x := isPeriodicPt_minimalPeriod f x
  have step (i : ℕ) : u (f^[i + 1] x) = v (f^[i] x) := by
    rw [iterate_succ_apply']
    exact hu _
  have reflect (i j : ℕ) (h : i + j = p) : u (f^[i] x) = f^[j] x := by
    induction i generalizing j with
    | zero =>
      have : j = p := by omega
      rw [this, cyc]
      exact hx
    | succ i ih =>
      have q := ih (j + 1) (by omega)
      rw [step, ← hv (f^[j] x)]
      apply congrArg v
      rw [← step, ← q, hu]
  have heven : p / 2 + p / 2 = p := by
    by_contra ho
    exact hne (f^[p / 2] x) ((step _).symm.trans (reflect _ _ (by omega)))
  let C := fun t => ∃ i : ℕ, f^[i] x = t
  have stable : ∀ t, C t → C (u t) := by
    rintro _ ⟨i, rfl⟩
    have hi := Nat.mod_lt i hp
    refine ⟨p - i % p, ?_⟩
    rw [← reflect (i % p) _ (by omega), iterate_mod_minimalPeriod_eq]
  have stable' : ∀ t, C t → C (v t) := by
    rintro _ ⟨i, rfl⟩
    rw [← step]
    exact stable _ ⟨i + 1, rfl⟩
  have inj (i j : ℕ) (hi : i < p) (hj : j < p) (h : f^[i] x = f^[j] x) : i = j :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  refine ⟨C, f^[p / 2] x, ?_, reflect _ _ heven,
    fun t => ⟨fun ht => (hu t) ▸ stable _ ht, stable t⟩,
    fun t => ⟨fun ht => (hv t) ▸ stable' _ ht, stable' t⟩, ?_⟩
  · intro h
    have := inj (p / 2) 0 (by omega) hp h
    omega
  · intro t ht
    constructor
    · rintro ⟨i, rfl⟩
      have hm : f^[i % p] x = f^[i] x := iterate_mod_minimalPeriod_eq
      rw [← hm] at ht ⊢
      have hi := Nat.mod_lt i hp
      by_cases h0 : i % p = 0
      · left; rw [h0]; rfl
      · right
        have he := inj (i % p) (p - i % p) hi (by omega)
          (ht.symm.trans (reflect _ _ (by omega)))
        rw [show i % p = p / 2 by omega]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨_, rfl⟩

/-- A boundary word is constant or splits the four positions into two pairs.
Keeping the pair containing zero and flipping the other positions changes its type. -/
lemma change_type : ∀ (a m : Fin 4), m ≠ 0 → ∃ c : Fin 4, c ≠ a ∧
    ∀ j : Fin 4, decide (c ≠ 0 ∧ j ≠ 0 ∧ j ≠ c) =
      if j = 0 ∨ j = m then decide (a ≠ 0 ∧ j ≠ 0 ∧ j ≠ a)
      else !(decide (a ≠ 0 ∧ j ≠ 0 ∧ j ≠ a)) := by
  decide

/-- Switch a single pair of local matchings while preserving every multiplicity. -/
lemma switch_pair {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W)
    (S : Finset W) (e : Fin 4 → W × W) (inj : Injective e)
    (cut : ∀ v w, (∃ j, e j = (v,w)) ↔ v ∈ S ∧ w ∉ S ∧ K.Adj v w)
    (a : Fin 4) (P : Bool → W → W)
    (pm : ∀ i x, x ∈ S → K.Adj x (P i x) ∧ (P i x ∈ S → P i (P i x) = x))
    (trace : ∀ j i, P i (e j).1 = (e j).2 ↔ i = decide (a ≠ 0 ∧ j ≠ 0 ∧ j ≠ a)) :
    ∃ (c : Fin 4) (Q : Bool → W → W), c ≠ a ∧
      (∀ i x, x ∈ S → K.Adj x (Q i x) ∧ (Q i x ∈ S → Q i (Q i x) = x)) ∧
      (∀ j i, Q i (e j).1 = (e j).2 ↔ i = decide (c ≠ 0 ∧ j ≠ 0 ∧ j ≠ c)) ∧
      ∀ x y, (univ.filter fun i => Q i x = y).card =
        (univ.filter fun i => P i x = y).card := by
  classical
  have he (j) : (e j).1 ∈ S ∧ (e j).2 ∉ S ∧ K.Adj (e j).1 (e j).2 :=
    (cut _ _).mp ⟨j, rfl⟩
  let row := fun j : Fin 4 => decide (a ≠ 0 ∧ j ≠ 0 ∧ j ≠ a)
  let port : Fin 4 → (↥S × Bool) := fun j => (⟨(e j).1, (he j).1⟩, row j)
  have edge (j) : P (row j) (e j).1 = (e j).2 := (trace j _).mpr rfl
  have pi : Injective port := by
    intro j k h
    have h1 : (e j).1 = (e k).1 := congrArg (fun z : ↥S × Bool => z.1.val) h
    have h2 : row j = row k := congrArg Prod.snd h
    apply inj
    apply Prod.ext h1
    rw [← edge j, ← edge k, h1, h2]
  let u : (↥S × Bool) → (↥S × Bool) := fun t =>
    if h : P t.2 t.1.val ∈ S then (⟨P t.2 t.1.val, h⟩, t.2) else t
  let v : (↥S × Bool) → (↥S × Bool) := fun t => (t.1, !t.2)
  have hu : Involutive u := by
    rintro ⟨⟨x,hx⟩,i⟩
    by_cases h : P i x ∈ S
    · have back := (pm i x hx).2 h
      simp [u, h, back, hx]
    · simp [u,h]
  have hv : Involutive v := by rintro ⟨x,i⟩; simp [v]
  have free : ∀ t, v t ≠ t := by rintro ⟨x,i⟩; cases i <;> simp [v]
  have fixed (j) : u (port j) = port j := by
    have out := (he j).2.1
    simp [u, port, edge, out]
  obtain ⟨C, y, ny, fy, cu, cv, exposed⟩ :=
    alternating_orbit u v hu hv free (port 0) (fixed 0)
  have all_ports (t) (ft : u t = t) : ∃ j, port j = t := by
    obtain ⟨⟨x,hx⟩,i⟩ := t
    have h := (pm i x hx).1
    have out : P i x ∉ S := by
      intro hin
      have eq : P i x = x := by
        have := congrArg (fun z : ↥S × Bool => z.1.val) ft
        simpa [u, hin] using this
      exact h.ne eq.symm
    obtain ⟨j, hj⟩ := (cut x (P i x)).mpr ⟨hx, out, h⟩
    refine ⟨j, Prod.ext (Subtype.ext (congrArg Prod.fst hj)) ?_⟩
    exact ((trace j i).mp (by rw [hj])).symm
  obtain ⟨m, hm⟩ := all_ports y fy
  have mn : m ≠ 0 := fun h => ny (hm.symm.trans (congrArg port h))
  obtain ⟨c, hc, code⟩ := change_type a m mn
  let keep := fun x : W => ∃ h : x ∈ S, C (⟨x,h⟩, false)
  have keep_iff (x) (hx : x ∈ S) (i : Bool) : keep x ↔ C (⟨x,hx⟩, i) := by
    have h0 : keep x ↔ C (⟨x,hx⟩, false) := ⟨fun ⟨_,h⟩ => h, fun h => ⟨hx,h⟩⟩
    cases i
    · exact h0
    · exact h0.trans (cv (⟨x,hx⟩,false)).symm
  have along (x) (hx : x ∈ S) (i) (hin : P i x ∈ S) : keep (P i x) ↔ keep x := by
    rw [keep_iff _ hin i, keep_iff _ hx i]
    simpa [u, hin] using cu (⟨x,hx⟩,i)
  have ends (j) : keep (e j).1 ↔ j = 0 ∨ j = m := by
    rw [keep_iff _ (he j).1 (row j)]
    change C (port j) ↔ _
    rw [exposed _ (fixed j), ← hm, pi.eq_iff, pi.eq_iff]
  let Q := fun (i : Bool) (x : W) => if keep x then P i x else P (!i) x
  refine ⟨c, Q, hc, ?_, ?_, ?_⟩
  · intro i x hx
    by_cases h : keep x
    · simp only [Q, if_pos h]
      refine ⟨(pm i x hx).1, fun h' => ?_⟩
      rw [if_pos ((along x hx i h').mpr h)]
      exact (pm i x hx).2 h'
    · simp only [Q, if_neg h]
      refine ⟨(pm (!i) x hx).1, fun h' => ?_⟩
      rw [if_neg (mt (along x hx (!i) h').mp h)]
      exact (pm (!i) x hx).2 h'
  · intro j i
    unfold Q
    rw [code]
    by_cases h : j = 0 ∨ j = m
    · rw [if_pos h, if_pos ((ends j).mpr h), trace]
    · rw [if_neg h, if_neg (mt (ends j).mp h), trace]
      exact (show ∀ p q : Bool, (!p) = q ↔ p = (!q) by decide) i _
  · intro x y
    by_cases h : keep x
    · simp only [Q, if_pos h]
    · apply Finset.card_bij' (fun i _ => !i) (fun i _ => !i)
      · intro i hi; simpa [Q,h] using hi
      · intro i hi; simpa [Q,h] using hi
      · intro i _; simp
      · intro i _; simp

/-- Acyclic completions give the two-vertex tests. Changing each pair
independently produces an entire rectangle of boundary states. -/
lemma shore (h₁ : H1) (h₂ : H2)
    {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (cub : IsCubic K) (br : K.IsBridgeless)
    (small : ∀ T : Finset W, 1 < T.card → T.card + 1 < Fintype.card W →
      4 ≤ ((T.product univ).filter (fun p : W × W => p.2 ∉ T ∧ K.Adj p.1 p.2)).card)
    (S : Finset W) (hs : 2 < S.card) (ht : S.card + 2 < Fintype.card W)
    (e : Fin 4 → W × W) (inj : Injective e)
    (cut : ∀ v w, (∃ j, e j = (v,w)) ↔ v ∈ S ∧ w ∉ S ∧ K.Adj v w) :
    let A := fun a b : Fin 4 =>
      ∃ (P Q : Bool → W → W) (D : W → W),
        (∀ i x, x ∈ S → K.Adj x (P i x) ∧ (P i x ∈ S → P i (P i x) = x)) ∧
        (∀ i x, x ∈ S → K.Adj x (Q i x) ∧ (Q i x ∈ S → Q i (Q i x) = x)) ∧
        (∀ x, x ∈ S → K.Adj x (D x) ∧ D x ∈ S ∧ D (D x) = x) ∧
        (∀ x, x ∈ S → ∀ y, (univ.filter fun i => P i x = y).card +
          (univ.filter fun i => Q i x = y).card + (if D x = y then 1 else 0) ≤ 2) ∧
        (∀ j i, P i (e j).1 = (e j).2 ↔ i = decide (a ≠ 0 ∧ j ≠ 0 ∧ j ≠ a)) ∧
        (∀ j i, Q i (e j).1 = (e j).2 ↔ i = decide (b ≠ 0 ∧ j ≠ 0 ∧ j ≠ b))
    (∀ x y, x ≠ y → A x x ∨ A x y ∨ A y y) ∧
    (∀ x y, A x y → A y x ∧ ∃ u v, u ≠ x ∧ v ≠ y ∧ A u y ∧ A x v ∧ A u v) := by
  constructor
  · intro a b hab
    by_cases h : a = 0 ∨ b = 0
    · exact h₁ K cub br small S hs ht e inj cut a b h hab
    · exact h₂ K cub br small S hs ht e inj cut a b
        (fun ha => h (.inl ha)) (fun hb => h (.inr hb)) hab
  · rintro a b ⟨P,Q,D,hp,hq,hd,cap,p,q⟩
    obtain ⟨c,U,hc,hu,r,cu⟩ := switch_pair K S e inj cut a P hp p
    obtain ⟨d,V,hd',hv,s,cv⟩ := switch_pair K S e inj cut b Q hq q
    refine ⟨⟨Q,P,D,hq,hp,hd,?_,q,p⟩, c,d,hc,hd',
      ⟨U,Q,D,hu,hq,hd,?_,r,q⟩, ⟨P,V,D,hp,hv,hd,?_,p,s⟩, ⟨U,V,D,hu,hv,hd,?_,r,s⟩⟩
    · intro x hx y; rw [Nat.add_comm (univ.filter fun i => Q i x = y).card]; exact cap x hx y
    · intro x hx y; rw [cu]; exact cap x hx y
    · intro x hx y; rw [cv]; exact cap x hx y
    · intro x hx y; rw [cu, cv]; exact cap x hx y

lemma five_count {W : Type} [DecidableEq W] (P Q : Bool → W → W) (D : W → W)
    (x y : W) :
    let F : Fin 5 → W → W := ![P false, P true, Q false, Q true, D]
    (univ.filter fun i => F i x = y).card =
      (univ.filter fun i => P i x = y).card + (univ.filter fun i => Q i x = y).card +
        (if D x = y then 1 else 0) := by
  simp [-Finset.sum_boole, Finset.card_filter, Fin.sum_univ_succ]
  ac_rfl

/-- In two disjoint state sets a loop on one side forbids every
incidence at its vertex on the other side. -/
lemma loop_excludes (L R : Fin 4 → Fin 4 → Prop)
    (hit : ∀ x y, x ≠ y → R x x ∨ R x y ∨ R y y)
    (l : ∀ x y, L x y → L y x ∧ ∃ u v, u ≠ x ∧ v ≠ y ∧ L u y ∧ L x v ∧ L u v)
    (r : ∀ x y, R x y → R y x ∧ ∃ u v, u ≠ x ∧ v ≠ y ∧ R u y ∧ R x v ∧ R u v)
    (sep : ∀ x y, L x y → R x y → False) (x : Fin 4) (xx : L x x) :
    ∀ y, ¬ R x y := by
  obtain ⟨a, b, ha, hb, ax, xb, ab⟩ := (l x x xx).2
  have xa := (l a x ax).1
  have hne : a ≠ b := by
    rintro rfl
    rcases hit x a ha.symm with h | h | h
    · exact sep _ _ xx h
    · exact sep _ _ xa h
    · exact sep _ _ ab h
  have away (t : Fin 4) (h : R x t) : t ≠ x ∧ t ≠ a ∧ t ≠ b :=
    ⟨fun e => sep _ _ xx (e ▸ h), fun e => sep _ _ xa (e ▸ h), fun e => sep _ _ xb (e ▸ h)⟩
  intro y hy
  obtain ⟨_, z, _, hz, _, xz, _⟩ := (r x y hy).2
  obtain ⟨yx, ya, yb⟩ := away y hy
  obtain ⟨zx, za, zb⟩ := away z xz
  have bound := Finset.card_le_univ ({z,y,a,b,x} : Finset (Fin 4))
  simp [hz, zx, za, zb, yx, ya, yb, ha, hb, hne] at bound

lemma no_loop (L R : Fin 4 → Fin 4 → Prop)
    (lh : ∀ x y, x ≠ y → L x x ∨ L x y ∨ L y y)
    (rh : ∀ x y, x ≠ y → R x x ∨ R x y ∨ R y y)
    (l : ∀ x y, L x y → L y x ∧ ∃ u v, u ≠ x ∧ v ≠ y ∧ L u y ∧ L x v ∧ L u v)
    (r : ∀ x y, R x y → R y x ∧ ∃ u v, u ≠ x ∧ v ≠ y ∧ R u y ∧ R x v ∧ R u v)
    (sep : ∀ x y, L x y → R x y → False) (x : Fin 4) : ¬ L x x := by
  intro xx
  obtain ⟨a, _, ha, _, ax, _, _⟩ := (l x x xx).2
  have none := loop_excludes L R rh l r sep x xx
  rcases rh x a ha.symm with h | h | h
  · exact none x h
  · exact none a h
  · exact loop_excludes R L lh r l (fun i j b c => sep i j c b) a h x ax

lemma common_state (L R : Fin 4 → Fin 4 → Prop)
    (lh : ∀ x y, x ≠ y → L x x ∨ L x y ∨ L y y)
    (rh : ∀ x y, x ≠ y → R x x ∨ R x y ∨ R y y)
    (l : ∀ x y, L x y → L y x ∧ ∃ u v, u ≠ x ∧ v ≠ y ∧ L u y ∧ L x v ∧ L u v)
    (r : ∀ x y, R x y → R y x ∧ ∃ u v, u ≠ x ∧ v ≠ y ∧ R u y ∧ R x v ∧ R u v) :
    ∃ x y, L x y ∧ R x y := by
  by_contra h
  have sep : ∀ x y, L x y → R x y → False := fun x y a b => h ⟨x,y,a,b⟩
  have nl := no_loop L R lh rh l r sep
  have nr := no_loop R L rh lh r l (fun i j b c => sep i j c b)
  exact sep 0 1 (((lh 0 1 (by decide)).resolve_left (nl 0)).resolve_right (nl 1))
    (((rh 0 1 (by decide)).resolve_left (nr 0)).resolve_right (nr 1))

/-- A partial choice of partners on each shore glues to an involution
as soon as the choices agree on the crossing edges. -/
lemma glue_partner {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W)
    (S : Finset W) (e : Fin 4 → W × W)
    (cut : ∀ v w, (∃ j, e j = (v,w)) ↔ v ∈ S ∧ w ∉ S ∧ K.Adj v w)
    (L R : W → W)
    (l : ∀ x, x ∈ S → K.Adj x (L x) ∧ (L x ∈ S → L (L x) = x))
    (r : ∀ x, x ∈ Sᶜ → K.Adj x (R x) ∧ (R x ∈ Sᶜ → R (R x) = x))
    (cross : ∀ j, L (e j).1 = (e j).2 ↔ R (e j).2 = (e j).1) :
    let F := fun x => if x ∈ S then L x else R x
    (∀ x, K.Adj x (F x)) ∧ Involutive F := by
  have agree (v w) (h : v ∈ S) (g : w ∉ S) (a : K.Adj v w) : L v = w ↔ R w = v := by
    obtain ⟨j,hj⟩ := (cut v w).mpr ⟨h,g,a⟩
    simpa only [hj] using cross j
  constructor
  · intro x
    by_cases h : x ∈ S
    · simpa only [if_pos h] using (l x h).1
    · simpa only [if_neg h] using (r x (mem_compl.mpr h)).1
  · intro x
    dsimp only
    by_cases h : x ∈ S
    · rw [if_pos h]
      by_cases g : L x ∈ S
      · rw [if_pos g]; exact (l x h).2 g
      · rw [if_neg g]; exact (agree x (L x) h g (l x h).1).mp rfl
    · rw [if_neg h]
      have hr := r x (mem_compl.mpr h)
      by_cases g : R x ∈ S
      · rw [if_pos g]; exact (agree (R x) x g h hr.1.symm).mpr rfl
      · rw [if_neg g]; exact hr.2 (mem_compl.mpr g)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 →
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1.H2 := by
  classical
  intro h₁ h₂
  unfold OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1.H2
  intro W _ _ K _ cub br small S hs ht hc
  let B := (S.product (univ : Finset W)).filter (fun p => p.2 ∉ S ∧ K.Adj p.1 p.2)
  let enum := Fintype.equivFinOfCardEq (show Fintype.card (↥B) = 4 by
    rw [Fintype.card_coe]; exact hc)
  let e := fun j : Fin 4 => (enum.symm j).val
  have inj : Injective e := Subtype.val_injective.comp enum.symm.injective
  have cut (v w) : (∃ j, e j = (v,w)) ↔ v ∈ S ∧ w ∉ S ∧ K.Adj v w := by
    have mem : (v,w) ∈ B ↔ v ∈ S ∧ w ∉ S ∧ K.Adj v w := by simp [B]
    rw [← mem]
    constructor
    · rintro ⟨j,hj⟩; rw [← hj]; exact (enum.symm j).property
    · intro h
      exact ⟨enum ⟨(v,w), h⟩, by simp [e]⟩
  let e' := fun j => (e j).swap
  have inj' : Injective e' := Prod.swap_injective.comp inj
  have cut' (v w) : (∃ j, e' j = (v,w)) ↔ v ∈ Sᶜ ∧ w ∉ Sᶜ ∧ K.Adj v w := by
    have flip : (∃ j, e' j = (v,w)) ↔ ∃ j, e j = (w,v) := by
      constructor <;> rintro ⟨j,hj⟩ <;> refine ⟨j, ?_⟩
      · simpa [e'] using congrArg Prod.swap hj
      · simp [e', hj]
    rw [flip, cut, mem_compl, mem_compl, not_not, K.adj_comm]
    tauto
  have sc := Finset.card_add_card_compl S
  have left := shore h₁ h₂ K cub br small S hs ht e inj cut
  have right := shore h₁ h₂ K cub br small Sᶜ (by omega) (by omega) e' inj' cut'
  obtain ⟨a,b,⟨P,Q,D,hp,hq,hd,cap,p,q⟩,⟨U,V,E,hu,hv,he,bnd,u,v⟩⟩ :=
    common_state _ _ left.1 right.1 left.2 right.2
  let L : Fin 5 → W → W := ![P false, P true, Q false, Q true, D]
  let R : Fin 5 → W → W := ![U false, U true, V false, V true, E]
  let F := fun (i : Fin 5) (x : W) => if x ∈ S then L i x else R i x
  have all (i) : (∀ x, K.Adj x (F i x)) ∧ Involutive (F i) := by
    have cp (t : Bool) (j) : P t (e j).1 = (e j).2 ↔ U t (e j).2 = (e j).1 :=
      (p j t).trans (u j t).symm
    have cq (t : Bool) (j) : Q t (e j).1 = (e j).2 ↔ V t (e j).2 = (e j).1 :=
      (q j t).trans (v j t).symm
    fin_cases i
    · exact glue_partner K S e cut _ _ (hp false) (hu false) (cp false)
    · exact glue_partner K S e cut _ _ (hp true) (hu true) (cp true)
    · exact glue_partner K S e cut _ _ (hq false) (hv false) (cq false)
    · exact glue_partner K S e cut _ _ (hq true) (hv true) (cq true)
    · refine glue_partner K S e cut D E
        (fun x m => ⟨(hd x m).1, fun _ => (hd x m).2.2⟩)
        (fun x m => ⟨(he x m).1, fun _ => (he x m).2.2⟩) ?_
      intro j
      obtain ⟨hl,hr,_⟩ := (cut (e j).1 (e j).2).mp ⟨j, rfl⟩
      constructor
      · intro bad; exact (hr (bad ▸ (hd _ hl).2.1)).elim
      · intro bad
        have hm := (he _ (mem_compl.mpr hr)).2.1
        exact (mem_compl.mp hm (bad.symm ▸ hl)).elim
  let M : Fin 5 → K.Subgraph := fun i =>
    { verts := Set.univ
      Adj := fun x y => F i x = y
      adj_sub := by intro x y h; rw [← h]; exact (all i).1 x
      edge_vert := by simp
      symm := ⟨fun x y h => by rw [← h]; exact (all i).2 x⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro i
    exact Subgraph.isPerfectMatching_iff.mpr fun x => ⟨F i x, rfl, fun _ h => Eq.symm h⟩
  · intro x y _
    refine le_trans (b := (univ.filter fun i => F i x = y).card) ?_ ?_
    · apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact hi
    by_cases hx : x ∈ S
    · simp only [F, if_pos hx]
      exact (five_count P Q D x y).trans_le (cap x hx y)
    · simp only [F, if_neg hx]
      exact (five_count U V E x y).trans_le (bnd x (mem_compl.mpr hx) y)

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1_H2_R1
