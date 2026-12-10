import OMAReductions.R_wp_vertex_coloring_game_R1_H2_R2

namespace ColorProtection
open OMA.S_wp_vertex_coloring_game Function
open OMA.R_wp_vertex_coloring_game_R1_H2_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k K : ℕ}

theorem safe_continuations {s : V → Option (Fin k)} {v : V} {d : Fin K} (e : Fin k ↪ Fin K)
    (new : d ∉ Set.range e) (t0 : V → Option (Fin K)) (tv0 : t0 v = some d)
    (ext0 : ∀ x a, s x = some a → t0 x = some (e a))
    (prop0 : ∀ x y c, G.Adj x y → t0 x = some c → t0 y ≠ some c)
    (safe : ∀ x, t0 x = none → s x = none → x ≠ v →
      ¬ ∃ f : {c : Fin k // LegalMove G s x c} ↪ V,
        ∀ c, f c ≠ v ∧ G.Adj x (f c) ∧ LegalMove G s (f c) c.val)
    (turn : Player) : AliceWinsFrom G K turn t0 := by
  classical
  let P (t : V → Option (Fin K)) := t v = some d ∧
    (∀ x a, s x = some a → t x = some (e a)) ∧
    (∀ x y c, G.Adj x y → t x = some c → t y ≠ some c) ∧
    (∀ x, t x = none → t0 x = none)
  have ready (t : V → Option (Fin K)) (h : P t) : NoBlockedVertex G t := by
    obtain ⟨tv, ext, pt, subset⟩ := h
    intro x hx
    have oldBlank : s x = none := by
      cases hs : s x with
      | none => rfl
      | some a => exact False.elim (by simpa [hx] using ext x a hs)
    have xv : x ≠ v := fun eq => by subst x; simp [hx] at tv
    by_contra lost
    apply safe x (subset x hx) oldBlank xv
    have witness (c : {a : Fin k // LegalMove G s x a}) :
        ∃ y, t y = some (e c.val) ∧ y ≠ v ∧ G.Adj x y ∧ LegalMove G s y c.val := by
      have hbad : ¬ LegalMove G t x (e c.val) := fun hl => lost ⟨_, hl⟩
      have existsY : ∃ y, G.Adj x y ∧ t y = some (e c.val) := by
        by_contra hn
        apply hbad
        exact ⟨hx,fun y hy heq => hn ⟨y, hy, heq⟩⟩
      obtain ⟨y, hxy, ty⟩ := existsY
      have yv : y ≠ v := by
        intro heq
        subst y
        exact new ⟨_, Option.some.inj (ty.symm.trans tv)⟩
      have oldY : s y = none := by
        cases hy : s y with
        | none => rfl
        | some b =>
          have eb := e.injective (Option.some.inj ((ext y b hy).symm.trans ty))
          exact False.elim (c.property.2 y hxy (eb ▸ hy))
      refine ⟨y, ty, yv, hxy, oldY, ?_⟩
      intro u hyu hu
      exact pt y u _ hyu ty (ext u c.val hu)
    choose f hf using witness
    let emb : {a : Fin k // LegalMove G s x a} ↪ V :=
      ⟨f, fun a b eq => Subtype.ext (e.injective (Option.some.inj
        ((hf a).1.symm.trans (by simpa only [eq] using (hf b).1))))⟩
    exact ⟨emb, fun c => (hf c).2⟩
  have stable (t : V → Option (Fin K)) (h : P t) (u : V) (c : Fin K)
      (leg : LegalMove G t u c) : P (update t u (some c)) := by
    obtain ⟨tv, ext, pt, subset⟩ := h
    have vu : v ≠ u := fun eq => by subst u; cases (tv.symm.trans leg.1)
    refine ⟨by rw [update_of_ne vu, tv], ?_, proper_update pt leg, ?_⟩
    · intro y a hy
      have yu : y ≠ u := by
        rintro rfl
        have := ext y a hy
        simp [leg.1] at this
      exact (update_of_ne yu ..).trans (ext y a hy)
    · intro x hx
      by_cases same : x=u
      · subst x; simp at hx
      · exact subset x (by simpa only [update_of_ne same] using hx)
  exact wins_of_invariant P ready stable t0 ⟨tv0,ext0,prop0,fun _ h => h⟩ turn

private theorem fresh_state {s : V → Option (Fin k)} {v : V} {d : Fin K}
    (e : Fin k ↪ Fin K) (proper : ∀ x y c, G.Adj x y → s x = some c → s y ≠ some c)
    (blank : s v = none) (new : d ∉ Set.range e) :
    let t := update (Option.map e ∘ s) v (some d)
    t v = some d ∧ (∀ y a, s y = some a → t y = some (e a)) ∧
      (∀ x y c, G.Adj x y → t x = some c → t y ≠ some c) := by
  classical
  have renamed : ∀ x y c, G.Adj x y → (Option.map e ∘ s) x = some c →
      (Option.map e ∘ s) y ≠ some c := by
    intro x y c hxy hx hy
    cases xs : s x with
    | none => simp [xs] at hx
    | some a =>
      cases ys : s y with
      | none => simp [ys] at hy
      | some b =>
        have eq := e.injective ((show e a = c by simpa [xs] using hx).trans
          (show e b = c by simpa [ys] using hy).symm)
        exact proper x y a hxy xs (eq ▸ ys)
  have fresh : LegalMove G (Option.map e ∘ s) v d := by
    refine ⟨by simp [blank], ?_⟩
    intro y _ eq
    cases hy : s y with
    | none => simp [hy] at eq
    | some a => exact new ⟨a,by simpa [hy] using eq⟩
  let t := update (Option.map e ∘ s) v (some d)
  have old : ∀ y a, s y = some a → t y = some (e a) := by
    intro y a sy
    have yv : y ≠ v := fun h => by subst y; simp [blank] at sy
    simp [t, update_of_ne yv, sy]
  exact ⟨update_self .., old, proper_update renamed fresh⟩

/-- Without a neighbor matching covering every originally legal color, no vertex can
be blocked after a fresh move, regardless of how either player continues. -/
theorem fresh_of_no_cover {s : V → Option (Fin k)} {v : V} {d : Fin K}
    (e : Fin k ↪ Fin K)
    (proper : ∀ x y c, G.Adj x y → s x = some c → s y ≠ some c)
    (blank : s v = none) (new : d ∉ Set.range e)
    (safe : ∀ x, s x = none → x ≠ v →
      ¬ ∃ f : {c : Fin k // LegalMove G s x c} ↪ V,
        ∀ c, f c ≠ v ∧ G.Adj x (f c) ∧ LegalMove G s (f c) c.val)
    (turn : Player) : AliceWinsFrom G K turn (update (Option.map e ∘ s) v (some d)) := by
  obtain ⟨tv, old, good⟩ := fresh_state e proper blank new
  exact safe_continuations e new _ tv old good (fun x _ hx xv => safe x hx xv) turn

omit [Fintype V] in
private theorem win_ready {m : ℕ} {s : V → Option (Fin m)} {p : Player}
    (w : AliceWinsFrom G m p s) : NoBlockedVertex G s := by
  cases w with
  | complete _ _ full =>
    intro v hv
    obtain ⟨c,hc⟩ := full v
    simp [hv] at hc
  | alice _ h _ _ _ _ => exact h
  | bob _ h _ => exact h

omit [Fintype V] in
private theorem bob_continue {s : V → Option (Fin k)} (w : AliceWinsFrom G k .bob s)
    {u : V} {c : Fin k} (leg : LegalMove G s u c) :
    AliceWinsFrom G k .alice (update s u (some c)) := by
  cases w with
  | complete _ _ full =>
    obtain ⟨a,ha⟩ := full u
    simp [leg.1] at ha
  | bob _ _ children => exact children u c leg

/-- The image of every blocking matching contains at least two distinct blank neighbors.
Thus a residual matching on any number of vacancies allows every legal continuation. -/
theorem fresh_of_residual_matching {s : V → Option (Fin k)} {v : V} {d : Fin K}
    (e : Fin k ↪ Fin K) (proper : ∀ x y c, G.Adj x y → s x = some c → s y ≠ some c)
    (blank : s v = none) (new : d ∉ Set.range e) (win : AliceWinsFrom G k .bob s)
    (matching : ∀ x y z, s x = none → s y = none → s z = none → x ≠ v → y ≠ v → z ≠ v →
        G.Adj x y → G.Adj x z → y = z)
    (turn : Player) : AliceWinsFrom G K turn (update (Option.map e ∘ s) v (some d)) := by
  apply fresh_of_no_cover e proper blank new _ turn
  intro x sx xv
  rintro ⟨f,h⟩
  obtain ⟨a, la⟩ := win_ready win x sx
  let c : {c : Fin k // LegalMove G s x c} := ⟨a,la⟩
  have fy := h c
  have xy : x ≠ f c := fy.2.1.ne
  let t := update s (f c) (some a)
  have tx : t x = none := by simpa [t,update_of_ne xy] using sx
  obtain ⟨b, lb⟩ := win_ready (bob_continue win fy.2.2) x tx
  have ba : b ≠ a := by
    rintro rfl
    exact lb.2 (f c) fy.2.1 (by simp [c])
  have oldB : LegalMove G s x b := by
    refine ⟨sx, ?_⟩
    intro u hu eq
    have une : u ≠ f c := fun h => by subst u; simp [fy.2.2.1] at eq
    exact lb.2 u hu (by simpa [update_of_ne une] using eq)
  let d' : {c : Fin k // LegalMove G s x c} := ⟨b,oldB⟩
  have hz := h d'
  have same := matching x (f c) (f d') sx fy.2.2.1 hz.2.2.1 xv fy.1 hz.1 fy.2.1 hz.2.1
  exact ba (congrArg Subtype.val (f.injective same)).symm

/-- If every covering matching is concentrated at one still-uncolored vertex, Alice
may color that vertex first. Every subsequent legal play finishes the coloring. -/
theorem fresh_of_one_exception {s : V → Option (Fin k)} {v : V} {d : Fin K}
    (e : Fin k ↪ Fin K) (proper : ∀ x y c, G.Adj x y → s x = some c → s y ≠ some c)
    (blank : s v = none) (new : d ∉ Set.range e) (win : AliceWinsFrom G k .bob s)
    (critical : V) (safe : ∀ x, s x = none → x ≠ v → x ≠ critical →
      ¬ ∃ f : {c : Fin k // LegalMove G s x c} ↪ V,
          ∀ c, f c ≠ v ∧ G.Adj x (f c) ∧ LegalMove G s (f c) c.val) :
    AliceWinsFrom G K .alice (update (Option.map e ∘ s) v (some d)) := by
  classical
  let t := update (Option.map e ∘ s) v (some d)
  obtain ⟨tv, old, good⟩ := fresh_state e proper blank new
  have blank_at {x : V} (hx : t x = none) : s x = none ∧ x ≠ v := by
    have xv : x ≠ v := fun h => by subst x; simp [t] at hx
    exact ⟨by simpa [t,update_of_ne xv] using hx, xv⟩
  have lift {x : V} (hx : t x = none) {a : Fin k} (leg : LegalMove G s x a) :
      LegalMove G t x (e a) := by
    refine ⟨hx, ?_⟩
    intro y hxy he
    by_cases yv : y=v
    · subst y
      exact new ⟨_, Option.some.inj (he.symm.trans tv)⟩
    · cases sy : s y with
      | none => simp [t,update_of_ne yv,sy] at he
      | some b =>
        have eq : b=a := e.injective (by simpa [t,update_of_ne yv,sy] using he)
        exact leg.2 y hxy (eq ▸ sy)
  have ready : NoBlockedVertex G t := by
    intro x hx
    obtain ⟨a, ha⟩ := win_ready win x (blank_at hx).1
    exact ⟨_,lift hx ha⟩
  by_cases hc : t critical = none
  · obtain ⟨a,ha⟩ := ready critical hc
    apply AliceWinsFrom.alice t ready critical a ha
    apply safe_continuations e new (update t critical (some a))
    · rw [update_of_ne (blank_at hc).2.symm]; exact tv
    · intro y b hy
      have yc : y ≠ critical := by
        rintro rfl
        cases (hc.symm.trans (old y b hy))
      rw [update_of_ne yc]
      exact old y b hy
    · exact proper_update good ha
    · intro x hx sx xv
      apply safe x sx xv
      rintro rfl
      simp at hx
  · apply safe_continuations e new t tv old good
    intro x hx sx xv
    apply safe x sx xv
    rintro rfl
    exact hc hx

end ColorProtection
#print axioms ColorProtection.fresh_of_one_exception
