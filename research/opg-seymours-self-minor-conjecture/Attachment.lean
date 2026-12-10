import OMAStatements.S_opg_seymours_self_minor_conjecture

/-! Extending a self-minor across an arbitrary graph attachment. -/
namespace MathArchive.SeymourAttachment
open OMA.S_opg_seymours_self_minor_conjecture

variable {V W : Type*} (G : SimpleGraph V) (K : SimpleGraph (V ⊕ W))

def extend (B : V → Set V) : V ⊕ W → Set (V ⊕ W)
  | .inl v => Sum.inl '' B v
  | .inr w => {Sum.inr w}

theorem lift_model (B : V → Set V) (hB : IsSelfMinorModel G B)
    (inside : ∀ u v, K.Adj (.inl u) (.inl v) ↔ G.Adj u v)
    (ports : ∀ v w, K.Adj (.inl v) (.inr w) →
      ∃ x ∈ B v, K.Adj (.inl x) (.inr w)) :
    IsSelfMinorModel K (extend (W := W) B) := by
  obtain ⟨conn, sep, edge⟩ := hB
  refine ⟨?_, ?_, ?_⟩
  · intro t
    cases t with
    | inr w =>
      change (K.induce {Sum.inr w}).Connected
      apply SimpleGraph.Connected.of_subsingleton
    | inl v =>
      let f : G.induce (B v) →g K.induce (extend B (.inl v)) :=
        { toFun := fun x => ⟨Sum.inl x.val, x.val, x.property, rfl⟩
          map_rel' := fun {x y} h => (inside x.val y.val).mpr h }
      apply (conn v).map f
      rintro ⟨z, x, hx, rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
        have eq := Sum.inl.inj h
        subst y
        exact Set.disjoint_left.mp (sep (fun e => hab (congrArg Sum.inl e))) hx hy
      | inr w =>
        rintro _ ⟨x,_,rfl⟩ h
        simpa [extend] using h
    | inr w =>
      cases b with
      | inl v =>
        rintro _ h ⟨x,_,rfl⟩
        simpa [extend] using h
      | inr z =>
        intro x hx hy
        exact hab ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy))
  · intro a b h
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        obtain ⟨x,hx,y,hy,hxy⟩ := edge u v ((inside u v).mp h)
        exact ⟨.inl x, ⟨x,hx,rfl⟩, .inl y, ⟨y,hy,rfl⟩, (inside x y).mpr hxy⟩
      | inr w =>
        obtain ⟨x,hx,hxw⟩ := ports u w h
        exact ⟨.inl x, ⟨x,hx,rfl⟩, .inr w, rfl, hxw⟩
    | inr w =>
      cases b with
      | inl v =>
        obtain ⟨x,hx,hxw⟩ := ports v w h.symm
        exact ⟨.inr w, rfl, .inl x, ⟨x,hx,rfl⟩, hxw.symm⟩
      | inr z => exact ⟨.inr w, rfl, .inr z, rfl, h⟩

/-- The port condition is also necessary for this specified extension. -/
theorem lift_model_iff (B : V → Set V) (hB : IsSelfMinorModel G B)
    (inside : ∀ u v, K.Adj (.inl u) (.inl v) ↔ G.Adj u v) :
    IsSelfMinorModel K (extend (W := W) B) ↔
      ∀ v w, K.Adj (.inl v) (.inr w) → ∃ x ∈ B v, K.Adj (.inl x) (.inr w) := by
  constructor
  · intro h v w hedge
    obtain ⟨_,⟨x,hx,rfl⟩,y,hy,hxy⟩ := h.2.2 (.inl v) (.inr w) hedge
    have ey : y = Sum.inr w := hy
    exact ⟨x,hx,ey ▸ hxy⟩
  · exact lift_model G K B hB inside

theorem lift_proper (B : V → Set V) (hB : IsProperModel G B)
    (inside : ∀ u v, K.Adj (.inl u) (.inl v) ↔ G.Adj u v) :
    IsProperModel K (extend (W := W) B) := by
  rcases hB with ⟨x,hx⟩ | ⟨v,x,hx,y,hy,hne⟩ | ⟨u,v,x,y,huv,hn,hx,hy,hxy⟩
  · left
    refine ⟨.inl x, ?_⟩
    rintro (v|w)
    · rintro ⟨y,hy,h⟩
      exact hx v (Sum.inl.inj h ▸ hy)
    · simp [extend]
  · right; left
    exact ⟨.inl v,.inl x,⟨x,hx,rfl⟩,.inl y,⟨y,hy,rfl⟩,fun h => hne (Sum.inl.inj h)⟩
  · right; right
    exact ⟨.inl u,.inl v,.inl x,.inl y,fun h => huv (Sum.inl.inj h),
      fun h => hn ((inside u v).mp h),⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,(inside x y).mpr hxy⟩

theorem anchored_attachment (B : V → Set V) (hB : IsSelfMinorModel G B)
    (hp : IsProperModel G B)
    (inside : ∀ u v, K.Adj (.inl u) (.inl v) ↔ G.Adj u v)
    (anchored : ∀ v w, K.Adj (.inl v) (.inr w) → v ∈ B v) :
    IsSelfMinorModel K (extend (W := W) B) ∧ IsProperModel K (extend B) :=
  ⟨lift_model G K B hB inside (fun v w h => ⟨v, anchored v w h, h⟩),
   lift_proper G K B hp inside⟩

end MathArchive.SeymourAttachment
