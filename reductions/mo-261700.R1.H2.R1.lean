import OMAReductions.R_mo_261700_R1

/-!
# Outer polygonal approximation and invisible pairs

A point of a segment outside a decreasing intersection is outside some
approximant, and stays outside every subsequent approximant. Restricting the
endpoints to the limiting region therefore produces an increasing exhaustion
of its invisible pairs. This separates a rational polygon estimate from an
outer approximation theorem involving only sets and boundary lengths.
The exterior analytic approximation in M. Baur, *Exact Weyl formula for
rectifiable Jordan domains*, Lemma 7.1 (arXiv:2612.01944), supplies a
classical route to the geometric approximation step.
-/

open Set Filter MeasureTheory Topology OMA.S_mo_261700

namespace OMA.R_mo_261700_R1_H2_R1

private lemma finite_pairs {S : Set Plane} (hc : IsCompact S) :
    (volume.prod volume) (invisiblePairs S) ≠ ⊤ := by
  apply ne_top_of_le_ne_top ((hc.prod hc).measure_lt_top (μ := volume.prod volume)).ne
  exact measure_mono (fun _ h => ⟨h.1, h.2.1⟩)

/-- Along decreasing compact outer approximations, the full mass of invisible
pairs converges. A pair with endpoints in the limit and a witness outside
the limit is eventually invisible. The mass of pairs with an endpoint still
outside the limit tends to zero. -/
theorem tendsto_invisiblePairs_of_antitone {P : ℕ → Set Plane} {S : Set Plane}
    (hcompact : ∀ k, IsCompact (P k)) (hanti : Antitone P) (hinter : (⋂ k, P k) = S) :
    Tendsto (fun k => (volume.prod volume) (invisiblePairs (P k))) atTop
      (𝓝 ((volume.prod volume) (invisiblePairs S))) := by
  have hsub (k : ℕ) : S ⊆ P k := by
    rw [← hinter]
    exact iInter_subset _ k
  let B (k : ℕ) : Set (Plane × Plane) := (S ×ˢ S) ∩ invisiblePairs (P k)
  have hmono : Monotone B := by
    intro m n hmn p hp
    obtain ⟨hxy, _, _, t, ht, hnot⟩ := hp
    exact ⟨hxy, hsub n hxy.1, hsub n hxy.2, t, ht, fun h => hnot (hanti hmn h)⟩
  have hexhaust : (⋃ k, B k) = invisiblePairs S := by
    ext p
    constructor
    · intro hp
      obtain ⟨k, hxy, _, _, t, ht, hnot⟩ := mem_iUnion.mp hp
      exact ⟨hxy.1, hxy.2, t, ht, fun h => hnot (hsub k h)⟩
    · rintro ⟨hx, hy, t, ht, hnot⟩
      rw [← hinter, mem_iInter] at hnot
      obtain ⟨k, hk⟩ := Classical.not_forall.mp hnot
      exact mem_iUnion.mpr ⟨k, ⟨hx, hy⟩, hsub k hx, hsub k hy, t, ht, hk⟩
  have hvol := tendsto_measure_iUnion_atTop (μ := volume.prod volume) hmono
  rw [hexhaust] at hvol
  let D (k : ℕ) : Set (Plane × Plane) := ((P k) ×ˢ (P k)) \ (S ×ˢ S)
  have hclosed : IsClosed S := by
    rw [← hinter]
    exact isClosed_iInter (fun k => (hcompact k).isClosed)
  have hDmeas (k : ℕ) : MeasurableSet (D k) :=
    ((hcompact k).prod (hcompact k)).measurableSet.diff (hclosed.prod hclosed).measurableSet
  have hDanti : Antitone D := by
    intro i j hij p hp
    exact ⟨⟨hanti hij hp.1.1, hanti hij hp.1.2⟩, hp.2⟩
  have hDinter : (⋂ k, D k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h := mem_iInter.mp hp
    apply (h 0).2
    rw [← hinter]
    exact ⟨mem_iInter.mpr fun k => (h k).1.1, mem_iInter.mpr fun k => (h k).1.2⟩
  have hD := tendsto_measure_iInter_atTop (μ := volume.prod volume)
    (fun k => (hDmeas k).nullMeasurableSet) hDanti
    ⟨0, ne_top_of_le_ne_top (((hcompact 0).prod (hcompact 0)).measure_lt_top
      (μ := volume.prod volume)).ne (measure_mono sdiff_subset)⟩
  rw [hDinter, measure_empty] at hD
  have hub (k : ℕ) : invisiblePairs (P k) ⊆ invisiblePairs S ∪ D k := by
    rintro p ⟨hx, hy, t, ht, hnot⟩
    by_cases hp : p ∈ S ×ˢ S
    · exact Or.inl ⟨hp.1, hp.2, t, ht, fun h => hnot (hsub k h)⟩
    · exact Or.inr ⟨⟨hx, hy⟩, hp⟩
  have htop := (tendsto_const_nhds (x := (volume.prod volume) (invisiblePairs S))).add hD
  rw [add_zero] at htop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hvol htop
    (fun k => measure_mono (inter_subset_right (s := S ×ˢ S)))
    (fun k => (measure_mono (hub k)).trans (measure_union_le _ _))

/-- The invisible-pair inequality on rational polygons. -/
def H1 : Prop := ∀ (P : Set Plane) (δ : Loop), IsJordanRegion P δ → (∃ (n : ℕ) (u v : Fin n → Fin 2 → ℚ),
      frontier P = ⋃ i, segment ℝ
        (WithLp.toLp 2 fun j => (u i j : ℝ)) (WithLp.toLp 2 fun j => (v i j : ℝ))) →
    16 * Real.pi * ((volume.prod volume) (invisiblePairs P)).toReal ≤
      perimeter δ ^ 2 * (volume P).toReal

/-- Nested rational outer polygons with convergence of their perimeters. -/
def H2 : Prop := ∀ (S : Set Plane) (γ : Loop), IsJordanRegion S γ →
  ∃ (P : ℕ → Set Plane) (δ : ℕ → Loop),
    (∀ k, IsJordanRegion (P k) (δ k) ∧ (∃ (n : ℕ) (u v : Fin n → Fin 2 → ℚ),
      frontier (P k) = ⋃ i, segment ℝ
        (WithLp.toLp 2 fun j => (u i j : ℝ)) (WithLp.toLp 2 fun j => (v i j : ℝ)))) ∧
    Antitone P ∧ (⋂ k, P k) = S ∧
    Tendsto (fun k => perimeter (δ k)) atTop (𝓝 (perimeter γ))

theorem main : H1 → H2 → OMA.R_mo_261700_R1.H2 := by
  intro poly approx S γ hS
  obtain ⟨P, δ, hs, hanti, hinter, hper⟩ := approx S γ hS
  have hInv := (ENNReal.continuousAt_toReal (finite_pairs hS.1)).tendsto.comp
    (tendsto_invisiblePairs_of_antitone (fun k => (hs k).1.1) hanti hinter)
  have hvolP := tendsto_measure_iInter_atTop (μ := volume)
    (fun k => (hs k).1.1.measurableSet.nullMeasurableSet) hanti
    ⟨0, (hs 0).1.1.measure_lt_top.ne⟩
  rw [hinter] at hvolP
  have hP := (ENNReal.continuousAt_toReal hS.1.measure_lt_top.ne).tendsto.comp hvolP
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := 16 * Real.pi)).mul hInv)
    ((hper.pow 2).mul hP) (Eventually.of_forall fun k => poly _ _ (hs k).1 (hs k).2)

end OMA.R_mo_261700_R1_H2_R1
