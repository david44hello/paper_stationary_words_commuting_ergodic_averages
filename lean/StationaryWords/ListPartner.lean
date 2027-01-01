-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.Generic
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Lists
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
theorem partner_generic {R : Y → Y} (hR : Continuous R) {ν : Law} {μ : ProbabilityMeasure Y}
    {θ : ProbabilityMeasure (Word × Y)} (hj : Joining ν R μ θ)
    (he : Ergodic (joint R) θ) {G : Set Word} (hg : MeasurableSet G)
    (hu : ∀ᵐ x ∂(ν : Measure Word), x ∈ G) :
    ∀ᵐ y ∂(μ : Measure Y), ∃ z ∈ G, Tendsto (orbit (joint R) (z,y)) atTop (𝓝 θ) := by
  have hfst : ∀ᵐ p ∂(θ : Measure (Word × Y)), p.1 ∈ G := by
    rw [ae_iff] at hu ⊢
    change (ν : Measure Word) Gᶜ = 0 at hu
    rw [← hj.2.1.map_eq, Measure.map_apply measurable_fst hg.compl] at hu
    exact hu
  have hgood : ∀ᵐ p ∂(θ : Measure (Word × Y)),
      p.1 ∈ G ∧ Tendsto (orbit (joint R) p) atTop (𝓝 θ) :=
    hfst.and (ae_orbit_generic (μ := θ) he)
  rw [ae_iff] at hgood ⊢
  by_contra h
  have hlt := lt_of_eq_of_lt hgood (pos_iff_ne_zero.mpr h)
  obtain ⟨U, hsub, hU, hsmall⟩ := Set.exists_isOpen_lt_of_lt _ _ hlt
  have hm : MeasurableSet (Prod.snd '' Uᶜ)ᶜ :=
    (hU.isClosed_compl.isCompact.image continuous_snd).measurableSet.compl
  refine (not_le_of_gt hsmall) ?_
  calc
    _ ≤ (μ : Measure Y) (Prod.snd '' Uᶜ)ᶜ := by
      apply measure_mono
      rintro y hy ⟨p, hp, rfl⟩
      have hgp : p.1 ∈ G ∧ Tendsto (orbit (joint R) p) atTop (𝓝 θ) := by
        by_contra hbad
        exact hp (hsub hbad)
      exact hy ⟨p.1, hgp.1, hgp.2⟩
    _ = (θ : Measure (Word × Y)) (Prod.snd ⁻¹' (Prod.snd '' Uᶜ)ᶜ) := by
      rw [← hj.2.2.map_eq, Measure.map_apply measurable_snd hm]
    _ ≤ (θ : Measure (Word × Y)) U := by
      apply measure_mono
      intro p hp
      by_contra hmem
      exact hp ⟨p, hmem, rfl⟩

end StationaryWords.Shift.Lists
