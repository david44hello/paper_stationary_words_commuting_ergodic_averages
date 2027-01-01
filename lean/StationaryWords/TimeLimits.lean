-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.EveryJoining
public import StationaryWords.TimeDensity
public import StationaryWords.TimeLower
public import StationaryWords.TimeUpper
public import StationaryWords.SelfPaths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

/-- For a fixed word, the full characterization with the partner chosen
outside a single null set. -/
theorem all_time_limits {ν : Law} (hν : Stationary ν) (hu : UniqueInvariant ν)
    (hs : Ergodic S (ν : Measure Word))
    (hn : MeasurePreserving negateSigns (ν : Measure Word) (ν : Measure Word))
    {a : Word} (ha : a ∈ K ν) (hf : fits ν a) : AllTimeLimits ν a := by
  refine ⟨?_, self_paths hn hf⟩
  have hg : Tendsto (orbit S a) atTop (𝓝 ν) :=
    tendsto_nhds_of_unique_mapClusterPt fun _ hc =>
      hu _ (orbit_invariant continuous_S hc) (invariant_on_support hν ha hc)
  intro Y _ _ _ _ R μ hμ
  filter_upwards [Lists.time_lower hf R.continuous μ,
    ae_orbit_generic (μ := μ) hμ] with y hy hy'
  intro ρ
  exact ⟨time_upper R.continuous hg hy', fun hp =>
    hy ρ (Lists.stepped_dense R.continuous hμ hs hp)⟩

/-- Theorem 5.6, including the choices from Theorem 5.5. The observation,
its law, the distinguished point and the residual set are common to
the unstamped and time-stamped conclusions. -/
theorem time_limits : TimeLimits := by
  intro σ b g hm F₀ h₀ ε hε
  obtain ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,he,hg,hp,hfit⟩ :=
    support_fit σ b g hm F₀ h₀ ε hε
  obtain ⟨ρ,hρ,herg,hneg⟩ := Staging.name_with_symmetry hm hF
  have heq : ρ = ν := Subtype.ext (hρ.trans hn.symm)
  subst ρ
  obtain ⟨τ,hτ,_,hmix,_⟩ := odd_law hm hF
  have heq : τ = ν := Subtype.ext (hτ.trans hn.symm)
  subst τ
  obtain ⟨hw,hs,hd,ho,hzero⟩ := Lists.properties hν hmin hmix he hfit
  refine ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,he,hg,hp,Lists.residual ν,hw,hs,hd,ho,hzero,?_⟩
  intro a ha
  exact ⟨Lists.every_joining Lists.equal_pieces hν hu herg ha.1.1 ha.2,
    all_time_limits hν hu herg hneg ha.1.1 ha.2⟩

end StationaryWords.Shift
