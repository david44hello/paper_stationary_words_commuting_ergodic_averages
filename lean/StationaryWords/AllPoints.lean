-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TimeLimits
public import StationaryWords.OddConsequences
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

/-- One sign law realizes the failure of all-points return times,
every joining and joining path, and every admissible correlation path.
The word is chosen before the partner system. -/
theorem all_points_and_paths :
    ∃ ν : Law, Stationary ν ∧ Minimal ν ∧ UniqueInvariant ν ∧ WeakMixing ν ∧
      Walks.HasEntropy ν 0 ∧ UniformPoly (K ν) ∧
      Continuous observation ∧ TransitiveSquare ν ∧
      ∃ E : Set Word, E.Nonempty ∧ E ⊆ K ν ∧ closure E = K ν ∧ IsGδ E ∧
        (ν : Measure Word) E = 0 ∧
        ∀ a ∈ E, AllJoinings ν a ∧ AllTimeLimits ν a ∧
          ∀ᵐ z ∂(ν : Measure Word), z ∈ K ν ∧ Matches a z ∧
            ¬ ∃ c : ℝ, Tendsto (selfAverage a z) atTop (𝓝 c) := by
  obtain ⟨σ,b,g,h⟩ := exists_model
  obtain ⟨F,hF,_,ν,hn,hν,hm,hu,w,hw,_,_,E,he,hs,hd,hg,hnull,ha⟩ :=
    time_limits σ b g h _ (initial_sign _) 1 one_pos
  obtain ⟨ρ,hr,_,hmix,hent,_,_,hpoly⟩ := odd_consequences h hF
  have e : ρ = ν := Subtype.ext (hr.trans hn.symm)
  subst ρ
  have ht := (support_ergodic ν hν hmix hm hu ⟨w,hw⟩).2.2.2.2
  refine ⟨ν,hν,hm,hu,hmix,hent,hpoly hu,observation_continuous,ht,
    E,⟨w,he⟩,fun _ hx => (hs hx).1,hd,hg,hnull,?_⟩
  intro a hx
  refine ⟨(ha a hx).1,(ha a hx).2,?_⟩
  filter_upwards [(hs hx).2, exceptional_diverges (hs hx)] with z hz hz'
  exact ⟨hz'.1,hz,hz'.2⟩

end StationaryWords.Shift
