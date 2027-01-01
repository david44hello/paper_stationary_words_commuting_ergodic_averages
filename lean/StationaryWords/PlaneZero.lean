-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PlaneTransfer
public import StationaryWords.PlaneL2
public import StationaryWords.PlaneLimit
public import StationaryWords.PlaneMix
public import StationaryWords.PlaneCorr
public import StationaryWords.PlaneOrbit
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
open ProbabilityTheory

variable {k q : ℕ} [NeZero q] {π : Measure Plane} {ρ : Measure (Increments k)}

/-- Condition on the path to compute the correlations, then identify
the almost sure limit on the cyclic extension from its second moment. -/
theorem signal_zero (hb : Words.Grids.IndicatorBirkhoff.{0}) (d : Fin k → ℤ)
    (hk : 1 ≤ k) (hp : CenteredMixing π) (hs : StationaryIncrements ρ)
    (hev : MeasurePreserving (evolve d) (envLaw ρ π) (envLaw ρ π)) :
    ∀ᵐ s ∂envLaw ρ π, Tendsto
      (mean fun n => if Allowed q n then signal d n s else 0) atTop (𝓝 0) := by
  have := hp.1
  have := hs.1
  have := env_prob (π:=π) (ρ:=ρ)
  have hc := signal_decay d (signal_iterate d) hev (plane_integral hk) (rawcorr_tendsto hp)
  have hT := (phase_preserving (q:=q)).prod hev
  have hL := mean_square (rot q d) hT (masked q) measurable_masked abs_masked (phase_decay d hc)
  apply zero_phase d (signal_iterate d)
  exact zero_of_mean_square _ (measurable_mean d hev.measurable)
    (fun _ z => mean_le_one _ (fun _ => abs_masked _ ) _) hL (masked_limit hb _ hT)

end StationaryWords.Fields.Planes
