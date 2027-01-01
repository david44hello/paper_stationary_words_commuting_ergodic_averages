-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.NoiseCorrelationsProof
public import StationaryWords.NoiseErgodicityProof
public import StationaryWords.NoiseCancellationProof
public import StationaryWords.NoiseLawsProof
public import StationaryWords.WeightedStrongLawProof
public import StationaryWords.NoiseEntropyProof
public import StationaryWords.TypicalNamesProof
public import StationaryWords.EntropyUpperProof
public import StationaryWords.CriticalEntropy
public import StationaryWords.NoiseGenericityProof
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.DistanceProof
open Set MeasureTheory Filter Topology

universe u

theorem entropy_reduction {μ : WalkLaw}
    (hp : CriticalPath 2 μ) (hw : CriticalWeight (sceneryLaw μ))
    : claimGenericEntropy := by
  have hz := critical_entropy hp hw
  have hs : Stationary (sceneryLaw μ) := ⟨hw.1, hw.2.1.toMeasurePreserving⟩
  obtain ⟨w, hgen, hext⟩ := hw.2.2.1
  obtain ⟨σ, hσ, _⟩ := proveNoiseLaws _ hs
  have hu := proveEntropyUpper _ hs hz (proveTypicalNames _ hw.1 hw.2.1)
  refine ⟨μ, hp, hw, genericEntropy_of_transfer (w := w) hu ?_⟩
  exact transfer_of_components (proveNoiseGenericity _ w σ hs hgen hσ)
    (proveNoiseErgodicity _ σ hw.1 hw.2.1 hσ) (proveNoiseEntropy _ σ hs hz hσ)
    (proveNoiseCancellation μ σ hp hw hσ)
    (proveNoiseCorrelations proveWeightedStrongLaw _ w hw.1 hext)

/-- The sign-noise construction realizes the correlation and entropy
requirements for the same input word. -/
theorem reduction {μ : WalkLaw}
    (hp : CriticalPath 2 μ) (hw : CriticalWeight (sceneryLaw μ))
    (hj : JumpGroup.{u,0}) (hj₀ : JumpGroup.{0,0}) : claimWeightDistance.{u} :=
  assemble_from_targets hp hw (critical_entropy hp hw) hj hj₀ proveTypicalNames proveEntropyUpper proveNoiseLaws proveNoiseGenericity proveNoiseErgodicity
    proveNoiseEntropy proveNoiseCancellation proveNoiseCorrelations proveWeightedStrongLaw

theorem generic_entropy_of_weight (h : claimCriticalWeight) : claimGenericEntropy := by
  obtain ⟨μ,hp,hw⟩ := h
  exact entropy_reduction hp hw

theorem weight_distance_of_weight_jumps (h : claimCriticalWeight)
    (hj : JumpGroup.{u,0}) (hj₀ : JumpGroup.{0,0}) : claimWeightDistance.{u} := by
  obtain ⟨μ,hp,hw⟩ := h
  exact reduction hp hw hj hj₀

end StationaryWords.Walks.DistanceProof
