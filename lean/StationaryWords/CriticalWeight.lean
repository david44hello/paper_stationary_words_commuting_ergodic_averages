-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Critical
public import StationaryWords.SceneryPoly
public import StationaryWords.SceneryErgodic
public import StationaryWords.WeightMatch
public import StationaryWords.WeightReduction
@[expose] public section

noncomputable section
namespace StationaryWords.Walks
open Set MeasureTheory Filter Topology

/-- The scenery process of any walk with the bounds of Lemma 4.1
has an exceptional deterministic weight. -/
theorem critical_weight_of_path {μ : WalkLaw} (hp : CriticalPath 2 μ) :
    CriticalWeight (sceneryLaw μ) := by
  have := hp.1
  have he := scenery_ergodic hp
  exact ⟨inferInstance,he,weight_match hp he,Scenery.square_bound hp,
    fun _ ha => Scenery.polynomial hp he ha⟩

/-- Theorem 4.2. -/
theorem critical_weight : claimCriticalWeight := by
  obtain ⟨μ,hp⟩ := critical_path
  exact ⟨μ,hp,critical_weight_of_path hp⟩

/-- Theorem 4.3, including attainment in every residue class by the
same word at a fixed entropy. -/
theorem generic_entropy : claimGenericEntropy :=
  DistanceProof.generic_entropy_of_weight critical_weight

universe u

theorem distance_of_group (hj : JumpGroup.{u,0}) (hj₀ : JumpGroup.{0,0}) :
    claimWeightDistance.{u} :=
  DistanceProof.weight_distance_of_weight_jumps critical_weight hj hj₀

end StationaryWords.Walks
