-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalWeight
public import StationaryWords.JumpGroup
@[expose] public section

noncomputable section
namespace StationaryWords.Walks
open Set MeasureTheory Filter Topology

universe u

/-- Theorem 4.6 from the scalar first moment of the cited theorem of
Goel. The two occurrences are universe instances, for the partner
system and for the sign shift. -/
theorem weight_distance (hj : Jumps.GoelJumps.{u}) (hj₀ : Jumps.GoelJumps.{0}) :
    claimWeightDistance.{u} :=
  distance_of_group (Jumps.jump_group hj) (Jumps.jump_group hj₀)

end StationaryWords.Walks
