-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TileStep
public import StationaryWords.Uniform
public import StationaryWords.Correlation
public import StationaryWords.Markers
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem initial_cuts (x : Word) : TileCuts 1 (fun _ => Set.univ) x (fun _ => true) ∧
    TileSymmetric 1 (fun _ => Set.univ) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ 2 → ((Set.univ : Set (Fin d → Bool))).Nonempty) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨⟨⟨0, by decide⟩, rfl⟩, Or.inr (Or.inl ?_)⟩
    refine ⟨Set.mem_univ _, rfl, ?_⟩
    funext i
    exact Fin.elim0 i
  · intro d _ _ v _
    exact Set.mem_univ _
  · intro d _ _
    exact ⟨fun _ => false, Set.mem_univ _⟩

end StationaryWords.Shift
