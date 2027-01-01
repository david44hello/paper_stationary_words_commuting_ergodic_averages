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

private lemma tendsto_values_iff {α : Type} {l : Filter α}
    {m : α → ProbabilityMeasure (Word × Y)} {μ : ProbabilityMeasure (Word × Y)} :
    Tendsto (fun i => values (m i)) l (𝓝 (values μ)) ↔
      Tendsto m l (𝓝 μ) := by
  rw [tendsto_pi_nhds, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h f
    exact h f.toContinuousMap
  · intro h f
    let g : (Word × Y) →ᵇ ℝ :=
      ⟨f, Metric.isBounded_range_iff.mp (isCompact_range f.continuous).isBounded⟩
    exact h g

private lemma continuous_values :
    Continuous (values (X := Word × Y)) := by
  rw [continuous_iff_continuousAt]
  intro μ
  exact (tendsto_values_iff (m := id) (l := 𝓝 μ) (μ := μ)).mpr tendsto_id

private lemma injective_values :
    Function.Injective (values (X := Word × Y)) := by
  intro μ ν h
  have ht : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := by
    rw [← tendsto_values_iff, ← h]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem embedded_values :
    Topology.IsEmbedding (values (X := Word × Y)) := by
  exact ((continuous_values (Y := Y)).isClosedEmbedding
    (injective_values (Y := Y))).isEmbedding

end StationaryWords.Shift.Lists
