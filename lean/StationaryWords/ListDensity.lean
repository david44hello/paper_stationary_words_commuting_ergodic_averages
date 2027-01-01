-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ListCompact
public import StationaryWords.ListEmbedding
public import StationaryWords.ListConvex
public import StationaryWords.ListAverage
public import StationaryWords.ListExtreme
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace Lists
variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem singleton_average {E : Set (ProbabilityMeasure (Word × Y))} :
    E ⊆ uniformAverages E := by
  intro θ hθ
  refine ⟨1,one_pos,fun _ => θ,fun _ => hθ,?_⟩
  intro f
  simp

/-- Equal weights suffice. Repetition gives midpoint convexity, so after
closure we can apply Krein–Milman in the space of continuous test integrals. -/
theorem lists_dense {ν : Law} {R : Y → Y} (hR : Continuous R)
    {μ : ProbabilityMeasure Y} (he : Ergodic R (μ : Measure Y))
    (hs : Ergodic S (ν : Measure Word)) :
    joinings ν R μ ⊆ closure (uniformAverages (ergodicJoinings ν R μ)) := by
  let E := ergodicJoinings ν R μ
  let J := values '' joinings ν R μ
  have hcomp : IsCompact J := compact_joinings hR μ
  have hconv : Convex ℝ J := convex_joinings hR μ
  have hext : J.extremePoints ℝ ⊆ closure (values '' uniformAverages E) :=
    (extreme_joinings hR he hs).trans ((image_mono singleton_average).trans subset_closure)
  have hall : J ⊆ closure (values '' uniformAverages E) := by
    rw [← closure_convexHull_extremePoints hcomp hconv]
    exact closure_minimal (convexHull_min hext (convex_uniform E)) isClosed_closure
  rw [embedded_values.closure_eq_preimage_closure_image]
  exact fun θ hθ => hall (mem_image_of_mem _ hθ)

end Lists

end StationaryWords.Shift
