-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

private lemma orbit_integral_invariant {T : X → X} (hT : Continuous T) {x : X}
    {μ : ProbabilityMeasure X} (h : MapClusterPt μ atTop (orbit T x))
    (g : X →ᵇ ℝ) (hgc : HasCompactSupport (g : X → ℝ)) :
    (∫ z, g (T z) ∂(μ : Measure X)) = ∫ z, g z ∂(μ : Measure X) := by
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT h (g := g) ?_
  refine tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder
    T (T x) g ?_
  apply g.isBounded_range.subset
  rintro _ ⟨k, rfl⟩
  exact ⟨T^[k] (T x), rfl⟩

theorem orbit_invariant {T : X → X} (hT : Continuous T) {x : X}
    {μ : ProbabilityMeasure X} (h : MapClusterPt μ atTop (orbit T x)) :
    MeasurePreserving T μ μ := by
  refine ⟨hT.measurable, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  have hg : Continuous (g : X → ℝ) := g.continuous
  rw [integral_map hT.aemeasurable hg.aestronglyMeasurable]
  have hgc : HasCompactSupport (g : X → ℝ) := by
    change IsCompact (closure (Function.support (g : X → ℝ)))
    exact isClosed_closure.isCompact
  first
  | exact orbit_integral_invariant hT h g.toBoundedContinuousFunction hgc
  | obtain ⟨C, hC⟩ := (isCompact_range hg).isBounded.exists_norm_le
    let b : X →ᵇ ℝ := ⟨⟨g, hg⟩, ⟨C + C, by
      intro a b
      exact (dist_le_norm_add_norm (g a) (g b)).trans
        (add_le_add (hC _ ⟨a, rfl⟩) (hC _ ⟨b, rfl⟩))⟩⟩
    exact orbit_integral_invariant hT h b hgc

theorem orbit_map {T : X → X} {U : Y → Y} {f : X → Y}
    (hf : Continuous f) (hc : Function.Semiconj f T U) (x : X) (n : ℕ) :
    (orbit T x n).map f = orbit U (f x) n := by
  have hiter (k : ℕ) : f (T^[k] (T x)) = U^[k] (U (f x)) :=
    (hc.iterate_right k (T x)).trans (congrArg (U^[k]) (hc x))
  suffices hm : Measure.map f (empiricalMeasure T (T x) n) =
      empiricalMeasure U (U (f x)) n by
    apply Subtype.ext
    first
    | exact hm
    | simpa [ProbabilityMeasure.map, orbit, hf.measurable,
        hf.measurable.aemeasurable] using hm
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  have hg : Continuous (g : Y → ℝ) := g.continuous
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
  simp only [integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage, birkhoffSum, Function.comp_apply, hiter]

end StationaryWords.Shift
