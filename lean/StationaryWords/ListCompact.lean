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

section

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

private def pushProb (f : X → Z) (hf : Measurable f)
    (θ : ProbabilityMeasure X) : ProbabilityMeasure Z :=
  ⟨(θ : Measure X).map f, ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

private lemma preserving_iff_pushProb (f : X → Z) (hf : Measurable f)
    (θ : ProbabilityMeasure X) (η : ProbabilityMeasure Z) :
    MeasurePreserving f (θ : Measure X) (η : Measure Z) ↔
      pushProb f hf θ = η := by
  constructor
  · intro h
    apply Subtype.ext
    exact h.map_eq
  · intro h
    refine ⟨hf, ?_⟩
    exact congrArg (fun ρ : ProbabilityMeasure Z => (ρ : Measure Z)) h

variable [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [BorelSpace X]

private lemma continuous_testIntegral (f : C(X, ℝ)) :
    Continuous (fun θ : ProbabilityMeasure X => ∫ x, f x ∂(θ : Measure X)) := by
  let g : X →ᵇ ℝ := ⟨f, Metric.isBounded_range_iff.mp (isCompact_range f.continuous).isBounded⟩
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  have ht : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X) (𝓝 θ) (𝓝 θ) :=
    tendsto_id
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) g

private lemma continuous_values :
    Continuous (values (X := X)) := by
  exact continuous_pi fun f => continuous_testIntegral f

variable [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  [SecondCountableTopology Z] [BorelSpace Z]

private lemma continuous_pushProb {f : X → Z} (hf : Continuous f) :
    Continuous (pushProb f hf.measurable) := by
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  change Tendsto (pushProb f hf.measurable) (𝓝 θ)
    (𝓝 (pushProb f hf.measurable θ))
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
  have hi (ρ : ProbabilityMeasure X) :
      (∫ z, g z ∂(pushProb f hf.measurable ρ : Measure Z)) =
        ∫ x, g (f x) ∂(ρ : Measure X) := by
    change (∫ z, g z ∂((ρ : Measure X).map f)) =
      ∫ x, g (f x) ∂(ρ : Measure X)
    exact integral_map hf.measurable.aemeasurable
      g.continuous.aestronglyMeasurable
  simp only [hi]
  exact (continuous_testIntegral
    (⟨fun x => g (f x), g.continuous.comp hf⟩ : C(X, ℝ))).continuousAt

end

variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma isClosed_joinings {ν : Law} {R : Y → Y} (hR : Continuous R)
    (μ : ProbabilityMeasure Y) : IsClosed (joinings ν R μ) := by
  have hJ : Continuous (joint R) :=
    (continuous_S.comp continuous_fst).prodMk (hR.comp continuous_snd)
  have h₁ : Continuous (Prod.fst : Word × Y → Word) := continuous_fst
  have h₂ : Continuous (Prod.snd : Word × Y → Y) := continuous_snd
  have heq : joinings ν R μ =
      {θ : ProbabilityMeasure (Word × Y) | pushProb (joint R) hJ.measurable θ = θ} ∩
      ({θ : ProbabilityMeasure (Word × Y) | pushProb Prod.fst h₁.measurable θ = ν} ∩
       {θ : ProbabilityMeasure (Word × Y) | pushProb Prod.snd h₂.measurable θ = μ}) := by
    ext θ
    exact and_congr (preserving_iff_pushProb (joint R) hJ.measurable θ θ)
      (and_congr (preserving_iff_pushProb Prod.fst h₁.measurable θ ν)
        (preserving_iff_pushProb Prod.snd h₂.measurable θ μ))
  rw [heq]
  exact (isClosed_eq (continuous_pushProb hJ) continuous_id).inter
    ((isClosed_eq (continuous_pushProb h₁) continuous_const).inter
      (isClosed_eq (continuous_pushProb h₂) continuous_const))

theorem compact_joinings {ν : Law} {R : Y → Y} (hR : Continuous R)
    (μ : ProbabilityMeasure Y) : IsCompact (values '' joinings ν R μ) := by
  haveI : CompactSpace (ProbabilityMeasure (Word × Y)) := by
    first
    | infer_instance
    | letI := TopologicalSpace.metrizableSpaceMetric Word
      infer_instance
  exact (isClosed_joinings (ν := ν) hR μ).isCompact.image continuous_values

end StationaryWords.Shift.Lists
