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

private def mixMeasure {X : Type*} [MeasurableSpace X]
    (θ₁ θ₂ : ProbabilityMeasure X) (a b : ℝ) : Measure X :=
  ENNReal.ofReal a • (θ₁ : Measure X) + ENNReal.ofReal b • (θ₂ : Measure X)

private lemma isProb_mixMeasure {X : Type*} [MeasurableSpace X]
    (θ₁ θ₂ : ProbabilityMeasure X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (mixMeasure θ₁ θ₂ a b) := by
  constructor
  simp only [mixMeasure, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private def mixProb {X : Type*} [MeasurableSpace X]
    (θ₁ θ₂ : ProbabilityMeasure X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ProbabilityMeasure X :=
  ⟨mixMeasure θ₁ θ₂ a b, isProb_mixMeasure θ₁ θ₂ ha hb hab⟩

@[simp]
private lemma coe_mixProb {X : Type*} [MeasurableSpace X]
    (θ₁ θ₂ : ProbabilityMeasure X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((mixProb θ₁ θ₂ ha hb hab : ProbabilityMeasure X) : Measure X) = mixMeasure θ₁ θ₂ a b :=
  rfl

private lemma mixMeasure_map_eq {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {T : X → Z} (hT : Measurable T)
    {θ₁ θ₂ : ProbabilityMeasure X} {η : Measure Z} [IsProbabilityMeasure η]
    (h₁ : MeasurePreserving T (θ₁ : Measure X) η)
    (h₂ : MeasurePreserving T (θ₂ : Measure X) η)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    MeasurePreserving T (mixMeasure θ₁ θ₂ a b) η := by
  refine ⟨hT, ?_⟩
  simp only [mixMeasure]
  rw [Measure.map_add _ _ hT, Measure.map_smul, Measure.map_smul, h₁.map_eq, h₂.map_eq,
    ← add_smul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_smul]
  all_goals exact hT.aemeasurable

private lemma mixMeasure_self_map {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T)
    {θ₁ θ₂ : ProbabilityMeasure X}
    (h₁ : MeasurePreserving T (θ₁ : Measure X) (θ₁ : Measure X))
    (h₂ : MeasurePreserving T (θ₂ : Measure X) (θ₂ : Measure X))
    (a b : ℝ) :
    MeasurePreserving T (mixMeasure θ₁ θ₂ a b) (mixMeasure θ₁ θ₂ a b) := by
  refine ⟨hT, ?_⟩
  simp only [mixMeasure]
  rw [Measure.map_add _ _ hT, Measure.map_smul, Measure.map_smul, h₁.map_eq, h₂.map_eq]
  all_goals exact hT.aemeasurable

private lemma values_mixProb {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (θ₁ θ₂ : ProbabilityMeasure X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    values (mixProb θ₁ θ₂ ha hb hab) = a • values θ₁ + b • values θ₂ := by
  ext f
  simp only [values, coe_mixProb, mixMeasure, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Integrable (fun x => f x) (ENNReal.ofReal a • (θ₁ : Measure X)) :=
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
      ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x => f x) (ENNReal.ofReal b • (θ₂ : Measure X)) :=
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
      ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  simp [smul_eq_mul]

theorem convex_joinings {ν : Law} {R : Y → Y} (hR : Continuous R)
    (μ : ProbabilityMeasure Y) : Convex ℝ (values '' joinings ν R μ) := by
  rintro _ ⟨θ₁, ⟨h₁j, h₁fst, h₁snd⟩, rfl⟩ _ ⟨θ₂, ⟨h₂j, h₂fst, h₂snd⟩, rfl⟩ a b ha hb hab
  have hmeas_joint : Measurable (joint R) := (continuous_S.prodMap hR).measurable
  refine ⟨mixProb θ₁ θ₂ ha hb hab, ?_, values_mixProb θ₁ θ₂ ha hb hab⟩
  refine ⟨?_, ?_, ?_⟩
  · exact mixMeasure_self_map hmeas_joint h₁j h₂j a b
  · exact mixMeasure_map_eq measurable_fst h₁fst h₂fst ha hb hab
  · exact mixMeasure_map_eq measurable_snd h₁snd h₂snd ha hb hab

end StationaryWords.Shift.Lists
