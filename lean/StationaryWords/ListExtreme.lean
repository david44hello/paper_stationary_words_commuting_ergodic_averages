-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
public import StationaryWords.ListEmbedding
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

private lemma values_convex_comb {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (θ₁ θ₂ θ : ProbabilityMeasure X) {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (hθ : (θ : Measure X) = a • (θ₁ : Measure X) + b • (θ₂ : Measure X)) :
    values θ = a.toReal • values θ₁ + b.toReal • values θ₂ := by
  ext f
  simp only [values, Pi.add_apply, Pi.smul_apply]
  rw [hθ]
  have h1 : Integrable (fun x => f x) (θ₁ : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => f x) (θ₂ : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure (h1.smul_measure ha) (h2.smul_measure hb),
    integral_smul_measure, integral_smul_measure]

private lemma joining_of_convex_comb {ν : Law} {R : Y → Y} (hR : Continuous R)
    {μ : ProbabilityMeasure Y} {θ : ProbabilityMeasure (Word × Y)} (hθ : Joining ν R μ θ)
    (he : Ergodic R (μ : Measure Y)) (hs : Ergodic S (ν : Measure Word))
    {ν₁ ν₂ : Measure (Word × Y)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hinv₁ : MeasurePreserving (joint R) ν₁ ν₁) (hinv₂ : MeasurePreserving (joint R) ν₂ ν₂)
    {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : (θ : Measure (Word × Y)) = a • ν₁ + b • ν₂) :
    Joining ν R μ ⟨ν₁, inferInstance⟩ := by
  have hj_meas : Measurable (joint R) := (continuous_S.prodMap hR).measurable
  refine ⟨hinv₁, ?_, ?_⟩
  · refine ⟨measurable_fst, ?_⟩
    change Measure.map Prod.fst ν₁ = (ν : Measure Word)
    have hm_θ : Measure.map Prod.fst (θ : Measure (Word × Y)) = (ν : Measure Word) := hθ.2.1.map_eq
    have hmp₁ : MeasurePreserving S (Measure.map Prod.fst ν₁) (Measure.map Prod.fst ν₁) := by
      refine ⟨continuous_S.measurable, ?_⟩
      rw [Measure.map_map continuous_S.measurable measurable_fst]
      have hcomm : S ∘ Prod.fst = Prod.fst ∘ joint R := rfl
      rw [hcomm, ← Measure.map_map measurable_fst hj_meas, hinv₁.map_eq]
    have hac₁ : Measure.map Prod.fst ν₁ ≪ (ν : Measure Word) := by
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [← hm_θ, hcomb] at h0
      rw [Measure.map_apply measurable_fst hs, Measure.add_apply, Measure.smul_apply,
        Measure.smul_apply] at h0
      have h0' : a • ν₁ (Prod.fst ⁻¹' s) = 0 :=
        nonpos_iff_eq_zero.mp ((le_add_right le_rfl).trans h0.le)
      rw [Measure.map_apply measurable_fst hs]
      rcases mul_eq_zero.mp h0' with h | h
      · exact (ha.ne' h).elim
      · exact h
    have huniv₁ : (Measure.map Prod.fst ν₁) univ = (ν : Measure Word) univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
        measure_univ, measure_univ]
    haveI : IsFiniteMeasure (Measure.map Prod.fst ν₁) :=
      ⟨by rw [huniv₁]; exact measure_lt_top _ _⟩
    exact hs.eq_of_absolutelyContinuous_measure_univ_eq hmp₁ hac₁ huniv₁
  · refine ⟨measurable_snd, ?_⟩
    change Measure.map Prod.snd ν₁ = (μ : Measure Y)
    have hm_θ : Measure.map Prod.snd (θ : Measure (Word × Y)) = (μ : Measure Y) := hθ.2.2.map_eq
    have hmp₁ : MeasurePreserving R (Measure.map Prod.snd ν₁) (Measure.map Prod.snd ν₁) := by
      refine ⟨hR.measurable, ?_⟩
      rw [Measure.map_map hR.measurable measurable_snd]
      have hcomm : R ∘ Prod.snd = Prod.snd ∘ joint R := rfl
      rw [hcomm, ← Measure.map_map measurable_snd hj_meas, hinv₁.map_eq]
    have hac₁ : Measure.map Prod.snd ν₁ ≪ (μ : Measure Y) := by
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [← hm_θ, hcomb] at h0
      rw [Measure.map_apply measurable_snd hs, Measure.add_apply, Measure.smul_apply,
        Measure.smul_apply] at h0
      have h0' : a • ν₁ (Prod.snd ⁻¹' s) = 0 :=
        nonpos_iff_eq_zero.mp ((le_add_right le_rfl).trans h0.le)
      rw [Measure.map_apply measurable_snd hs]
      rcases mul_eq_zero.mp h0' with h | h
      · exact (ha.ne' h).elim
      · exact h
    have huniv₁ : (Measure.map Prod.snd ν₁) univ = (μ : Measure Y) univ := by
      rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        measure_univ, measure_univ]
    haveI : IsFiniteMeasure (Measure.map Prod.snd ν₁) :=
      ⟨by rw [huniv₁]; exact measure_lt_top _ _⟩
    exact he.eq_of_absolutelyContinuous_measure_univ_eq hmp₁ hac₁ huniv₁

theorem extreme_joinings {ν : Law} {R : Y → Y} (hR : Continuous R)
    {μ : ProbabilityMeasure Y} (he : Ergodic R (μ : Measure Y))
    (hs : Ergodic S (ν : Measure Word)) :
    Set.extremePoints ℝ (values '' joinings ν R μ) ⊆ values '' ergodicJoinings ν R μ := by
  intro v hv
  have hv_mem : v ∈ values '' joinings ν R μ := hv.1
  rcases hv_mem with ⟨θ, hθ, rfl⟩
  refine ⟨θ, ⟨hθ, ?_⟩, rfl⟩
  rw [Ergodic.iff_mem_extremePoints, mem_extremePoints_iff_left]
  refine ⟨⟨hθ.1, inferInstance⟩, ?_⟩
  rintro ν₁ ⟨hinv₁, hprob₁⟩ ν₂ ⟨hinv₂, hprob₂⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  have hcomb' : (θ : Measure (Word × Y)) = a • ν₁ + b • ν₂ := hcomb.symm
  have ha_top : a ≠ ∞ := by
    intro h
    rw [h, top_add] at hab
    exact ENNReal.top_ne_one hab
  have hb_top : b ≠ ∞ := by
    intro h
    rw [h, add_top] at hab
    exact ENNReal.top_ne_one hab
  let θ₁ : ProbabilityMeasure (Word × Y) := ⟨ν₁, hprob₁⟩
  let θ₂ : ProbabilityMeasure (Word × Y) := ⟨ν₂, hprob₂⟩
  have hj₁ : θ₁ ∈ joinings ν R μ :=
    joining_of_convex_comb hR hθ he hs hinv₁ hinv₂ ha hb hab hcomb'
  have hj₂ : θ₂ ∈ joinings ν R μ := by
    have hcomb'' : (θ : Measure (Word × Y)) = b • ν₂ + a • ν₁ := by rw [add_comm]; exact hcomb'
    have hab' : b + a = 1 := by rw [add_comm]; exact hab
    exact joining_of_convex_comb hR hθ he hs hinv₂ hinv₁ hb ha hab' hcomb''
  have hval : values θ ∈ openSegment ℝ (values θ₁) (values θ₂) := by
    refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha.ne' ha_top,
      ENNReal.toReal_pos hb.ne' hb_top, ?_, ?_⟩
    · rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
    · exact (values_convex_comb θ₁ θ₂ θ ha_top hb_top hcomb').symm
  rw [mem_extremePoints_iff_left] at hv
  have heq_val : values θ₁ = values θ :=
    hv.2 (values θ₁) ⟨θ₁, hj₁, rfl⟩ (values θ₂) ⟨θ₂, hj₂, rfl⟩ hval
  have heq_θ : θ₁ = θ := embedded_values.injective heq_val
  exact congr_arg Subtype.val heq_θ

end StationaryWords.Shift.Lists
