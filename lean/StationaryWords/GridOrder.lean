-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridData
public import StationaryWords.Aligned
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
variable {k m : ℕ} {R : ℝ}

private lemma measure_compact_le_open {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : C(Z,ℝ), (∀ z, 0 ≤ f z) → (∫ z, f z ∂μ) ≤ ∫ z, f z ∂ν)
    {K U : Set Z} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    μ K ≤ ν U := by
  obtain ⟨f, hU_f, hK_f, h01⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK.isClosed
    (Set.disjoint_compl_left_iff_subset.mpr hKU)
  have hf_int_μ : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hf_int_ν : Integrable f ν := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 : μ.real K ≤ ∫ z, f z ∂μ := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono (integrable_indicator_iff hK.measurableSet |>.mpr integrableOn_const) hf_int_μ ?_
    intro z
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz, Pi.one_apply, hK_f hz, Pi.one_apply]
    · rw [Set.indicator_of_notMem hz]
      exact (h01 z).1
  have h2 : ∫ z, f z ∂ν ≤ ν.real U := by
    rw [← integral_indicator_one hU.measurableSet]
    refine integral_mono hf_int_ν (integrable_indicator_iff hU.measurableSet |>.mpr integrableOn_const) ?_
    intro z
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      exact (h01 z).2
    · have hzc : z ∈ Uᶜ := hz
      rw [Set.indicator_of_notMem hz, hU_f hzc, Pi.zero_apply]
  have h3 : μ.real K ≤ ν.real U := h1.trans ((h f fun z => (h01 z).1).trans h2)
  rw [measureReal_def, measureReal_def] at h3
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν U)).mp h3

private lemma grid_order_measurableSet {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : C(Z,ℝ), (∀ z, 0 ≤ f z) → (∫ z, f z ∂μ) ≤ ∫ z, f z ∂ν)
    {E : Set Z} (hE : MeasurableSet E) :
    μ E ≤ ν E := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 : (ε / 2 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε.ne', by norm_num⟩
  obtain ⟨K, hKE, hK, hμK⟩ := hE.exists_isCompact_lt_add (measure_ne_top μ E) h2
  obtain ⟨U, hEU, hU, hνU⟩ := E.exists_isOpen_lt_of_lt (ν E + ε / 2)
    (ENNReal.lt_add_right (measure_ne_top ν E) h2)
  calc
    μ E ≤ μ K + ε / 2 := hμK.le
    _ ≤ ν U + ε / 2 := add_le_add_left (measure_compact_le_open h hK hU (hKE.trans hEU)) (ε / 2)
    _ ≤ (ν E + ε / 2) + ε / 2 := add_le_add_left hνU.le (ε / 2)
    _ = ν E + ε := by rw [add_assoc, ENNReal.add_halves]

theorem grid_order {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : C(Z,ℝ), (∀ z, 0 ≤ f z) → (∫ z, f z ∂μ) ≤ ∫ z, f z ∂ν) :
    μ ≤ ν := by
  rw [Measure.le_iff]
  intro E hE
  exact grid_order_measurableSet h hE

end StationaryWords.Words.Grids
