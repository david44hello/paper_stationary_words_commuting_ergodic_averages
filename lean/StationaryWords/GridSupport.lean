-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridBox
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}
    {B : Set Y} {t : Choices k m} {σ : Measure (Grid k m R)}

theorem real_test {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {μ : ℕ → Measure Z} {ν : Measure Z} (h : WeakLimit μ ν) (f : C(Z,ℝ)) :
    Tendsto (fun j => ∫ z, f z ∂μ j) atTop (𝓝 (∫ z, f z ∂ν)) := by
  let g : C(Z,ℂ) := ⟨fun z => f z,Complex.continuous_ofReal.comp f.continuous⟩
  simpa only [g, ContinuousMap.coe_mk,integral_complex_ofReal,Complex.ofReal_re,
    Function.comp_def] using (Complex.continuous_re.tendsto _).comp (h.2 g)

private theorem lower_integral {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (f : C(Z,ℝ)) (hf : ∀ z, 0 ≤ f z) :
    μ.real {z | 1/2 < f z} * (1/2) ≤ ∫ z, f z ∂μ := by
  have hm : MeasurableSet {z | 1/2 < f z} := measurableSet_lt measurable_const f.continuous.measurable
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hm]
  refine integral_mono ((integrable_const _).indicator hm)
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro z
  by_cases hz : z ∈ {z | 1/2 < f z}
  · rw [indicator_of_mem hz]
    exact le_of_lt hz
  rw [indicator_of_notMem hz]
  exact hf z

private theorem step_lower (h : Acts X V) (hB : MeasurableSet B) (hb : 0 < X.μ B)
    {A : Set Y} (ha : A ⊆ event V B t) (n : ℕ)
    (f : C(Grid k m R,ℝ)) (hf : ∀ z, 0 ≤ f z)
    (hh : ∀ w ∈ simultaneous X.T A n, 1/2 < f (together n (aligned X V t w))) :
    (X.μ.real B)⁻¹ * (1/2) * X.μ.real (simultaneous X.T A n) ≤
      ∫ z, f z ∂(gridLaw X V B t).map (together n) := by
  have := X.prob
  have := gridLaw_finite V hb t
  have ho : MeasurableSet {z | 1/2 < f z} := measurableSet_lt measurable_const f.continuous.measurable
  refine le_trans ?_ (lower_integral _ f hf)
  have hmap := (continuous_together (k := k) (m := m) (R := R) n).measurable
  simp only [Measure.real]
  rw [Measure.map_apply hmap ho, gridLaw,smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_aligned h t) (hmap ho),
    Measure.restrict_apply' (measurable_event h hB _), ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [mul_right_comm]
  have hsub : simultaneous X.T A n ⊆ (aligned X V t ⁻¹'
      (together n ⁻¹' {z | 1/2 < f z})) ∩ event V B t :=
    fun w hw => ⟨hh w hw,ha hw.1⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)) (by norm_num)

/-- An open target seen at time zero on the support of the separate
observations has positive weight under every subsequential grid law. -/
theorem in_support (hfk : Recurrence.{u}) (hk : 1 ≤ k) (h : Acts X V)
    (hB : MeasurableSet B) (hb : 0 < X.μ B)
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hw : WeakLimit (fun j => translated (gridLaw X V B t) (N j)) σ) :
    ∀ᵐ y ∂X.μ.restrict (event V B t), aligned X V t y ∈ σ.support := by
  have := X.prob
  have := gridLaw_finite V hb t
  have := hw.1
  have hs : ∀ᵐ y ∂X.μ.restrict (event V B t), observations X V t y ∈
      ((X.μ.restrict (event V B t)).map (observations X V t)).support :=
    ae_of_ae_map (measurable_observations h t).aemeasurable Measure.support_mem_ae
  filter_upwards [hs] with y hy
  by_contra hbad
  obtain ⟨f,hzero,hone,hf⟩ := exists_continuous_zero_one_of_isClosed
    (Measure.isClosed_support (μ := σ)) isClosed_singleton (disjoint_singleton_right.mpr hbad)
  have he : f (aligned X V t y) = 1 := hone (mem_singleton _)
  obtain ⟨A,hA,hpos,ha,hrec⟩ := recurrence_box h hB hy
    (isOpen_lt (continuous_const (y := (1:ℝ)/2)) f.continuous) (by norm_num [he])
  obtain ⟨c,hc,hl⟩ := hfk Y X.μ X.prob k hk X.T X.preserves X.commutes A hA hpos
  have ht := real_test hw f
  have hz : (∫ z, f z ∂σ) = 0 := by
    rw [← integral_zero (μ := σ) (G := ℝ)]
    exact integral_congr_ae (Eventually.mono σ.support_mem_ae fun z hz => hzero hz)
  rw [hz] at ht
  have hbp : 0 < X.μ.real B := ENNReal.toReal_pos hb.ne' (measure_ne_top _ _)
  have hlower : (X.μ.real B)⁻¹ * (1/2) * c ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [hn.eventually hl] with j hj
    refine (mul_le_mul_of_nonneg_left hj (by positivity :
      0 ≤ (X.μ.real B)⁻¹ * (1/2))).trans ?_
    rw [translated, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, ← div_eq_inv_mul _ (N j:ℝ), ← mul_div_assoc, Finset.mul_sum,
      integral_finsetSum_measure]
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ =>
        step_lower h hB hb ha n f (fun z => (hf z).1) (hrec n)) (Nat.cast_nonneg (N j))
    intro n _
    exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (not_le_of_gt (by positivity)) hlower

end StationaryWords.Words.Grids
