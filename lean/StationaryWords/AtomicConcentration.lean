-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

private def atomicMean (z : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, z ^ k

private theorem atomicMean_norm (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖atomicMean z n‖ ≤ 1 := by
  rw [atomicMean, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖z ^ k‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (n : ℝ)⁻¹ * (n : ℝ) := by simp [norm_pow, hz]
    _ ≤ 1 := by
      by_cases hn : n = 0
      · simp [hn]
      · exact le_of_eq (inv_mul_cancel₀ (by exact_mod_cast hn))

private theorem atomicMean_tendsto_zero (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (fun n => atomicMean z n) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have htwo : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * 2) atTop (𝓝 0) := by
    simpa using hinv.mul_const (2 : ℝ)
  have hprod : Tendsto (fun n => atomicMean z n * (z - 1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) htwo
    rw [atomicMean, mul_assoc, geom_sum_mul, norm_mul, norm_inv,
      Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz]
  simpa only [mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne), mul_one, zero_mul]
    using hprod.mul_const (z - 1)⁻¹

private theorem atomicMean_tendsto_one :
    Tendsto (fun n => atomicMean 1 n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [atomicMean, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn']

private theorem atomicPower_sum_bound (μ : Measure Circle)
    (w : Circle → ℂ) (hi : ∀ k : ℕ, Integrable (fun z => w z ^ k) μ)
    (b : ℝ) (hb : ∀ k : ℕ, b ≤ (∫ z, w z ^ k ∂μ).re) (n : ℕ) :
    Integrable (fun z => ∑ k ∈ Finset.range n, w z ^ k) μ ∧
      (n : ℝ) * b ≤ (∫ z, ∑ k ∈ Finset.range n, w z ^ k ∂μ).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    refine ⟨ih.1.add (hi n), ?_⟩
    rw [integral_add ih.1 (hi n), Complex.add_re, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih.2 (hb n)

private theorem atomicPower_mass (μ : Measure Circle) [IsProbabilityMeasure μ]
    (w : Circle → ℂ) (hw : Continuous w) (hu : ∀ z, ‖w z‖ = 1)
    (b : ℝ) (hb : ∀ k : ℕ, b ≤ (∫ z, w z ^ k ∂μ).re) :
    b ≤ μ.real {z | w z = 1} := by
  let A : Set Circle := {z | w z = 1}
  let F : ℕ → Circle → ℂ := fun n z => atomicMean (w z) n
  have hA : MeasurableSet A := (isClosed_eq hw continuous_const).measurableSet
  have hi (k : ℕ) : Integrable (fun z => w z ^ k) μ := by
    have hc : Continuous (fun z => w z ^ k) := by fun_prop
    refine (integrable_const (μ := μ) (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by simp [norm_pow, hu]
  have hsum := atomicPower_sum_bound μ w hi b hb
  have hF (n : ℕ) : Integrable (F n) μ :=
    (hsum n).1.const_mul (n : ℂ)⁻¹
  have hlim : Tendsto (fun n => ∫ z, F n z ∂μ) atTop
      (𝓝 (∫ z, A.indicator (fun _ => (1 : ℂ)) z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Circle => (1 : ℝ))
      (fun n => (hF n).aestronglyMeasurable)
      (integrable_const (μ := μ) (1 : ℝ))
      (fun n => Eventually.of_forall fun z => atomicMean_norm (w z) (hu z) n)
      ?_
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      have hwz : w z = 1 := hz
      change Tendsto (fun n => atomicMean (w z) n) atTop (𝓝 1)
      rw [hwz]
      exact atomicMean_tendsto_one
    · rw [Set.indicator_of_notMem hz]
      exact atomicMean_tendsto_zero (w z) (hu z) hz
  have hval : (∫ z, A.indicator (fun _ => (1 : ℂ)) z ∂μ) = (μ.real A : ℂ) := by
    rw [integral_indicator hA, integral_const, Algebra.smul_def, mul_one]
    change (((μ.restrict A) Set.univ).toReal : ℂ) = ((μ A).toReal : ℂ)
    rw [Measure.restrict_apply_univ]
  rw [hval] at hlim
  have hreal : Tendsto (fun n => (∫ z, F n z ∂μ).re) atTop (𝓝 (μ.real A)) :=
    (Complex.continuous_re.tendsto _).comp hlim
  change b ≤ μ.real A
  refine ge_of_tendsto hreal ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change b ≤ (∫ z, (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, w z ^ k ∂μ).re
  have heq : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [integral_const_mul, heq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  calc
    b = (n : ℝ)⁻¹ * ((n : ℝ) * b) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum n).2 (by positivity)

private theorem atomicPower_finite (n : ℕ) (hn : 0 < n) :
    {z : Circle | (z : ℂ) ^ n = 1}.Finite := by
  classical
  let p : Polynomial ℂ := Polynomial.X ^ n - 1
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [p, zero_pow hn.ne'] at he
  have hf : {z : ℂ | z ^ n = 1}.Finite := by
    refine p.roots.toFinset.finite_toSet.subset ?_
    intro z hz
    change z ^ n = 1 at hz
    change z ∈ p.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    change p.eval z = 0
    simp [p, hz]
  change ((fun z : Circle => (z : ℂ)) ⁻¹' {z : ℂ | z ^ n = 1}).Finite
  refine hf.preimage ?_
  intro z _ y _ h
  exact Subtype.ext h

private theorem atomicPower_conull (μ : Measure Circle) [IsProbabilityMeasure μ]
    (D : Set Circle) (hD : MeasurableSet D) (hmass : 1 ≤ μ.real D) :
    ∀ᵐ z ∂μ, z ∈ D := by
  apply ae_iff.mpr
  change μ Dᶜ = 0
  rw [measure_compl hD (measure_ne_top _ _), measure_univ]
  apply tsub_eq_zero_of_le
  apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top (measure_ne_top μ D)).mp
  rw [ENNReal.toReal_one]
  exact hmass

theorem atomic_concentration (ρ : ProbabilityMeasure Circle)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (τ : ℕ → ℝ) (ht : Tendsto τ atTop (𝓝 0)) (ε : ℝ) (he : 4 * τ 0 < ε)
    (hp : ∀ j k : ℕ, 1 - 4 * τ j ≤
      (∫ z : Circle, (z : ℂ) ^ (2 * m j * k) ∂(ρ : Measure Circle)).re)
    (ha : ∀ k : ℕ, 1 - 4 * τ 0 ≤
      (∫ z : Circle, (-(z : ℂ)) ^ k ∂(ρ : Measure Circle)).re) :
    (∃ D : Set Circle, D.Countable ∧ ∀ᵐ t ∂(ρ : Measure Circle), t ∈ D) ∧
      (ρ : Measure Circle).real {(-1 : Circle)} > 1 - ε := by
  have hcoe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtypeVal
  constructor
  · let A : ℕ → Set Circle := fun j => {z | (z : ℂ) ^ (2 * m j) = 1}
    let D : Set Circle := ⋃ j, A j
    have hfin (j : ℕ) : (A j).Finite :=
      atomicPower_finite (2 * m j) (Nat.mul_pos (by decide) (hm j))
    have hD : D.Countable :=
      Set.countable_iUnion fun j => (hfin j).countable
    refine ⟨D, hD, ?_⟩
    have hj (j : ℕ) : 1 - 4 * τ j ≤ (ρ : Measure Circle).real (A j) := by
      refine atomicPower_mass (ρ : Measure Circle)
        (fun z => (z : ℂ) ^ (2 * m j)) (by fun_prop)
        (fun z => by simp [norm_pow]) (1 - 4 * τ j) ?_
      intro k
      simpa only [pow_mul] using hp j k
    have hbound (j : ℕ) : 1 - 4 * τ j ≤ (ρ : Measure Circle).real D := by
      refine (hj j).trans ?_
      exact ENNReal.toReal_mono (measure_ne_top (ρ : Measure Circle) D)
        (measure_mono (Set.subset_iUnion A j))
    have ht' : Tendsto (fun j => 1 - 4 * τ j) atTop (𝓝 1) := by
      have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
        tendsto_const_nhds
      simpa using hc.sub (ht.const_mul 4)
    have hmass : 1 ≤ (ρ : Measure Circle).real D :=
      le_of_tendsto ht' (Eventually.of_forall hbound)
    exact atomicPower_conull (ρ : Measure Circle) D hD.measurableSet hmass
  · have hmass := atomicPower_mass (ρ : Measure Circle)
      (fun z => -(z : ℂ)) hcoe.neg (fun z => by simp) (1 - 4 * τ 0) ha
    have hset : {z : Circle | -(z : ℂ) = 1} = {(-1 : Circle)} := by
      apply Set.ext
      intro z
      change -(z : ℂ) = 1 ↔ z = -1
      constructor
      · intro hz
        apply Subtype.ext
        simpa using congrArg (fun u : ℂ => -u) hz
      · rintro rfl
        simp
    rw [hset] at hmass
    exact lt_of_lt_of_le (by linarith : 1 - ε < 1 - 4 * τ 0) hmass

end StationaryWords.Shift
