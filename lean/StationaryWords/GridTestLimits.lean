-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridTerms
public import StationaryWords.Companion
public import StationaryWords.GridData

noncomputable section
namespace StationaryWords.Words.Grids

open MeasureTheory Filter Topology

variable {Y : Type*} [MeasurableSpace Y] {k : ℕ} {R : ℝ}
    {X : Model k R Y} {B A : Set Y} {γ : Measure (Word R)} {N : ℕ → ℕ}

/-- Weak limits and genericity use complex tests, whereas the estimates use real tests. -/
private def complexTest (f : C(Word R, ℝ)) : C(Word R, ℂ) :=
  ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

private theorem complexTest_integral (f : C(Word R, ℝ)) (ν : Measure (Word R)) :
    (∫ z, complexTest f z ∂ν) = Complex.ofReal (∫ z, f z ∂ν) :=
  integral_complex_ofReal

/-- The orbit normalization contributes exactly the reciprocal of the starting mass. -/
private theorem estimate_scaling (X : Model k R Y) (B : Set Y) (f : C(Word R, ℝ)) (M : ℕ) :
    (∫ z, complexTest f z ∂orbitLaw (X.imageLaw B) (X.μ B) 1 M).re =
      (X.μ.real B)⁻¹ * estimate X B f M := by
  have := X.prob
  have : IsFiniteMeasure (X.imageLaw B) := by unfold Model.imageLaw; infer_instance
  have hpush (n : ℕ) : (∫ z, complexTest f (shift n z) ∂X.imageLaw B) =
      Complex.ofReal (∫ y in B, f (shift n (X.word y)) ∂X.μ) := by
    have hm : Measurable (fun z : Word R => complexTest f (shift n z)) :=
      (complexTest f).continuous.measurable.comp (measurable_shift n)
    rw [Model.imageLaw, integral_map X.measurable_word.aemeasurable hm.aestronglyMeasurable]
    exact integral_complex_ofReal
  rw [Companion.integral_orbit]
  simp only [one_mul, hpush, Complex.real_smul, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    estimate, Measure.real, mul_inv]
  ring

/-- Integrated convergence applies to precisely the original starting set. -/
public theorem estimates_integrated (hi : IntegratedAlong X B 1 N γ) :
    AveragesTo X B N γ := by
  intro f
  have := X.prob
  have hb : 0 < X.μ.real B := ENNReal.toReal_pos hi.2.1.ne' (measure_ne_top _ _)
  have hw := hi.2.2.2.2 (complexTest f)
  rw [complexTest_integral] at hw
  have hr : Tendsto (fun j => (X.μ.real B)⁻¹ * estimate X B f (N j)) atTop
      (𝓝 (∫ z, f z ∂γ)) := by
    simpa only [Function.comp_def, estimate_scaling, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hw
  simpa only [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] using hr.const_mul (X.μ.real B)

/-- Genericity permits restriction to any subset of the starting set. -/
public theorem estimates_generic (hn : Tendsto N atTop atTop) (hg : X.genericOn B γ)
    (ha : A ⊆ B) : AveragesTo X A N γ := by
  intro f
  have := X.prob
  let u (n : ℕ) (y : Y) := f (shift n (X.word y))
  let F (j : ℕ) (y : Y) := (∑ n ∈ Finset.Icc 1 (N j), u n y) / (N j : ℝ)
  have hu (n : ℕ) : Integrable (u n) (X.μ.restrict A) := by
    have hm : Measurable (u n) :=
      f.continuous.measurable.comp ((measurable_shift n).comp X.measurable_word)
    exact (integrable_const ‖f‖).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun y => f.norm_coe_le_norm (shift n (X.word y)))
  have hF (j : ℕ) (y : Y) :
      Complex.ofReal (F j y) = avg (testSeq (complexTest f) (X.word y)) (N j) := by
    simp only [F, u, avg, testSeq, complexTest, ContinuousMap.coe_mk,
      Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  have he (j : ℕ) : (∫ y in A, F j y ∂X.μ) = estimate X A f (N j) := by
    unfold F
    rw [integral_div, integral_finsetSum _ (fun n _ => hu n)]
    rfl
  have ht : Tendsto (fun j => ∫ y in A, F j y ∂X.μ) atTop
      (𝓝 (∫ _y in A, (∫ z, f z ∂γ) ∂X.μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖complexTest f‖)
      ?_ (integrable_const _) ?_ ?_
    · intro j
      exact ((integrable_finsetSum _ (fun n _ => hu n)).div_const _).aestronglyMeasurable
    · intro j
      refine Eventually.of_forall fun y => ?_
      rw [← Complex.norm_real, hF]
      exact Rank.avg_le _ _ (norm_nonneg _) (fun n =>
        (complexTest f).norm_coe_le_norm (shift n (X.word y))) _
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset ha hg] with y hy
      have hc := (hy.2 (complexTest f)).comp hn
      rw [complexTest_integral] at hc
      simpa only [Function.comp_def, ← hF, Complex.ofReal_re] using
        (Complex.continuous_re.tendsto _).comp hc
  simpa only [he, setIntegral_const, smul_eq_mul] using ht

end StationaryWords.Words.Grids
