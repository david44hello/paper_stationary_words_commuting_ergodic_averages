-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
public import StationaryWords.PlaneData
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
open ProbabilityTheory

private def E0 : Set Plane := {x | x 0 = true}

private theorem measurableSet_E0 : MeasurableSet E0 := by
  change MeasurableSet ((fun x : Plane => x 0) ⁻¹' {true})
  exact (measurable_pi_apply 0) (measurableSet_singleton true)

private theorem preimage_planeShift_E0 (t : ℤ × ℤ) :
    planeShift t ⁻¹' E0 = {x : Plane | x t = true} := by
  ext x
  simp [E0, planeShift]

private theorem measurableSet_Et (t : ℤ × ℤ) :
    MeasurableSet {x : Plane | x t = true} := by
  change MeasurableSet ((fun x : Plane => x t) ⁻¹' {true})
  exact (measurable_pi_apply t) (measurableSet_singleton true)

private theorem sign_eq_indicator (t : ℤ × ℤ) (x : Plane) :
    sign (x t) = 2 * ({y : Plane | y t = true}.indicator (1 : Plane → ℝ) x) - 1 := by
  by_cases h : x t = true
  · simp [sign, h, Set.indicator_of_mem]
    norm_num
  · have hf : x t = false := Bool.eq_false_iff.mpr h
    simp [sign, h, hf, Set.indicator_of_notMem]

private theorem sign_zero_eq (x : Plane) :
    sign (x 0) = 2 * (E0.indicator (1 : Plane → ℝ) x) - 1 :=
  sign_eq_indicator 0 x

private theorem integrable_indicator_one {π : Measure Plane} [IsProbabilityMeasure π]
    {S : Set Plane} (hS : MeasurableSet S) :
    Integrable (S.indicator (1 : Plane → ℝ)) π :=
  (integrable_const (1 : ℝ)).indicator hS

private theorem integral_indicator_one_eq_real {π : Measure Plane}
    {S : Set Plane} (hS : MeasurableSet S) :
    (∫ x, S.indicator (1 : Plane → ℝ) x ∂π) = π.real S := by
  have h1 : (1 : Plane → ℝ) = fun _ => (1 : ℝ) := rfl
  rw [h1, MeasureTheory.integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]

private theorem real_E0 {π : Measure Plane} (hp : CenteredMixing π) :
    π.real E0 = 1 / 2 := by
  haveI : IsProbabilityMeasure π := hp.1
  have h0 : (∫ x, sign (x 0) ∂π) = 0 := hp.2.2.1
  have heq : (fun x : Plane => sign (x 0)) =
      fun x => 2 * (E0.indicator (1 : Plane → ℝ) x) - 1 := by
    funext x
    exact sign_zero_eq x
  rw [heq] at h0
  have hint1 : Integrable (fun x : Plane => 2 * (E0.indicator (1 : Plane → ℝ) x)) π :=
    (integrable_indicator_one measurableSet_E0).const_mul 2
  have hint2 : Integrable (fun _ : Plane => (1 : ℝ)) π := integrable_const 1
  rw [integral_sub hint1 hint2, integral_const_mul,
    integral_indicator_one_eq_real measurableSet_E0, integral_const] at h0
  have huniv : π.real univ = 1 := probReal_univ
  simp only [smul_eq_mul, mul_one, huniv] at h0
  linarith

private theorem real_Et {π : Measure Plane} (hp : CenteredMixing π) (t : ℤ × ℤ) :
    π.real {x : Plane | x t = true} = 1 / 2 := by
  rw [← preimage_planeShift_E0]
  have hmp : MeasurePreserving (planeShift t) π π := hp.2.1 t
  rw [Measure.real_def, hmp.measure_preimage measurableSet_E0.nullMeasurableSet,
    ← Measure.real_def]
  exact real_E0 hp

private theorem sign_mul_sign (t : ℤ × ℤ) (x : Plane) :
    sign (x 0) * sign (x t) =
      4 * ((E0 ∩ (planeShift t ⁻¹' E0)).indicator (1 : Plane → ℝ) x) -
      2 * (E0.indicator (1 : Plane → ℝ) x) -
      2 * ((planeShift t ⁻¹' E0).indicator (1 : Plane → ℝ) x) + 1 := by
  have h0 := sign_eq_indicator 0 x
  have ht := sign_eq_indicator t x
  change sign (x 0) = 2 * (E0.indicator (1 : Plane → ℝ) x) - 1 at h0
  rw [← preimage_planeShift_E0 t] at ht
  have hinter : (E0 ∩ (planeShift t ⁻¹' E0)).indicator (1 : Plane → ℝ) x =
      (E0.indicator (1 : Plane → ℝ) x) * ((planeShift t ⁻¹' E0).indicator (1 : Plane → ℝ) x) := by
    by_cases h1 : x ∈ E0 <;> by_cases h2 : x ∈ planeShift t ⁻¹' E0 <;>
      simp [h1, h2]
  rw [h0, ht, hinter]
  ring

private theorem rawcorr_eq {π : Measure Plane} (hp : CenteredMixing π) (t : ℤ × ℤ) :
    rawcorr π t = 4 * π.real (E0 ∩ (planeShift t ⁻¹' E0)) - 1 := by
  haveI : IsProbabilityMeasure π := hp.1
  unfold rawcorr
  have heq : (fun x : Plane => sign (x 0) * sign (x t)) =
      fun x =>
        (4 * ((E0 ∩ (planeShift t ⁻¹' E0)).indicator (1 : Plane → ℝ) x) -
          2 * (E0.indicator (1 : Plane → ℝ) x) -
          2 * ((planeShift t ⁻¹' E0).indicator (1 : Plane → ℝ) x)) + 1 := by
    funext x
    exact sign_mul_sign t x
  have hm0 : MeasurableSet E0 := measurableSet_E0
  have hmt : MeasurableSet (planeShift t ⁻¹' E0) := by
    rw [preimage_planeShift_E0]
    exact measurableSet_Et t
  have hmi : MeasurableSet (E0 ∩ (planeShift t ⁻¹' E0)) := hm0.inter hmt
  let f1 : Plane → ℝ := fun x => 4 * ((E0 ∩ (planeShift t ⁻¹' E0)).indicator (1 : Plane → ℝ) x)
  let f2 : Plane → ℝ := fun x => 2 * (E0.indicator (1 : Plane → ℝ) x)
  let f3 : Plane → ℝ := fun x => 2 * ((planeShift t ⁻¹' E0).indicator (1 : Plane → ℝ) x)
  let f4 : Plane → ℝ := fun _ => 1
  have hi1 : Integrable f1 π := (integrable_indicator_one hmi).const_mul 4
  have hi2 : Integrable f2 π := (integrable_indicator_one hm0).const_mul 2
  have hi3 : Integrable f3 π := (integrable_indicator_one hmt).const_mul 2
  have hi4 : Integrable f4 π := integrable_const 1
  have h12 : Integrable (fun x => f1 x - f2 x) π := hi1.sub hi2
  have h123 : Integrable (fun x => (f1 x - f2 x) - f3 x) π := h12.sub hi3
  rw [heq]
  change (∫ x, ((f1 x - f2 x) - f3 x) + f4 x ∂π) = 4 * π.real (E0 ∩ (planeShift t ⁻¹' E0)) - 1
  rw [integral_add h123 hi4, integral_sub h12 hi3, integral_sub hi1 hi2]
  dsimp only [f1, f2, f3, f4]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_indicator_one_eq_real hmi,
    integral_indicator_one_eq_real hm0,
    integral_indicator_one_eq_real hmt,
    integral_const]
  have hE0 : π.real E0 = 1 / 2 := real_E0 hp
  have hEt : π.real (planeShift t ⁻¹' E0) = 1 / 2 := by
    rw [preimage_planeShift_E0]
    exact real_Et hp t
  have huniv : π.real univ = 1 := probReal_univ
  simp only [smul_eq_mul, mul_one, huniv, hE0, hEt]
  ring

theorem rawcorr_tendsto {π : Measure Plane} (hp : CenteredMixing π) :
    Tendsto (rawcorr π) cofinite (𝓝 0) := by
  have hmix := hp.2.2.2 E0 E0 measurableSet_E0 measurableSet_E0
  have hE0 : π.real E0 = 1 / 2 := real_E0 hp
  rw [hE0] at hmix
  have hlin : Tendsto (fun t => 4 * π.real (E0 ∩ (planeShift t ⁻¹' E0)) - 1)
      cofinite (𝓝 (4 * ((1 / 2 : ℝ) * (1 / 2)) - 1)) :=
    (hmix.const_mul 4).sub_const 1
  have hzero : (4 * ((1 / 2 : ℝ) * (1 / 2)) - 1) = 0 := by norm_num
  rw [hzero] at hlin
  have hfun : rawcorr π = fun t => 4 * π.real (E0 ∩ (planeShift t ⁻¹' E0)) - 1 := by
    funext t
    exact rawcorr_eq hp t
  rwa [← hfun] at hlin

end StationaryWords.Fields.Planes
