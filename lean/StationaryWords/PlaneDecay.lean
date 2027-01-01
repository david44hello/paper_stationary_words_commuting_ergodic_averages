-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PlaneMask
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
open ProbabilityTheory

variable {k q : ℕ} {π : Measure Plane} {ρ : Measure (Increments k)}

theorem sample_prob [IsProbabilityMeasure π] : IsProbabilityMeasure (sampleLaw k π) := by
  unfold sampleLaw
  infer_instance

theorem axes_prob : IsProbabilityMeasure (axesLaw k) := by
  unfold axesLaw
  infer_instance

theorem env_prob [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (envLaw ρ π) := by
  have := sample_prob (k:=k) (π:=π)
  have := axes_prob (k:=k)
  unfold envLaw
  infer_instance

theorem axial_bound (n : ℕ) (c : Increments k) :
    |∫ D, axialProduct D (0 : Site k) * axialProduct D (walk c n) ∂axesLaw k| ≤ 1 := by
  have := axes_prob (k:=k)
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := axesLaw k) (C := (1:ℝ))
    (f := fun D => axialProduct D (0 : Site k) * axialProduct D (walk c n))
    (Eventually.of_forall fun D => by simp [Real.norm_eq_abs,axialProduct,abs_sign_one])

/-- Conditional on the increments, all plane factors have the same lag.
The independent axial contribution has absolute value at most one. -/
theorem conditional_bound [IsProbabilityMeasure π] (d : Fin k → ℤ)
    (hp : ∀ t, |∫ x, (∏ i : Fin k, sign (x i 0)) * (∏ i : Fin k, sign (x i t))
      ∂sampleLaw k π| ≤ |rawcorr π t|)
    (n : ℕ) (c : Increments k) :
    |∫ p, value (c,p) * signal d n (c,p) ∂(sampleLaw k π).prod (axesLaw k)| ≤
      |rawcorr π (form d (walk c n), n)| := by
  have := sample_prob (k:=k) (π:=π)
  have := axes_prob (k:=k)
  let t : ℤ × ℤ := (form d (walk c n), n)
  let f (x : PlaneTuple k) := (∏ i, sign (x i 0)) * ∏ i, sign (x i t)
  let g (D : Axes k) := axialProduct D 0 * axialProduct D (walk c n)
  have h (p : PlaneTuple k × Axes k) : value (c,p) * signal d n (c,p) = f p.1 * g p.2 := by
    dsimp only [value,signal,t,f,g]
    ring
  simp_rw [h]
  rw [integral_prod_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (axial_bound n c)).trans (hp t)

/-- No rate of mixing and no moment bound on the path are needed.
For every fixed path the vertical lag tends to infinity. -/
theorem signal_decay [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] (d : Fin k → ℤ)
    (ho : ∀ n : ℕ, ∀ s : Env k, value ((evolve d)^[n] s) = signal d n s)
    (hev : MeasurePreserving (evolve d) (envLaw ρ π) (envLaw ρ π))
    (hp : ∀ t, |∫ x, (∏ i : Fin k, sign (x i 0)) * (∏ i : Fin k, sign (x i t))
      ∂sampleLaw k π| ≤ |rawcorr π t|)
    (hm : Tendsto (rawcorr π) cofinite (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ s, value s * value ((evolve d)^[n] s) ∂envLaw ρ π)
      atTop (𝓝 0) := by
  have := sample_prob (k:=k) (π:=π)
  have := axes_prob (k:=k)
  have := env_prob (ρ := ρ) (π := π)
  let f (n : ℕ) (s : Env k) := value s * signal d n s
  have hf (n : ℕ) : Integrable (f n) (envLaw ρ π) := by
    have he : f n = fun s => value s * value ((evolve d)^[n] s) := by
      funext s; rw [ho]
    rw [he]
    refine Integrable.of_bound
      (measurable_value.mul (measurable_value.comp (hev.measurable.iterate n))).aestronglyMeasurable
      1 (Eventually.of_forall fun s => ?_)
    simp [Real.norm_eq_abs,abs_mul,abs_value]
  let m := (sampleLaw k π).prod (axesLaw k)
  let F (n : ℕ) (c : Increments k) := ∫ p, f n (c,p) ∂m
  have hF : Tendsto (fun n => ∫ c, F n c ∂ρ) atTop (𝓝 (∫ _ : Increments k, (0:ℝ) ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (hf n).integral_prod_left.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine Eventually.of_forall fun c => ?_
      simpa [F,m] using norm_integral_le_of_norm_le_const
        (μ := m) (C := (1:ℝ)) (f := fun p => f n (c,p))
        (Eventually.of_forall fun p => by simp [f,Real.norm_eq_abs,abs_mul,abs_value,abs_signal])
    · refine Eventually.of_forall fun c => ?_
      let t (n : ℕ) : ℤ × ℤ := (form d (walk c n),n)
      have hi : Function.Injective t := by
        intro n j h
        exact_mod_cast (show (n : ℤ) = j from congrArg Prod.snd h)
      have ht := hi.tendsto_cofinite
      rw [Nat.cofinite_eq_atTop] at ht
      apply squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (conditional_bound d hp n c))
      simpa only [abs_zero,Function.comp_def] using (hm.comp ht).abs
  simp only [integral_zero] at hF
  apply hF.congr'
  refine Eventually.of_forall fun n => ?_
  simp_rw [ho n]
  exact (integral_prod (f n) (hf n)).symm

end StationaryWords.Fields.Planes
