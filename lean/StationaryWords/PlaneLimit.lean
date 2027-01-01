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

theorem zero_of_mean_square {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    (f : ℕ → Z → ℝ) (hf : ∀ n, Measurable (f n)) (hb : ∀ n z, |f n z| ≤ 1)
    (hs : Tendsto (fun n => ∫ z, (f n z)^2 ∂μ) atTop (𝓝 0))
    (h : ∀ᵐ z ∂μ, ∃ p, Tendsto (fun n => f n z) atTop (𝓝 p)) :
    ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 0) := by
  let g : Z → ℝ := fun z => limUnder atTop (fun n => f n z)
  have hg_tendsto : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
    filter_upwards [h] with z ⟨p, hp⟩
    rwa [show g z = p from hp.limUnder_eq]
  have hg_sq_tendsto : ∀ᵐ z ∂μ, Tendsto (fun n => (f n z) ^ 2) atTop (𝓝 ((g z) ^ 2)) := by
    filter_upwards [hg_tendsto] with z hz
    exact hz.pow 2
  have h_bound : ∀ n, ∀ᵐ z ∂μ, ‖(f n z) ^ 2‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [hb n z, abs_nonneg (f n z)]
  have h_meas : ∀ n, AEStronglyMeasurable (fun z => (f n z) ^ 2) μ :=
    fun n => ((hf n).pow_const 2).aestronglyMeasurable
  have h_dom : Tendsto (fun n => ∫ z, (f n z) ^ 2 ∂μ) atTop (𝓝 (∫ z, (g z) ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) h_meas (integrable_const 1)
      h_bound hg_sq_tendsto
  have h_int_zero : ∫ z, (g z) ^ 2 ∂μ = 0 :=
    tendsto_nhds_unique h_dom hs
  have hg_aemeas : AEStronglyMeasurable (fun z => (g z) ^ 2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop h_meas hg_sq_tendsto
  have hg_int : Integrable (fun z => (g z) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hg_aemeas ?_
    filter_upwards [hg_sq_tendsto] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_of_tendsto' hz (fun n => by
      rw [← sq_abs]
      nlinarith [hb n z, abs_nonneg (f n z)])
  have hg_sq_zero : (fun z => (g z) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg (g z))
      hg_int).mp h_int_zero
  filter_upwards [hg_tendsto, hg_sq_zero] with z hz hz0
  have hgz : g z = 0 := sq_eq_zero_iff.mp hz0
  rwa [hgz] at hz

end StationaryWords.Fields.Planes
