-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MovingMean

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

/-! The moving mean formula as a conditional expectation identity on the
actual source, conditioning on the full base name and axial array. -/

variable {k : ℕ}

namespace Moving

theorem measurable_mean (p : Params k) (u : Site k) (n : ℕ) :
    Measurable (fun x : Base k × Axes k => movingMean p x.1 x.2 u n) := by
  by_cases h : Allowed p.q n
  · simp only [movingMean, ite_eq_left h, axialProduct, originalProduct]
    fun_prop
  · simp [movingMean, h]

def cylinderMass (p : Params k) (u : Path k) (S : Finset ℕ) (σ : ℕ → Bool)
    (x : Base k × Axes k) : ℝ :=
  ∏ n ∈ S, ((1 + sign (σ n) * movingMean p x.1 x.2 (u n) n) / 2)

theorem measurable_cylinderMass (p : Params k) (u : Path k) (S : Finset ℕ)
    (σ : ℕ → Bool) : Measurable (cylinderMass p u S σ) := by
  unfold cylinderMass
  apply Finset.measurable_fun_prod
  intro n _
  have h := measurable_mean p (u n) n
  fun_prop

end Moving

open Moving in
theorem movingmean_condExp {k : ℕ} (p : Params k) (ν : Measure (Base k)) (hν : InputLaw ν)
    (u : Path k) (hu : InLayer u) (S : Finset ℕ) (hS : 0 ∉ S) (σ : ℕ → Bool) :
    let μ := (ν.prod (axesLaw k)).prod (auxLaw k p.q)
    let m := MeasurableSpace.comap (Prod.fst : Source k p.q → Base k × Axes k) inferInstance
    let B := {x : Source k p.q | ∀ n ∈ S,
      Y (u n) n (sample p x.1.1 x.1.2 x.2) = sign (σ n)}
    μ[B.indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ]
      fun x => ∏ n ∈ S, ((1 + sign (σ n) * movingMean p x.1.1 x.1.2 (u n) n) / 2) := by
  intro μ m B
  let _ : MeasurableSpace (Source k p.q) := Prod.instMeasurableSpace
  have : IsProbabilityMeasure ν := hν.1
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  have := aux_probability p
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let G := cylinderMass p u S σ
  have hG : Measurable G := measurable_cylinderMass p u S σ
  have hi : Integrable G (ν.prod (axesLaw k)) := by
    refine Integrable.of_bound hG.aestronglyMeasurable 1 ?_
    filter_upwards [movingmean k p ν hν u hu] with x hx
    unfold G cylinderMass
    rw [← hx S hS σ, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hp : MeasurePreserving Prod.fst μ (ν.prod (axesLaw k)) := measurePreserving_fst
  have hm : m ≤ (inferInstance : MeasurableSpace (Source k p.q)) := measurable_iff_comap_le.mp hp.measurable
  have hf : Measurable[m] (Prod.fst : Source k p.q → Base k × Axes k) :=
    measurable_iff_comap_le.mpr le_rfl
  have hB : MeasurableSet B := by
    simp only [B, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      ((measurable_X (corner (u n) n)).comp (measurable_sample p)) (measurableSet_singleton _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hB)
    (fun _ _ _ => (hp.integrable_comp_of_integrable hi).integrableOn) ?_
    (hG.comp hf).aestronglyMeasurable
  rintro _ ⟨H, hH, rfl⟩ _
  change (∫ x in Prod.fst ⁻¹' H, G x.1 ∂μ) = _
  rw [← setIntegral_map hH hG.aestronglyMeasurable hp.measurable.aemeasurable,
    hp.map_eq, setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  exact (movingmean_event p ν hν u hu S hS σ H hH).symm

end StationaryWords.Fields
