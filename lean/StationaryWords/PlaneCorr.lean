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

private lemma abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

private lemma abs_sign_mul_sign (x : Plane) (t : ℤ × ℤ) :
    |sign (x 0) * sign (x t)| = 1 := by
  rw [abs_mul, abs_sign, abs_sign, mul_one]

private lemma abs_rawcorr_le_one {π : Measure Plane} [IsProbabilityMeasure π] (t : ℤ × ℤ) :
    |rawcorr π t| ≤ 1 := by
  have h1 : ‖∫ x, sign (x 0) * sign (x t) ∂π‖ ≤ ∫ x, ‖sign (x 0) * sign (x t)‖ ∂π :=
    norm_integral_le_integral_norm _
  have h2 : (∫ x, ‖sign (x 0) * sign (x t)‖ ∂π) = 1 := by
    have : (fun x : Plane => ‖sign (x 0) * sign (x t)‖) = fun _ => (1 : ℝ) := by
      ext x
      simpa [Real.norm_eq_abs] using abs_sign_mul_sign x t
    rw [this, integral_const]
    simp
  rw [rawcorr, ← Real.norm_eq_abs, ← h2]
  exact h1

private lemma pow_le_self_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    r ^ k ≤ r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' hk
  simpa [pow_succ] using pow_le_pow_of_le_one hr0 hr1 (Nat.succ_le_succ (Nat.zero_le m))

private lemma sampleLaw_eq_pi (k : ℕ) (π : Measure Plane) [IsProbabilityMeasure π] :
    sampleLaw k π = Measure.pi (fun _ : Fin k => π) := by
  unfold sampleLaw
  exact Measure.infinitePi_eq_pi (fun _ : Fin k => π)

private lemma plane_integral_eq_pow (k : ℕ) {π : Measure Plane} [IsProbabilityMeasure π]
    (t : ℤ × ℤ) :
    (∫ x, (∏ i : Fin k, sign (x i 0)) * (∏ i : Fin k, sign (x i t)) ∂sampleLaw k π) =
      (rawcorr π t) ^ k := by
  have hprod :
      (fun x : PlaneTuple k => (∏ i : Fin k, sign (x i 0)) * (∏ i : Fin k, sign (x i t))) =
        (fun x : PlaneTuple k => ∏ i : Fin k, (sign (x i 0) * sign (x i t))) := by
    ext x
    exact Finset.prod_mul_distrib.symm
  rw [hprod, sampleLaw_eq_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin k => π)
    (f := fun (_ : Fin k) (y : Plane) => sign (y 0) * sign (y t))]
  simp [rawcorr]

theorem plane_integral {k : ℕ} (hk : 1 ≤ k) {π : Measure Plane} [IsProbabilityMeasure π]
    (t : ℤ × ℤ) :
    |∫ x, (∏ i : Fin k, sign (x i 0)) * (∏ i : Fin k, sign (x i t)) ∂sampleLaw k π| ≤
      |rawcorr π t| := by
  rw [plane_integral_eq_pow, abs_pow]
  exact pow_le_self_of_le_one (abs_nonneg _) (abs_rawcorr_le_one t) hk

end StationaryWords.Fields.Planes
