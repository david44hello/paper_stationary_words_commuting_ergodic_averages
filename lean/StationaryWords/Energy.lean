-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

private lemma gram_energy_term (z w : ℂ) (x t : ℝ) :
    (z * (x : ℂ) * conj (w * (t : ℂ))).re =
      (z * conj w).re * (x * t) := by
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma gram_energy_pointwise (S : Finset (Sites k))
    (a : Sites k → ℂ) (y : Field k) :
    ‖∑ A ∈ S, a A * (X A y : ℂ)‖ ^ 2 =
      ∑ A ∈ S, ∑ B ∈ S, (a A * star (a B)).re * (X A y * X B y) := by
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm, map_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro A _
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro B _
  exact gram_energy_term (a A) (a B) (X A y) (X B y)

private lemma gram_energy_integrable {μ : Law k} [IsProbabilityMeasure μ]
    (A B : Sites k) :
    Integrable (fun y => X A y * X B y) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    ((measurable_X A).mul (measurable_X B)).aestronglyMeasurable ?_
  filter_upwards with y
  change ‖X A y * X B y‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs]
  have h : |X A y * X B y| ^ 2 = 1 := by
    rw [sq_abs, mul_pow, X_sq, X_sq, one_mul]
  nlinarith [sq_nonneg (|X A y * X B y| - 1)]

theorem gram_energy {μ : Law k} [IsProbabilityMeasure μ] (S : Finset (Sites k))
    (a : Sites k → ℂ) :
    (∫ y, ‖∑ A ∈ S, a A * (X A y : ℂ)‖ ^ 2 ∂μ) =
    ∑ A ∈ S, ∑ B ∈ S, (a A * star (a B)).re * gram μ A B := by
  have hint (A B : Sites k) :
      Integrable (fun y => (a A * star (a B)).re * (X A y * X B y)) μ :=
    (gram_energy_integrable (μ := μ) A B).const_mul _
  simp_rw [gram_energy_pointwise S a]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro A _
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl ?_
      intro B _
      rw [integral_const_mul, gram]
    · intro B _
      exact hint A B
  · intro A _
    apply integrable_finsetSum
    intro B _
    exact hint A B

end StationaryWords.Fields
