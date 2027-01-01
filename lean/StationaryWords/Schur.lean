-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

theorem gram_schur {μ : Law k} (S : Finset (Sites k)) (a : Sites k → ℂ)
    (δ : ℝ) (hd : ∀ A ∈ S, gram μ A A = 1)
    (hrow : ∀ A ∈ S, (∑ B ∈ S.erase A, |gram μ A B|) ≤ δ) :
    |(∑ A ∈ S, ∑ B ∈ S, (a A * star (a B)).re * gram μ A B) -
      (∑ A ∈ S, ‖a A‖ ^ 2)| ≤ δ * (∑ A ∈ S, ‖a A‖ ^ 2) := by
  classical
  let w (A B : Sites k) : ℝ := if A = B then 0 else |gram μ A B|
  have hw_symm (A B : Sites k) : w B A = w A B := by
    have hg : gram μ B A = gram μ A B := by
      unfold gram
      apply integral_congr_ae
      filter_upwards with y
      exact mul_comm (X B y) (X A y)
    by_cases h : A = B
    · subst B
      rfl
    · simp only [w, if_neg h, if_neg (Ne.symm h), hg]
  have hwrow (A : Sites k) (hA : A ∈ S) :
      (∑ B ∈ S, w A B) ≤ δ := by
    calc
      (∑ B ∈ S, w A B) = (∑ B ∈ S.erase A, w A B) + w A A :=
        (Finset.sum_erase_add _ _ hA).symm
      _ = ∑ B ∈ S.erase A, |gram μ A B| := by
        rw [show w A A = 0 by simp [w], add_zero]
        refine Finset.sum_congr rfl ?_
        intro B hB
        have hne : A ≠ B := Ne.symm (Finset.mem_erase.mp hB).1
        simp only [w, if_neg hne]
      _ ≤ δ := hrow A hA
  let f (A B : Sites k) : ℝ :=
    (a A * star (a B)).re * gram μ A B -
      (if B = A then ‖a B‖ ^ 2 else 0)
  have hdiff :
      (∑ A ∈ S, ∑ B ∈ S, (a A * star (a B)).re * gram μ A B) -
        (∑ A ∈ S, ‖a A‖ ^ 2) = ∑ A ∈ S, ∑ B ∈ S, f A B := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro A hA
    simp [f, Finset.sum_sub_distrib, hA]
  let g (A B : Sites k) : ℝ := ‖a A‖ ^ 2 * w A B
  have hterm (A B : Sites k) (hA : A ∈ S) :
      |f A B| ≤ (1 / 2 : ℝ) * (g A B + g B A) := by
    by_cases h : A = B
    · subst B
      have he : (a A * star (a A)).re = ‖a A‖ ^ 2 := by
        change (a A * conj (a A)).re = ‖a A‖ ^ 2
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hf : f A A = 0 := by
        simp only [f, hd A hA, mul_one, he]
        simp
      simp [hf, g, w]
    · dsimp only [g]
      rw [hw_symm A B]
      simp only [f, w, if_neg h, if_neg (Ne.symm h), sub_zero, abs_mul]
      calc
        |(a A * star (a B)).re| * |gram μ A B|
            ≤ ‖a A * star (a B)‖ * |gram μ A B| :=
          mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)
        _ ≤ ((‖a A‖ ^ 2 + ‖a B‖ ^ 2) / 2) * |gram μ A B| := by
          rw [norm_mul, norm_star]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          nlinarith [sq_nonneg (‖a A‖ - ‖a B‖)]
        _ = _ := by ring
  have hswap :
      (∑ A ∈ S, ∑ B ∈ S, g B A) = ∑ A ∈ S, ∑ B ∈ S, g A B := by
    rw [Finset.sum_comm]
  rw [hdiff]
  calc
    |∑ A ∈ S, ∑ B ∈ S, f A B|
        ≤ ∑ A ∈ S, |∑ B ∈ S, f A B| := by
      apply Finset.abs_sum_le_sum_abs
    _ ≤ ∑ A ∈ S, ∑ B ∈ S, |f A B| := by
      refine Finset.sum_le_sum ?_
      intro A _
      apply Finset.abs_sum_le_sum_abs
    _ ≤ ∑ A ∈ S, ∑ B ∈ S, (1 / 2 : ℝ) * (g A B + g B A) := by
      refine Finset.sum_le_sum ?_
      intro A hA
      refine Finset.sum_le_sum ?_
      intro B _
      exact hterm A B hA
    _ = ∑ A ∈ S, ∑ B ∈ S, g A B := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hswap]
      ring
    _ ≤ δ * (∑ A ∈ S, ‖a A‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro A hA
      dsimp only [g]
      rw [← Finset.mul_sum, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hwrow A hA) (sq_nonneg _)

end StationaryWords.Fields
