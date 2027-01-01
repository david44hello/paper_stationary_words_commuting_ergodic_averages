-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Poly
open Polynomial
open scoped ComplexConjugate

/-- Polynomial phase after differencing two shifts, including equal shifts. -/
def diff (P : Polynomial ℝ) (j k : ℕ) : Polynomial ℝ :=
  taylor (j : ℝ) P - taylor (k : ℝ) P

lemma diff_degree {P : Polynomial ℝ} {d : ℕ} (hd : P.natDegree ≤ d + 1) (j k : ℕ) :
    (diff P j k).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [diff, coeff_sub]
  have h : P.natDegree ≤ m := by omega
  rcases h.eq_or_lt with he | hl
  · subst m
    have hc (r : ℝ) : (taylor r P).coeff P.natDegree = P.leadingCoeff := by
      simpa only [natDegree_taylor, leadingCoeff_taylor] using (taylor r P).coeff_natDegree
    rw [hc, hc, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]),
      coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]), sub_self]

lemma phase_norm (P : Polynomial ℝ) (n : ℕ) : ‖Walks.phase P n‖ = 1 := by
  unfold Walks.phase
  rw [mul_right_comm]
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * P.eval (n : ℝ))

lemma phase_diff (P : Polynomial ℝ) (n j k : ℕ) :
    Walks.phase P (n+j) * conj (Walks.phase P (n+k)) = Walks.phase (diff P j k) n := by
  simp only [Walks.phase, diff, eval_sub, taylor_eval, Nat.cast_add, ← Complex.exp_conj,
    ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    Complex.ofReal_sub]
  congr 1
  ring

lemma phase_const {P : Polynomial ℝ} (h : P.natDegree ≤ 0) (n : ℕ) :
    Walks.phase P n = Walks.phase P 0 := by
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)]
  simp only [Walks.phase, eval_C]

end StationaryWords.Shift.Poly
