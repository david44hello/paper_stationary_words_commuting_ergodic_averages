-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Visits
public import StationaryWords.Motion
public import StationaryWords.Schedule
public import StationaryWords.RampMotion
public import StationaryWords.RampBudget
public import StationaryWords.RampRoom
public import StationaryWords.Tower
public import StationaryWords.Paths
public import StationaryWords.Walks
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma ramp_window_period_bound (j : ℕ) :
    2 ^ (4 * j) ≤ period j := by
  have hpow (n : ℕ) : n < 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have hfour : 4 ≤ (2 : ℕ) ^ (j + 4) := by
    calc
      4 = (2 : ℕ) ^ 2 := by decide
      _ ≤ 2 ^ (j + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold period
  apply Nat.pow_le_pow_right (by decide)
  calc
    4 * j = j * 4 := Nat.mul_comm _ _
    _ ≤ (j + 1) * 2 ^ (j + 4) :=
      Nat.mul_le_mul (Nat.le_succ j) hfour
    _ ≤ 2 ^ ((j + 1) * 2 ^ (j + 4)) := (hpow _).le

private lemma ramp_window_sqrt_bound (j : ℕ) :
    2 ^ (2 * j) ≤ Nat.sqrt (period j) := by
  have hsquare : (2 : ℕ) ^ (2 * j) * 2 ^ (2 * j) ≤ period j := by
    rw [← pow_add, show 2 * j + 2 * j = 4 * j by omega]
    exact ramp_window_period_bound j
  apply Nat.le_sqrt.mpr
  simpa only [sq] using hsquare

private lemma ramp_window_nat_bound (j : ℕ) :
    (Nat.sqrt (period j) + 1) * 2 ^ j * 2 ^ j ≤ 2 * period j := by
  have hs := ramp_window_sqrt_bound j
  have hpos : 0 < (2 : ℕ) ^ (2 * j) := by positivity
  have hone : 1 ≤ Nat.sqrt (period j) := hpos.trans_le hs
  have hdouble : Nat.sqrt (period j) + 1 ≤ 2 * Nat.sqrt (period j) := by
    omega
  rw [mul_assoc, ← pow_add, ← two_mul j]
  calc
    _ ≤ 2 * Nat.sqrt (period j) * Nat.sqrt (period j) :=
      Nat.mul_le_mul hdouble hs
    _ = 2 * (Nat.sqrt (period j) * Nat.sqrt (period j)) :=
      Nat.mul_assoc _ _ _
    _ ≤ 2 * period j := Nat.mul_le_mul_left 2 (Nat.sqrt_le _)

private lemma ramp_window_geometric_bound (j : ℕ) :
    ((Nat.sqrt (period j) + 1 : ℕ) : ℝ≥0∞) *
      (2 : ℝ≥0∞)^j * (period j : ℝ≥0∞)⁻¹ ≤
      2 * ((2 : ℝ≥0∞)⁻¹)^j := by
  let a : ℝ≥0∞ := ((Nat.sqrt (period j) + 1 : ℕ) : ℝ≥0∞)
  let p : ℝ≥0∞ := period j
  let q : ℝ≥0∞ := 2 ^ j
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ j
  have hpNat : 0 < period j :=
    lt_of_lt_of_le (by positivity) (ramp_window_period_bound j)
  have hp : p ≠ 0 := by
    dsimp only [p]
    exact_mod_cast hpNat.ne'
  have hcancel : p * p⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hp (by simp [p])
  have hqr : q * r = 1 := by
    dsimp only [q, r]
    rw [← mul_pow, ENNReal.mul_inv_cancel
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness), one_pow]
  have hbound : a * q * q ≤ 2 * p := by
    dsimp only [a, q, p]
    exact_mod_cast ramp_window_nat_bound j
  change a * q * p⁻¹ ≤ 2 * r
  calc
    a * q * p⁻¹ = a * q * q * r * p⁻¹ := by
      rw [mul_assoc (a * q) q r, hqr, mul_one]
    _ ≤ 2 * p * r * p⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbound bot_le) bot_le
    _ = 2 * r := by
      rw [mul_right_comm 2 p r, mul_assoc (2 * r) p p⁻¹,
        hcancel, mul_one]

theorem summable_ramp_windows :
    (∑' j : ℕ, ((Nat.sqrt (period j) + 1 : ℕ) : ℝ≥0∞) *
      (2 : ℝ≥0∞)^j * (period j : ℝ≥0∞)⁻¹) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt
    (ENNReal.tsum_le_tsum ramp_window_geometric_bound) ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hhalf : (2 : ℝ≥0∞)⁻¹ < 1 := by
    simpa using
      (ENNReal.inv_lt_inv.mpr (show (1 : ℝ≥0∞) < 2 by norm_num))
  apply ENNReal.mul_lt_top (by finiteness)
  apply lt_top_iff_ne_top.mpr
  rw [ne_eq, ENNReal.inv_eq_top]
  exact (tsub_pos_of_lt hhalf).ne'

end StationaryWords.Shift
