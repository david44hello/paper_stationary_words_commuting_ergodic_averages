-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalBase
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open Filter

/-! The double logarithm grows like 2^j throughout the j-th interval. -/

theorem index_lt_period (j : ℕ) : j < period j :=
  Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (period_lower_bound j))

private lemma loglog_period (j : ℕ) :
    (2:ℝ)^j ≤ Real.log (Real.log (period j)) ∧
    Real.log (Real.log (period j)) ≤ 16 * (2:ℝ)^j := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : (2:ℝ)⁻¹ ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hhigh : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hl := Real.log_le_log (by norm_num : 0 < (2:ℝ)⁻¹) hlow
  rw [Real.log_inv] at hl
  have hu := Real.log_le_log h₂ hhigh
  rw [Real.log_one] at hu
  have hq : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have he : Real.log (Real.log (period j)) =
      16 * (2:ℝ)^j * Real.log 2 + Real.log (Real.log 2) := by
    unfold period Walks.period
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by positivity) h₂.ne', Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring
  rw [he]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (2:ℝ)^j)]
  · linarith [mul_le_mul_of_nonneg_left hhigh (by positivity : 0 ≤ (2:ℝ)^j)]

private lemma loglog_mono {M N : ℕ} (hm : 1 < M) (h : M ≤ N) :
    Real.log (Real.log M) ≤ Real.log (Real.log N) :=
  Real.log_le_log (Real.log_pos (by exact_mod_cast hm))
    (Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast h))

theorem loglog_window {j N : ℕ} (hlo : period j ≤ N) (hhi : N ≤ period (j+1)) :
    (2:ℝ)^j ≤ Real.log (Real.log N) ∧ Real.log (Real.log N) ≤ 32 * (2:ℝ)^j := by
  refine ⟨(loglog_period j).1.trans (loglog_mono (period_gt_one j) hlo), ?_⟩
  refine (loglog_mono ((period_gt_one j).trans_le hlo) hhi).trans ?_
  refine (loglog_period (j+1)).2.trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem period_window {J N : ℕ} (hN : period J ≤ N) :
    ∃ j : ℕ, J ≤ j ∧ period j ≤ N ∧ N < period (j + 1) := by
  let p (i : ℕ) := N < period i
  have hex : ∃ i, p i := ⟨N, index_lt_period N⟩
  have hgt : J < Nat.find hex := by
    by_contra! h
    have hle := Nat.le_of_dvd (odometer_period_pos J) (nested_periods h)
    exact (Nat.find_spec hex : N < period (Nat.find hex)).not_ge (hle.trans hN)
  have he : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex))
  · rw [he]
    exact Nat.find_spec hex

end StationaryWords.Walks.Critical
