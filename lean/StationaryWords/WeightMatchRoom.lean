-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalScale
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open Filter

/-! Endpoints for the half-open blocks of Theorem 4.2. -/

abbrev P (j : ℕ) := period 2 j
def base (j : ℕ) := P j ^ 2
def edge (j i : ℕ) := base j * (2^j)^i
def cap (j : ℕ) := 2 ^ (1 + 2^j + 2*j^2 : ℕ)

theorem P_gt (j : ℕ) : 1 < P j := Critical.period_gt_one j
theorem P_pos (j : ℕ) : 0 < P j := Critical.odometer_period_pos j

theorem P_top : Tendsto P atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  exact hj.trans (Critical.index_lt_period j).le

theorem base_pos (j : ℕ) : 0 < base j := pow_pos (P_pos j) _
theorem P_le_base (j : ℕ) : P j ≤ base j := Nat.le_self_pow (by decide) _

theorem edge_zero (j : ℕ) : edge j 0 = base j := by simp [edge]
theorem edge_succ (j i : ℕ) : edge j (i+1) = edge j i * 2^j := by
  rw [edge, pow_succ, ← mul_assoc, edge]

theorem edge_mul (j i : ℕ) : P j ∣ edge j i :=
  dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _

theorem base_le_edge (j i : ℕ) : base j ≤ edge j i :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem edge_mono (j : ℕ) : Monotone (edge j) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [edge_succ]
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem edge_double {j : ℕ} (hj : 1 ≤ j) (i : ℕ) : 2 * edge j i ≤ edge j (i+1) := by
  rw [edge_succ, mul_comm 2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)

private lemma sq_small (j : ℕ) : j^2 ≤ 2 * 2^j := by
  by_cases h : j < 3
  · interval_cases j <;> decide
  induction j, le_of_not_gt h using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith [ih (by omega)]

private def bits (j : ℕ) := 2 ^ (2 ^ (j+4) : ℕ)

private lemma log_room (j : ℕ) : j * cap j ≤ bits j := by
  refine le_trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) ?_
  unfold cap bits
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_add, show (2:ℕ)^4 = 16 by decide]
  have := sq_small j
  have := Nat.lt_two_pow_self (n := j)
  omega

theorem room (j : ℕ) : edge j (cap j) ≤ Nat.sqrt (P (j+1)) := by
  have he : bits (j+1) = bits j * bits j := by
    unfold bits
    rw [show j+1+4 = j+4+1 by omega, pow_succ 2 (j+4), mul_two, pow_add]
  have hb : 6 ≤ bits j := by
    have := Critical.exponent_bound j
    unfold bits
    omega
  have h := log_room j
  apply Nat.le_sqrt.mpr
  rw [← sq]
  change ((2 ^ bits j)^2 * (2 ^ j)^(cap j))^2 ≤ (2:ℕ)^bits (j+1)
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, he]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem room_double {j i : ℕ} (hi : i ≤ cap j) :
    2 * edge j i ≤ base (j+1) := by
  have h : edge j i ≤ P (j+1) :=
    ((edge_mono j hi).trans (room j)).trans (Nat.sqrt_le_self _)
  rw [base, sq]
  exact Nat.mul_le_mul (P_gt _) h

theorem base_strict : StrictMono base := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := room_double (j := j) (Nat.zero_le _)
  rw [edge_zero] at h
  have := base_pos j
  omega

theorem stage_of_time {J n : ℕ} (hn : base J ≤ n) :
    ∃ j ≥ J, base j ≤ n ∧ n < base (j+1) := by
  have hex : ∃ i, n < base i := (base_strict.tendsto_atTop.eventually (eventually_gt_atTop n)).exists
  have hgt : J < Nat.find hex :=
    lt_of_not_ge fun h => (Nat.find_spec hex).not_ge ((base_strict.monotone h).trans hn)
  refine ⟨Nat.find hex - 1, by omega, le_of_not_gt (Nat.find_min hex (by omega)), ?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ Nat.find hex by omega)]
  exact Nat.find_spec hex

end StationaryWords.Walks.WeightMatch
