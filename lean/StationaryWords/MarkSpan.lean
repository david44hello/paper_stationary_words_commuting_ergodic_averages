-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Markers
public import StationaryWords.Suspension
public import StationaryWords.Odometer
public import StationaryWords.Schedule
public import StationaryWords.NameOrbit
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
namespace Markers
end Markers
open Markers

private def spanExp (l : ℕ) : ℕ := 2 ^ ((l + 2) * 2 ^ (l + 5) - 1)

private theorem exp_pos (l : ℕ) : 1 ≤ (l + 2) * 2 ^ (l + 5) := by
  have h1 : 1 ≤ l + 2 := by omega
  have h2 : 1 ≤ 2 ^ (l + 5) := Nat.one_le_two_pow
  exact Nat.mul_le_mul h1 h2

private theorem spanExp_pos (l : ℕ) : 1 ≤ spanExp l := by
  dsimp [spanExp]
  exact Nat.one_le_two_pow

private theorem period_succ_eq_sq (l : ℕ) : period (l + 1) = (2 ^ spanExp l) ^ 2 := by
  dsimp [period, spanExp]
  have h1 : 1 ≤ (l + 2) * 2 ^ (l + 5) := exp_pos l
  have h0 : (l + 1 + 1) * 2 ^ (l + 1 + 4) = (l + 2) * 2 ^ (l + 5) := by
    have ha : l + 1 + 1 = l + 2 := by omega
    have hb : l + 1 + 4 = l + 5 := by omega
    rw [ha, hb]
  have h2 : (l + 2) * 2 ^ (l + 5) = ((l + 2) * 2 ^ (l + 5) - 1) + 1 :=
    (Nat.sub_add_cancel h1).symm
  conv_lhs => rw [h0, h2, pow_succ]
  rw [← pow_mul]

private theorem span_eq_pow (l : ℕ) : span l = 2 ^ (spanExp l - 1) := by
  dsimp [span]
  rw [period_succ_eq_sq l]
  have hsqrt : Nat.sqrt ((2 ^ spanExp l) ^ 2) = 2 ^ spanExp l := by
    rw [sq]
    exact Nat.sqrt_eq (2 ^ spanExp l)
  rw [hsqrt]
  have hu : spanExp l = (spanExp l - 1) + 1 := (Nat.sub_add_cancel (spanExp_pos l)).symm
  conv_lhs => rw [hu, pow_succ]
  exact Nat.mul_div_cancel (2 ^ (spanExp l - 1)) (by omega)

private theorem period_exp_le (l : ℕ) : 2 ^ ((l + 1) * 2 ^ (l + 4)) ≤ spanExp l - 1 := by
  dsimp [spanExp]
  set A := (l + 1) * 2 ^ (l + 4)
  have hA1 : 1 ≤ A := Nat.mul_le_mul (by omega : 1 ≤ l + 1) Nat.one_le_two_pow
  have hB : A + 2 ≤ (l + 2) * 2 ^ (l + 5) := by
    have hpow : 2 ^ (l + 5) = 2 ^ (l + 4) * 2 := by rw [pow_succ]
    have h24 : 2 ≤ 2 ^ (l + 4) := by
      calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ (l + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hpow]
    dsimp [A]
    nlinarith
  have hsub : A + 1 ≤ (l + 2) * 2 ^ (l + 5) - 1 := by omega
  have hpow_le : 2 ^ (A + 1) ≤ 2 ^ ((l + 2) * 2 ^ (l + 5) - 1) :=
    Nat.pow_le_pow_right (by omega) hsub
  have hA_pow : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have htwo : 2 ^ A + 1 ≤ 2 ^ (A + 1) := by
    rw [pow_succ]
    omega
  omega

theorem span_spec (l : ℕ) : 0 < span l ∧ period l ∣ span l ∧
    span l ∣ period (l+1) ∧ (2*span l)^2 = period (l+1) := by
  have hspan : span l = 2 ^ (spanExp l - 1) := span_eq_pow l
  have hper1 : period (l + 1) = (2 ^ spanExp l) ^ 2 := period_succ_eq_sq l
  have htwo_span : 2 * span l = 2 ^ spanExp l := by
    rw [hspan]
    have hu : spanExp l = (spanExp l - 1) + 1 := (Nat.sub_add_cancel (spanExp_pos l)).symm
    conv_rhs => rw [hu, pow_succ]
    exact mul_comm 2 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hspan]
    exact Nat.two_pow_pos _
  · dsimp [period]
    rw [hspan]
    exact pow_dvd_pow 2 (period_exp_le l)
  · rw [hspan, hper1, ← pow_mul]
    apply pow_dvd_pow 2
    have hu : 1 ≤ spanExp l := spanExp_pos l
    omega
  · rw [htwo_span, hper1]

end StationaryWords.Shift
