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
theorem height_range {g : Waves} (hg : Ramps g) (j t : ℕ) :
    0 ≤ totalHeight g j t ∧ totalHeight g j t < (2:ℤ)^j := by
  induction j with
  | zero =>
    have hempty : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
    simp [totalHeight, hempty]
  | succ j ih =>
    have hp : 0 < period (j + 1) := by
      unfold period
      positivity
    have hbound : g (j + 1) (t % period (j + 1)) ≤ (2 : ℕ)^j := by
      rw [hg (j + 1) (by omega) _ (Nat.mod_lt t hp), Nat.add_sub_cancel]
      split
      · exact Nat.sub_le _ _
      · exact min_le_left _ _
    have hboundZ : (g (j + 1) (t % period (j + 1)) : ℤ) ≤ (2 : ℤ)^j := by
      exact_mod_cast hbound
    have hstep : totalHeight g (j + 1) t = totalHeight g j t +
        (g (j + 1) (t % period (j + 1)) : ℤ) := by
      unfold totalHeight
      rw [Finset.sum_Icc_succ_top] <;> omega
    rw [hstep, pow_succ]
    omega

theorem height_periodic {g : Waves} {j P : ℕ} (hP : period j ∣ P) (t : ℕ) :
    totalHeight g j (t + P) = totalHeight g j t := by
  unfold totalHeight
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hd : period r ∣ P :=
    dvd_trans (nested_periods (Finset.mem_Icc.mp hr).2) hP
  rw [Nat.add_mod t P (period r), Nat.mod_eq_zero_of_dvd hd,
    Nat.add_zero, Nat.mod_mod]

end StationaryWords.Shift
