-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

private def selectedAfter (r : ℕ) := max (r + 2) (Nat.log 2 (period (r + 1)))

private def sparseLevel : ℕ → ℕ
  | 0 => 1
  | i+1 => selectedAfter (sparseLevel i) + 1

/-- The large periods do not obstruct a choice of interleaved indices. -/
theorem schedule_exists : ∃ b, Interleaved b := by
  refine ⟨⟨sparseLevel, fun i => selectedAfter (sparseLevel i)⟩, ?_⟩
  intro i
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 ≤ sparseLevel i
    cases i with
    | zero => exact le_rfl
    | succ i => exact Nat.succ_le_succ (Nat.zero_le _)
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  · exact Nat.lt_succ_self _
  · exact (le_max_right _ _).trans (Nat.lt_two_pow_self).le

theorem nested_periods {r j : ℕ} (hrj : r ≤ j) : period r ∣ period j := by
  apply pow_dvd_pow
  gcongr

theorem reduce_residue {s : Residues} (h : coherent s) {r j : ℕ} (hr : 1 ≤ r)
    (hrj : r ≤ j) : s j % period r = s r := by
  induction j, hrj using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (h.2 _ hr).1
  | succ j hj ih =>
    rw [← Nat.mod_mod_of_dvd (s (j+1)) (nested_periods hj), (h.2 j (hr.trans hj)).2, ih]

theorem reduce_increment (g : Waves) {s : Residues} (h : coherent s) {r j : ℕ} (hr : 1 ≤ r)
    (hrj : r ≤ j) : increment g r (s j) = increment g r (s r) := by
  unfold increment
  rw [Nat.add_mod (s j), Nat.add_mod (s r) 1, reduce_residue h hr hrj,
    Nat.mod_eq_of_lt (h.2 _ hr).1]

end StationaryWords.Shift
