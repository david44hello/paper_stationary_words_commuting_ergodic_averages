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

private theorem bottom_return_height (b : Schedule) (r : Residues) :
    (up b)^[height b r] (r,0) = (rotate r,0) ∧
    ∀ j < height b r, ((up b)^[j] (r,0)).2 = 0 → j = 0 := by
  have hpos := Suspension.height_pos b r
  have hle := Suspension.height_le b r
  rcases (show height b r = 1 ∨ height b r = 2 by omega) with h | h
  · rw [h]
    constructor
    · change up b (r,0) = (rotate r,0)
      simp [up, h]
    · intro j hj _
      omega
  · rw [h]
    have hfirst : up b (r,0) = (r,1) := by
      simp [up, h]
    constructor
    · change up b (up b (r,0)) = (rotate r,0)
      rw [hfirst]
      simp [up, h]
    · intro j hj hz
      rcases (show j = 0 ∨ j = 1 by omega) with hj0 | hj1
      · exact hj0
      · subst j
        change (up b (r,0)).2 = 0 at hz
        simp [hfirst] at hz

theorem bottom_return (b : Schedule) (s : Residues) (n : ℕ) :
    (up b)^[duration b s n] (s,0) = (rotate^[n] s,0) ∧
    ∀ k < duration b s n, ((up b)^[k] (s,0)).2 = 0 →
      ∃ m < n, (up b)^[k] (s,0) = (rotate^[m] s,0) ∧ k = duration b s m := by
  induction n with
  | zero =>
    simp [duration]
  | succ n ih =>
    have hd : duration b s (n+1) =
        duration b s n + height b (rotate^[n] s) := by
      unfold duration
      rw [Finset.sum_range_succ]
    have hshift (j : ℕ) :
        (up b)^[duration b s n + j] (s,0) =
          (up b)^[j] (rotate^[n] s,0) := by
      rw [Nat.add_comm (duration b s n) j, Function.iterate_add_apply, ih.1]
    obtain ⟨hret, hzero⟩ := bottom_return_height b (rotate^[n] s)
    rw [hd]
    constructor
    · rw [hshift, Function.iterate_succ_apply' rotate n s]
      exact hret
    · intro k hk hbot
      by_cases hlt : k < duration b s n
      · obtain ⟨m, hm, he, ht⟩ := ih.2 k hlt hbot
        exact ⟨m, Nat.lt_succ_of_lt hm, he, ht⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
        rw [hshift] at hbot
        have hj : j < height b (rotate^[n] s) := by omega
        have hj0 := hzero j hj hbot
        subst j
        exact ⟨n, Nat.lt_succ_self n, ih.1, rfl⟩

end StationaryWords.Shift
