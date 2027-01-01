-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Schedule
public import StationaryWords.RampMotion
public import StationaryWords.RampRoom
public import StationaryWords.RampBudget
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

/-- A later ramp moves only on an edge left unused by every earlier ramp. -/
theorem increment_disjoint {g : Waves} (hg : Ramps g) {s : Residues} (hs : coherent s)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : increment g j (s j) ≠ 0) :
    increment g i (s i) = 0 := by
  have hp : 1 ≤ j := by omega
  obtain ⟨h₁, h₂⟩ := ramp_room (fun _ hj' => wave_budget hg hj') hp
  rw [← reduce_increment g hs hi hij.le]
  exact (ramp_motion hg hp (hs.2 j hp).1 h₁ h₂).2 hj i (Finset.mem_Ico.mpr ⟨hi,hij⟩)

/-- In particular the infinite sum on the odometer has support of size at
most one, and no convention for nonsummable series is involved. -/
theorem jump_bound {g : Waves} (hg : Ramps g) {s : Residues} (hs : coherent s) :
    Summable (fun j : ℕ => if j = 0 then 0 else increment g j (s j)) ∧ |jump g s| ≤ 1 := by
  let f : ℕ → ℤ := fun j => if j = 0 then 0 else increment g j (s j)
  change Summable f ∧ |∑' j, f j| ≤ 1
  by_cases h : ∀ j, f j = 0
  · rw [show f = (fun _ => 0) from funext h]
    exact ⟨summable_zero, by simp⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hj0 : j ≠ 0 := by rintro rfl; simp [f] at hj
  have he : f j = increment g j (s j) := ite_eq_right hj0
  have hn : increment g j (s j) ≠ 0 := he ▸ hj
  have hu (i : ℕ) (hne : i ≠ j) : f i = 0 := by
    by_cases hi : i = 0
    · exact ite_eq_left hi
    rw [show f i = increment g i (s i) from ite_eq_right hi]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact increment_disjoint hg hs (by omega) hlt hn
    · by_contra hbad
      exact hn (increment_disjoint hg hs (by omega) hgt hbad)
  have hsum := hasSum_single j hu
  have hp : 1 ≤ j := by omega
  obtain ⟨h₁, h₂⟩ := ramp_room (fun _ hj' => wave_budget hg hj') hp
  rw [hsum.tsum_eq, he]
  exact ⟨hsum.summable, (ramp_motion hg hp (hs.2 j hp).1 h₁ h₂).1⟩

theorem clock_bound {b : Schedule} {g : Waves} (hg : Ramps g) {x : Base}
    (hx : coherent x.1) : |clock b g x| ≤ 1 := by
  unfold clock
  split
  · exact (jump_bound hg hx).2
  · norm_num

end StationaryWords.Shift
