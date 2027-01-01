-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.RampProb
public import StationaryWords.RampTail
public import StationaryWords.Odometer
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped ENNReal

/-- A single Borel–Cantelli argument, indexed by the higher ramp itself,
controls all shorter windows simultaneously. -/
theorem eventually_no_high_ramp {σ : Measure Residues} (hσ : Odometer σ)
    {g : Waves} (hg : Ramps g) :
    ∀ᵐ s ∂σ, ∀ᶠ j in atTop, ∀ r > j,
      s ∉ hitRamp g r (Nat.sqrt (period (j+1)) + 1) := by
  let E (r : ℕ) := if r = 0 then (∅ : Set Residues) else
    hitRamp g r (Nat.sqrt (period r) + 1)
  have hsum : (∑' r, σ (E r)) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (lt_top_iff_ne_top.mpr summable_ramp_windows)
    intro r
    by_cases h : r = 0
    · have he : E r = ∅ := ite_eq_left h
      rw [he, measure_empty]
      exact bot_le
    · rw [show E r = hitRamp g r (Nat.sqrt (period r) + 1) from ite_eq_right h]
      exact hitRamp_bound hσ hg (by omega : 1 ≤ r) _
  filter_upwards [ae_eventually_notMem hsum] with s hs
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop J] with j hj
  intro r hr h
  apply hJ r (by omega)
  rw [show E r = hitRamp g r (Nat.sqrt (period r) + 1) from ite_eq_right (by omega : r ≠ 0)]
  obtain ⟨t,ht,hn⟩ := h
  have hle : period (j+1) ≤ period r :=
    Nat.le_of_dvd (odometer_period_pos r) (nested_periods hr)
  exact ⟨t, lt_of_lt_of_le ht (Nat.succ_le_succ (Nat.sqrt_le_sqrt hle)), hn⟩

/-- Equation (shortwalk), including every length in the window. -/
theorem short_walk {σ : Measure Residues} (hσ : Odometer σ)
    {g : Waves} (hg : Ramps g) :
    ∀ᵐ s ∂σ, ∀ᶠ j in atTop, ∀ n ≤ Nat.sqrt (period (j+1)),
      displacement g s n = totalHeight g j (s j+n) - totalHeight g j (s j) := by
  filter_upwards [hσ.2.1, eventually_no_high_ramp hσ hg] with s hs he
  filter_upwards [he, eventually_ge_atTop 1] with j hj hj'
  intro n hn
  refine approx_displacement hs hj' (fun t _ hr => hs.rotate_iterate hr t) ?_
  rintro r hr ⟨t,ht,hne⟩
  exact hj r hr ⟨t, by omega, hne⟩

end StationaryWords.Shift
