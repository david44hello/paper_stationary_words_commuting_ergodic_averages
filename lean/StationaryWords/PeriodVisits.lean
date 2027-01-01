-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SignMixing
public import StationaryWords.PeriodicCount
public import StationaryWords.ShortWalk
public import StationaryWords.CountWindows
public import StationaryWords.Spread
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open MeasureTheory Filter Topology

theorem period_growth (j : ℕ) : period j ≤ Nat.sqrt (period (j+1)) := by
  let a (k : ℕ) := (k+1) * 2^(k+4)
  have ha : a j < a (j+1) := by
    unfold a
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  apply Nat.le_sqrt.mpr
  rw [← sq]
  change (2^(2^a j : ℕ) : ℕ) ^ 2 ≤ 2^(2^a (j+1) : ℕ)
  rw [← pow_mul, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ha)

/-- The proportion of visits to a single displaced site is small.
The factor two in the periodic count allows a split at the period boundary. -/
theorem full_cycle_bound {g : Waves} {s : Residues} {j : ℕ} (hr : regularPeriod g j)
    (hs : ∀ m ≤ Nat.sqrt (period (j+1)),
      displacement g s m = totalHeight g j (s j+m) - totalHeight g j (s j))
    (z : ℤ) :
    (((Finset.range (period j)).filter fun m => displacement g s m = z).card : ℝ) /
      period j ≤ 64 / (2:ℝ)^j := by
  have hp := odometer_period_pos j
  let w := z + totalHeight g j (s j)
  have hcount : ((Finset.range (period j)).filter fun m => displacement g s m = z).card ≤
      2 * fullVisits g j w := by
    have ht := periodic_count (totalHeight g j) (period j) hp
      (height_periodic (dvd_refl _)) (s j) (period j) w
    rw [Nat.div_self hp] at ht
    refine le_trans (Finset.card_le_card ?_) ht
    intro n hn
    obtain ⟨h, he⟩ := Finset.mem_filter.mp hn
    rw [hs n ((Finset.mem_range.mp h).le.trans (period_growth j))] at he
    exact Finset.mem_filter.mpr ⟨h,sub_eq_iff_eq_add.mp he⟩
  have hp' : (0:ℝ) < period j := by exact_mod_cast hp
  apply (div_le_iff₀ hp').mpr
  calc
    _ ≤ 2 * (fullVisits g j w : ℝ) := by exact_mod_cast hcount
    _ ≤ 2 * (2 * (period j : ℝ) / 2^j) := mul_le_mul_of_nonneg_left (hr w) (by norm_num)
    _ = 4 / (2:ℝ)^j * period j := by ring
    _ ≤ _ := by gcongr; norm_num

/-- For weak mixing, it suffices to count along the full periods. -/
theorem period_visits {σ : Measure Residues} (hσ : Odometer σ)
    {g : Waves} (hg : Ramps g) (hr : ∀ᶠ j in atTop, regularPeriod g j) :
    Suspension.Signs.BaseVisits g σ period := by
  filter_upwards [short_walk hσ hg] with s hs
  intro D
  have hlim : Tendsto (fun j : ℕ => (D.card : ℝ) * 64 / (2 : ℝ)^j)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hs, hr] with j hj hj'
  exact counts_finset_bound (full_cycle_bound hj' hj) D

/-- The skew system in Section 5 exists, is invertible modulo null sets,
and has ergodic Cartesian square. -/
theorem construction : Construction := by
  apply Suspension.Signs.construction_of_period_visits
  intro σ b g hm
  exact period_visits hm.1 hm.2.2 (Eventually.of_forall (regular_period hm.2.2))

end StationaryWords.Shift
