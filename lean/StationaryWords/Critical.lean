-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalWords
public import StationaryWords.CriticalCounts
public import StationaryWords.CriticalScale
@[expose] public section

noncomputable section
namespace StationaryWords.Walks
open MeasureTheory Filter

namespace Critical

theorem scaled_lower {g : Waves} (hg : Ramps g) {c : Increments ℤ} {j : ℕ}
    (hj : 1 ≤ j) (h : Fits g c j) : 1 / 2 ≤ scaledVisits c 0 (period j) := by
  have hcount : (period j : ℝ) ≤
      2 * ((visits c 0 (period j) : ℝ) * 2^j) := by exact_mod_cast fit_lower hg hj h
  have hlog := (loglog_window (le_refl (period j))
    (Nat.le_of_dvd (odometer_period_pos (j+1)) (nested_periods (Nat.le_succ j)))).1
  unfold scaledVisits
  apply (le_div_iff₀ (by exact_mod_cast odometer_period_pos j : 0 < (period j : ℝ))).mpr
  exact le_trans (by linarith : 1 / 2 * (period j : ℝ) ≤ (visits c 0 (period j) : ℝ) * 2^j)
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))

theorem scaled_upper {g : Waves} (hg : Ramps g) {c : Increments ℤ}
    (h : ∀ᶠ j in atTop, Fits g c j) :
    ∀ᶠ N in atTop, ∀ z : ℤ, scaledVisits c z N ≤ 2048 := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (period J)] with N hN
  obtain ⟨j,hj,hlo,hhi⟩ := period_window hN
  intro z
  obtain ⟨hl,hu⟩ := loglog_window hlo hhi.le
  have hc := fit_upper hg (hJ (j+1) (by omega)) hlo hhi.le z
  calc
    scaledVisits c z N = (visits c z N : ℝ) / N * Real.log (Real.log N) := by
      rw [scaledVisits, div_mul_eq_mul_div]
    _ ≤ 64 / (2:ℝ)^j * (32 * 2^j) :=
      mul_le_mul hc hu (le_trans (by positivity) hl) (by positivity)
    _ = 2048 := by field_simp; ring

/-- The lower bound holds along the periods. The upper bound
is uniform in the site and applies at every sufficiently large time. -/
theorem rate_of_fits {g : Waves} (hg : Ramps g) {c : Increments ℤ}
    (h : ∀ᶠ j in atTop, Fits g c j) : CriticalRate c := by
  let lo (N : ℕ) := (scaledVisits c 0 N : EReal)
  let hi (N : ℕ) := ⨆ z : ℤ, (scaledVisits c z N : EReal)
  have hup (f : ℕ → EReal) : atTop.IsBoundedUnder (· ≤ ·) f :=
    ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  have hdown (f : ℕ → EReal) : atTop.IsCoboundedUnder (· ≤ ·) f :=
    isCoboundedUnder_le_of_le _ (x := ⊥) fun _ => bot_le
  have hpos : ((1/2:ℝ) : EReal) ≤ limsup lo atTop := by
    apply le_limsup_of_le (hup lo)
    intro B hB
    obtain ⟨M, hM⟩ := eventually_atTop.mp hB
    obtain ⟨j,hj,hj'⟩ := (h.and (eventually_ge_atTop (M+1))).exists
    have hp := index_lt_period j
    exact (EReal.coe_le_coe_iff.mpr (scaled_lower hg (by omega) hj)).trans
      (hM (period j) (by omega))
  have hfinite : limsup hi atTop ≤ ((2048:ℝ) : EReal) := by
    apply limsup_le_of_le (hdown hi)
    filter_upwards [scaled_upper hg h] with N hN
    exact iSup_le fun z => EReal.coe_le_coe_iff.mpr (hN z)
  have hle : limsup lo atTop ≤ limsup hi atTop := by
    refine limsup_le_limsup ?_ (hdown lo) (hup hi)
    exact Eventually.of_forall fun N => le_iSup (fun z => (scaledVisits c z N : EReal)) 0
  exact ⟨lt_of_lt_of_le (EReal.coe_pos.mpr (by norm_num)) hpos, hle,
    lt_of_le_of_lt hfinite (EReal.coe_lt_top _)⟩

end Critical

/-- Lemma 4.1. The increment law of the smoothed waves on the dyadic
odometer has the required return rate and uniform scenery approximation. -/
theorem critical_path : claimCriticalPath := by
  obtain ⟨σ,hσ⟩ := Critical.exists_odometer
  obtain ⟨g,hg⟩ := Critical.exists_ramps
  have h := Critical.process_fits hσ hg
  refine ⟨σ.map (Critical.process g), ?_, Critical.process_ergodic hσ g, ?_,
    Critical.approximation_of_fits hg h⟩
  · exact (Measure.isProbabilityMeasure_map_iff (Critical.measurable_process g).aemeasurable).mpr hσ.1
  · exact (Critical.process_bounded hσ hg).and (h.mono fun _ => Critical.rate_of_fits hg)

end StationaryWords.Walks
