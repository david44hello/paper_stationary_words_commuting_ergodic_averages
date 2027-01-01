-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchGeneric
public import StationaryWords.WeightMatchCorrelation
@[expose] public section

noncomputable section
namespace StationaryWords.Walks
open MeasureTheory Filter Topology

namespace WeightMatch

/-- Both signs occur in every sufficiently late stage for almost every
sample. At the end of either block the earlier prefix costs at most 2/2^j. -/
theorem Lists.extremes {ν : Law} (L : Lists ν) :
    ∀ᵐ z ∂ν, Extremes (correlation L.word z) 1 := by
  have hpow : Tendsto (fun j : ℕ => 2 / (2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ht : Tendsto (fun j : ℕ => 1 - 2 * L.η j - 2 / (2:ℝ)^j) atTop (𝓝 1) := by
    simpa using ((L.η_limit.const_mul 2).const_sub 1).sub hpow
  filter_upwards [L.cover] with z hz
  have hu : ∀ᶠ n in atTop, correlation L.word z n ≤ 1 :=
    (eventually_gt_atTop 0).mono fun n hn => (abs_le.mp (correlation_bound _ _ hn)).2
  have hl : ∀ᶠ n in atTop, -1 ≤ correlation L.word z n :=
    (eventually_gt_atTop 0).mono fun n hn => (abs_le.mp (correlation_bound _ _ hn)).1
  have upper : IsBoundedUnder (· ≤ ·) atTop (correlation L.word z) := ⟨1,hu⟩
  have lower : IsBoundedUnder (· ≥ ·) atTop (correlation L.word z) := ⟨-1,hl⟩
  refine ⟨le_antisymm (limsup_le_of_le lower.isCoboundedUnder_le hu) ?_,
    le_antisymm ?_ (le_liminf_of_le upper.isCoboundedUnder_ge hl)⟩
  · apply le_limsup_of_le upper
    intro B hB
    obtain ⟨N,hN⟩ := eventually_atTop.mp hB
    apply le_of_tendsto ht
    filter_upwards [hz,eventually_ge_atTop (N+1)] with j hj hj'
    obtain ⟨n,hn,he⟩ := L.matching_time (by omega) hj
    exact he.trans (hN n (by omega))
  · apply liminf_le_of_le lower
    intro B hB
    obtain ⟨N,hN⟩ := eventually_atTop.mp hB
    apply ge_of_tendsto ht.neg
    filter_upwards [hz,eventually_ge_atTop (N+1)] with j hj hj'
    obtain ⟨n,hn,he⟩ := L.matching_time (by omega) (hj.opp (L.closed j))
    rw [correlation_flip] at he
    exact (hN n (by omega)).trans (by simpa only [neg_neg] using neg_le_neg he)

end WeightMatch

/-- The deterministic word of Theorem 4.2. The word is chosen before
the sample and works almost surely for both correlation limits. -/
theorem weight_match {μ : WalkLaw} (hp : CriticalPath 2 μ)
    (hw : Ergodic shift (sceneryLaw μ)) :
    ∃ w : Word, Generic w (sceneryLaw μ) ∧
      (∀ᵐ z ∂sceneryLaw μ, Extremes (correlation w z) 1) := by
  have : IsProbabilityMeasure μ := hp.1
  obtain ⟨L⟩ := WeightMatch.make_lists hp hw
  exact ⟨L.word, L.generic, L.extremes⟩

end StationaryWords.Walks
