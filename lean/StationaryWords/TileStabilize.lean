-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TileStep
public import StationaryWords.Uniform
public import StationaryWords.Correlation
public import StationaryWords.Markers
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem selection_stabilizes {μ : Measure State} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) {E : ℕ → Set State}
    (hm : ∀ j, MeasurableSet (E j))
    (hE : ∀ j, 1 - 2*tileTolerance ε (j+1) ≤ μ.real (E j)) :
    ∀ᵐ p ∂μ, ∀ᶠ j in atTop, p ∈ E j := by
  let f : ℕ → ℝ := fun j => 2 * tileTolerance ε (j+1)
  have hnonneg : ∀ j, 0 ≤ f j := by
    intro j
    exact mul_nonneg (by norm_num) (tileTolerance_pos hε (j+1)).le
  have hf : Summable f := by
    have hg := summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2 < 1)
    refine (hg.mul_left (2 * (min 1 ε / 2^7))).congr ?_
    intro j
    change 2 * (min 1 ε / 2^7) * (1/2 : ℝ)^j =
      2 * (min 1 ε / 2^(j+7))
    rw [pow_add, div_pow, one_pow]
    field_simp <;> ring
  have hbound (j : ℕ) : μ ((E j)ᶜ) ≤ ENNReal.ofReal (f j) := by
    rw [measure_compl (hm j) (measure_ne_top μ _), measure_univ]
    apply tsub_le_iff_right.mpr
    have hj := hE j
    change 1 - f j ≤ (μ (E j)).toReal at hj
    have hr : (1 : ℝ) ≤ f j + (μ (E j)).toReal := by
      linarith only [hj]
    have hr' := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_one, ENNReal.ofReal_add (hnonneg j) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ _)] at hr'
    exact hr'
  have hsum : (∑' j, μ ((E j)ᶜ)) < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hf]
    exact ENNReal.ofReal_lt_top
  have hbc : ∀ᵐ p ∂μ, ∀ᶠ j in atTop, p ∉ (E j)ᶜ := by
    apply ae_eventually_notMem
    first | exact hsum.ne | exact hsum
  simpa only [Set.mem_compl_iff, not_not] using hbc

end StationaryWords.Shift
