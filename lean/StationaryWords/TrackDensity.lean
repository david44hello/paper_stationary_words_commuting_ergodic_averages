-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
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

theorem birkhoffSum_indicator_compl {T : State → State} {G : Set State} (N : ℕ) (p : State) :
    birkhoffSum T (Gᶜ.indicator (1 : State → ℝ)) N p =
      (((Finset.range N).filter fun n => T^[n] p ∉ G).card : ℝ) := by
  simp only [birkhoffSum, indicator_apply, Pi.one_apply, mem_compl_iff]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]

theorem tracking_density {μ : Measure State} [IsProbabilityMeasure μ] {T : State → State}
    (ht : Ergodic T μ) {G : Set State} (hG : MeasurableSet G) {δ : ℝ}
    (hδ : μ.real Gᶜ < δ) :
    ∀ᵐ p ∂μ, ∀ᶠ N in atTop,
      (((Finset.range N).filter fun n => T^[n] p ∉ G).card : ℝ) ≤ δ * N := by
  let g : State → ℝ := Gᶜ.indicator (1 : State → ℝ)
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hG.compl
  have hg_integral : ∫ y, g y ∂μ = μ.real Gᶜ := by
    simp only [g, integral_indicator_one hG.compl]
  filter_upwards [ht.ae_tendsto_birkhoffAverage hg_int] with p hp
  rw [hg_integral] at hp
  have hev : ∀ᶠ N : ℕ in atTop, birkhoffAverage ℝ T g N p < δ :=
    hp.eventually (gt_mem_nhds hδ)
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  simp only [birkhoffAverage, smul_eq_mul, g, birkhoffSum_indicator_compl] at hN
  have hmul : (N : ℝ)⁻¹ * (((Finset.range N).filter fun n => T^[n] p ∉ G).card : ℝ) * (N : ℝ) <
      δ * (N : ℝ) := mul_lt_mul_of_pos_right hN hNpos
  rw [mul_comm ((N : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), mul_one] at hmul
  exact le_of_lt hmul

end StationaryWords.Shift
