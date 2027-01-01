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
theorem tracking_large {μ : Measure State} [IsProbabilityMeasure μ] {P : ℕ → State → Prop}
    (hm : ∀ j, MeasurableSet {p | P j p})
    (hp : ∀ᵐ p ∂μ, ∀ᶠ j in atTop, P j p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∃ E : Set State, MeasurableSet E ∧ 1-δ ≤ μ.real E ∧ ∀ p ∈ E, P j p := by
  let f : ℕ → State → ℝ := fun j =>
    ({p | P j p} : Set State).indicator (fun _ => (1 : ℝ))
  have hlim : Tendsto (fun j => ∫ p, f j p ∂μ) atTop
      (𝓝 (∫ _p : State, (1 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    all_goals try exact integrable_const (1 : ℝ)
    · intro j
      exact (measurable_const.indicator (hm j)).aestronglyMeasurable
    · intro j
      refine Eventually.of_forall fun p => ?_
      by_cases h : P j p <;> simp [f, Set.indicator, h]
    · filter_upwards [hp] with p hp'
      apply tendsto_const_nhds.congr'
      filter_upwards [hp'] with j hj
      simp [f, Set.indicator, hj]
  have hreal (j : ℕ) : (∫ p, f j p ∂μ) = μ.real {p | P j p} := by
    dsimp only [f]
    rw [integral_indicator (hm j), setIntegral_const, smul_eq_mul, mul_one]
  have hr : Tendsto (fun j => μ.real {p | P j p}) atTop (𝓝 1) := by
    simpa [hreal] using hlim
  filter_upwards [hr.eventually (eventually_gt_nhds (sub_lt_self (1 : ℝ) hδ))]
    with j hj
  exact ⟨{p | P j p}, hm j, le_of_lt hj, fun _ h => h⟩

end StationaryWords.Shift
