-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MovingConditional
public import StationaryWords.MovingSufficient
public import StationaryWords.MovingNecessary
public import StationaryWords.MovingEven

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

/-! Passing from the sampler to the heavy-visit criterion. We first remove
the centered auxiliary fluctuations for each fixed bounded base name and
each fixed axial array. Only the axial sign average remains. -/

variable {k : ℕ}

namespace Moving

def prediction (p : Params k) (z : Base k) (D : Axes k) (a : ℕ → ℂ) (u : Path k) : ℕ → ℂ :=
  avg fun n => a n * movingMean p z D (u n) n

theorem measurable_movingAvg (a : ℕ → ℂ) (u : Path k) (N : ℕ) :
    Measurable (fun y => movingAvg a u y N) := by
  unfold movingAvg avg Y
  fun_prop

theorem measurable_cancels (a : ℕ → ℂ) (u : Path k) : MeasurableSet {y | Cancels a u y} :=
  measurableSet_tendsto (l := atTop) (𝓝 0) (measurable_movingAvg a u)

theorem measurable_diverges (u : Path k) : MeasurableSet {y | Diverges u y} :=
  (measurableSet_exists_tendsto (l := atTop) (measurable_movingAvg 1 u)).compl

/-- Fubini in the order base, axes, auxiliary arrays, followed by the
pushforward defining flatLaw. -/
theorem transfer (p : Params k) (ν : Measure (Base k)) (P : Field k → Prop)
    (hP : MeasurableSet {y | P y})
    (h : ∀ᵐ z ∂ν, ∀ᵐ D ∂axesLaw k, ∀ᵐ w ∂auxLaw k p.q, P (sample p z D w)) :
    ∀ᵐ y ∂flatLaw p ν, P y := by
  have := aux_probability p
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  rw [flatLaw, ae_map_iff (measurable_sample p).aemeasurable hP]
  let S := (fun x : Source k p.q => sample p x.1.1 x.1.2 x.2) ⁻¹' {y | P y}
  have hS : MeasurableSet S := measurable_sample p hP
  apply (Measure.ae_prod_iff_ae_ae hS).mpr
  apply (Measure.ae_prod_iff_ae_ae _).mpr h
  change MeasurableSet {x : Base k × Axes k |
    ∀ᵐ w ∂auxLaw k p.q, (x, w) ∈ S}
  simp only [ae_iff]
  exact measurableSet_eq_fun
    (show Measurable (fun x => (auxLaw k p.q) {w | (x, w) ∉ S}) from
      measurable_measure_prodMk_left hS.compl) measurable_const

/-- For almost every auxiliary draw, replacing the sampled products
by their conditional means changes the weighted average by a null sequence. -/
theorem centered_aux (p : Params k) (u : Path k) (hu : InLayer u)
    (z : Base k) (hz : ∀ i t, |z i t| ≤ 1) (D : Axes k) (a : ℕ → ℂ) (ha : UnitWeights a) :
    ∀ᵐ w ∂auxLaw k p.q, Tendsto
      (fun N => movingAvg a u (sample p z D w) N - prediction p z D a u N) atTop (𝓝 0) := by
  have := aux_probability p
  have hi := moving_independent p z D u hu
  let f (n : ℕ) (w : Aux k p.q) := if n = 0 then (0 : ℝ) else Y (u n) n (sample p z D w)
  have hm (n : ℕ) : Measurable (f n) := by
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [f, ite_eq_right hn]
      exact (measurable_X _).comp (moving_sample_measurable p z D)
  have hb (n : ℕ) (w) : |f n w| ≤ 1 := by
    unfold f
    split <;> simp [moving_abs_Y]
  filter_upwards [moving_centered _ f hm hi hb a ha] with w hw
  apply hw.congr'
  filter_upwards with N
  simp only [movingAvg, prediction, avg, ← sub_div, ← Finset.sum_sub_distrib]
  apply congrArg (· / (N : ℂ))
  apply Finset.sum_congr rfl
  intro n hn
  have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
  simp only [f, ite_eq_right hpos.ne', moving_integral p z hz D (u n) n hpos,
    Complex.ofReal_sub, mul_sub]

def scale (p : Params k) : ℝ := tau p * ((p.q / k : ℕ) : ℝ) / p.q

theorem scale_pos (p : Params k) : 0 < scale p := by
  have hk : 0 < k := by have := p.hk; omega
  have hq := hk.trans_le p.hq
  have hdiv := Nat.div_pos p.hq hk
  have ht := (moving_tau p).1
  unfold scale
  positivity

def weights (p : Params k) (z : Base k) (a : ℕ → ℂ) (u : Path k) (n : ℕ) : ℂ :=
  if Allowed p.q n then a n * originalProduct z (u n) ((n : ℤ) + p.r - 1) else 0

theorem weights_unit (p : Params k) (z : Base k) (hz : ∀ i t, |z i t| ≤ 1)
    (a : ℕ → ℂ) (ha : UnitWeights a) (u : Path k) : UnitWeights (weights p z a u) := by
  intro n hn
  unfold weights
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, originalProduct, Finset.abs_prod]
    refine (mul_le_of_le_one_left (by positivity) (ha n hn)).trans ?_
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hz i _)
  · simp

theorem prediction_eq (p : Params k) (z : Base k) (D : Axes k) (a : ℕ → ℂ) (u : Path k)
    (N : ℕ) :
    prediction p z D a u N = (scale p : ℂ) *
      avg (fun n => weights p z a u n * axialProduct D (u n)) N := by
  unfold prediction avg
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (· / (N : ℂ))
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : Allowed p.q n
  · simp only [weights, movingMean, ite_eq_left hn, scale, Complex.ofReal_mul]
    ring
  · simp [weights, movingMean, hn]

theorem prediction_one (p : Params k) (D : Axes k) (u : Path k) (N : ℕ) :
    prediction p 1 D 1 u N = (scale p : ℂ) *
      avg (fun n => if Allowed p.q n then (axialProduct D (u n) : ℂ) else 0) N := by
  rw [prediction_eq]
  congr 2
  funext n
  by_cases hn : Allowed p.q n <;> simp [weights, originalProduct, hn]

/-- The conditional error can be controlled on each fiber separately.
Neither stationarity nor entropy enters this transfer. -/
theorem sufficient (p : Params k) (u : Path k) (hu : InLayer u) (hh : HeavyVisits u)
    (ν : Measure (Base k)) (hz : ∀ᵐ z ∂ν, ∀ i t, |z i t| ≤ 1)
    (a : ℕ → ℂ) (ha : UnitWeights a) :
    ∀ᵐ y ∂flatLaw p ν, Cancels a u y := by
  apply transfer p ν _ (measurable_cancels a u)
  filter_upwards [hz] with z h
  filter_upwards [moving_sufficient p.hk u hu hh _ (weights_unit p z h a ha u)] with D hD
  filter_upwards [centered_aux p u hu z h D a ha] with w hw
  have hp : Tendsto (prediction p z D a u) atTop (𝓝 0) := by
    simpa only [← prediction_eq, mul_zero] using hD.const_mul (scale p : ℂ)
  simpa only [sub_add_cancel, zero_add, Cancels] using hw.add hp

theorem necessary (p : Params k) (u : Path k) (hu : InLayer u)
    (hs : SingleIntervals u) (hh : ¬ HeavyVisits u) :
    ∀ᵐ y ∂flatLaw p (Measure.dirac 1), Diverges u y := by
  apply transfer p _ _ (measurable_diverges u)
  rw [ae_dirac_eq, Filter.eventually_pure]
  filter_upwards [moving_necessary p u hu hs hh] with D hD
  filter_upwards [centered_aux p u hu 1 (by simp) D 1 (by intro n _; simp)] with w hw
  rintro ⟨v, hv⟩
  have hp : Tendsto (prediction p 1 D 1 u) atTop (𝓝 v) := by
    simpa only [sub_sub_cancel, sub_zero] using hv.sub hw
  have hl : (scale p : ℂ) ≠ 0 := by exact_mod_cast (scale_pos p).ne'
  apply hD
  refine ⟨v / scale p, (hp.div_const _).congr' ?_⟩
  filter_upwards with N
  rw [prediction_one, mul_div_cancel_left₀ _ hl]

end Moving

/-- Theorem 3.4 on the pushforward of the original three-factor sampler. -/
theorem movingcorner : claimMovingcorner := by
  intro k p u hu
  exact ⟨fun hh ν hν => Moving.sufficient p u hu hh ν hν.2.2.1, Moving.necessary p u hu⟩

end StationaryWords.Fields
