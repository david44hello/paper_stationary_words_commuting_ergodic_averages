-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PlanePhase
public import StationaryWords.LocalOrigins
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
open ProbabilityTheory

variable {k : ℕ} {π : Measure Plane} {ρ : Measure (Increments k)}

theorem prediction_signal (d : Fin k → ℤ) (p : Params k) (hr : p.r = 1)
    (c : Increments k) (hc : InLayer (walk c)) (x : PlaneTuple k) (D : Axes k) (N : ℕ) :
    Moving.prediction p (planeNames d x) D 1 (walk c) N =
      (Moving.scale p : ℂ) *
        (mean (fun n => if Allowed p.q n then signal d n (c,x,D) else 0) N : ℂ) := by
  rw [Moving.prediction_eq]
  unfold avg mean
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  congr 2
  apply Finset.sum_congr rfl
  intro n hn
  have hl := hc n (Finset.mem_Icc.mp hn).1
  by_cases he : Allowed p.q n
  · simp only [signal,Moving.weights,he,if_true,hr,Nat.cast_one,add_sub_cancel_right,
      plane_product d x hl,Pi.one_apply,one_mul,Complex.ofReal_mul]
    ring
  · simp [Moving.weights,he]

private theorem fiber_event {U Z : Type} [MeasurableSpace U] [MeasurableSpace Z]
    (m : Measure Z) [SFinite m] (P : U → Z → Prop)
    (hP : MeasurableSet {t : U × Z | P t.1 t.2}) :
    MeasurableSet {u | ∀ᵐ z ∂m, P u z} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun
    (show Measurable (fun u => m {z | ¬ P u z}) from measurable_measure_prodMk_left hP.compl)
    measurable_const

/-- Transfer along the actual sampling map, separately for each fixed path.
The auxiliary centered error is controlled by the same estimate as in 3.4. -/
theorem cancellation_of_signal (d : Fin k → ℤ) (p : Params k) (hr : p.r = 1)
    [IsProbabilityMeasure π] (hs : StationaryIncrements ρ)
    (h : ∀ᵐ s ∂envLaw ρ π, Tendsto
      (mean fun n => if Allowed p.q n then signal d n s else 0) atTop (𝓝 0)) :
    ∀ᵐ z ∂ρ.prod (flatLaw p (planeLaw d π)), Cancels 1 (walk z.1) z.2 := by
  have := planeLaw_probability d π
  have := flatLaw_probability p (planeLaw d π)
  have := aux_probability p
  have := axes_prob (k:=k)
  have := sample_prob (k:=k) (π:=π)
  apply LocalReturns.cancels_prod
  filter_upwards [Measure.ae_ae_of_ae_prod h,hs.2.2] with c hc hzero
  have hl := LocalReturns.walk_inLayer c hzero
  apply Moving.transfer p _ _ (Moving.measurable_cancels _ _)
  let P (z : Base k) (D : Axes k) (w : Aux k p.q) := Cancels 1 (walk c) (sample p z D w)
  have hm : MeasurableSet {z | ∀ᵐ D ∂axesLaw k, ∀ᵐ w ∂auxLaw k p.q, P z D w} :=
    fiber_event _ (fun z D => ∀ᵐ w ∂auxLaw k p.q, P z D w)
      (fiber_event _ (fun u : Base k × Axes k => P u.1 u.2)
        (measurable_sample p (Moving.measurable_cancels 1 (walk c))))
  rw [planeLaw, ae_map_iff (measurable_planeNames d).aemeasurable hm]
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with x hx
  have hz : ∀ i t, |planeNames d x i t| ≤ 1 := fun _ _ => (abs_sign_one _).le
  filter_upwards [hx] with D hD
  filter_upwards [Moving.centered_aux p _ hl _ hz D 1 (by intro n _; simp)] with w hw
  have ht : Tendsto (Moving.prediction p (planeNames d x) D 1 (walk c)) atTop (𝓝 0) := by
    have ht := (Complex.continuous_ofReal.tendsto _).comp hD
    simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero,← prediction_signal d p hr c hl x D]
      using ht.const_mul (Moving.scale p : ℂ)
  simpa only [P,Cancels, sub_add_cancel, zero_add] using hw.add ht

end StationaryWords.Fields.Planes
