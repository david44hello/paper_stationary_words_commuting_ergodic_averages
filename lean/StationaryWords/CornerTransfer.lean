-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CornerAction
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {k : ℕ}

theorem measurable_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {P : X → Y → Prop}
    (hp : MeasurableSet {x : X × Y | P x.1 x.2}) :
    MeasurableSet {x | ∀ᵐ y ∂μ, P x y} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun
    (show Measurable (fun x => μ {y | ¬ P x y}) from
      measurable_measure_prodMk_left hp.compl) measurable_const

theorem cornerTerm_event (p : Fields.Params k) (u : ℕ → Lattice k)
    (z : Fields.Base k) : MeasurableSet
      {a | Tendsto (mean (cornerTerm p u z a)) atTop (𝓝 0)} := by
  apply measurableSet_tendsto (𝓝 0) (f := fun N a => mean (cornerTerm p u z a) N)
  intro N
  unfold mean cornerTerm
  fun_prop

theorem measurable_from_name (p : Fields.Params k) (u : ℕ → Lattice k) :
    MeasurableSet {z | ∀ᵐ D ∂fair (Lattice k), Tendsto (mean (cornerTerm p u z
      (fun n => sign (D (u n))))) atTop (𝓝 0)} := by
  apply measurable_section
  apply measurableSet_tendsto (𝓝 0) (f := fun N (x : Fields.Base k × Field k) =>
    mean (cornerTerm p u x.1 (fun n => sign (x.2 (u n)))) N)
  intro N
  have hs : Measurable sign := measurable_of_countable _
  unfold mean cornerTerm Fields.originalProduct
  fun_prop

private theorem prediction_limit (p : Fields.Params k) (u : ℕ → Lattice k)
    (z : Fields.Base k) (D : Fields.Axes k)
    (h : Tendsto (mean (cornerTerm p u z (fun n => Fields.axialProduct D (u n))))
      atTop (𝓝 0)) :
    Tendsto (Fields.Moving.prediction p z D 1 u) atTop (𝓝 0) := by
  have hc := (Complex.continuous_ofReal.tendsto _).comp h
  rw [Complex.ofReal_zero] at hc
  have ht := hc.const_mul (Fields.Moving.scale p : ℂ)
  rw [mul_zero] at ht
  refine ht.congr fun N => ?_
  rw [Fields.Moving.prediction_eq]
  simp only [Function.comp_apply, mean,Fields.avg,Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  congr 2
  apply Finset.sum_congr rfl
  intro n _
  unfold cornerTerm Fields.Moving.weights
  split <;> simp [mul_comm]

/-- For each fixed path, sample the auxiliary arrays last. After the
axial prediction tends to zero, the centered fluctuations contribute
a null sequence. -/
theorem transfer_prediction (p : Fields.Params k) (u : ℕ → Lattice k)
    (hu : Fields.InLayer u) {ν : Measure (Fields.Base k)}
    (hb : ∀ᵐ z ∂ν, ∀ i t, |z i t| ≤ 1)
    (hc : ∀ᵐ z ∂ν, ∀ᵐ D ∂Fields.axesLaw k, Tendsto (mean (cornerTerm p u z
      (fun n => Fields.axialProduct D (u n)))) atTop (𝓝 0)) :
    ∀ᵐ y ∂Fields.flatLaw p ν, Fields.Cancels 1 u y := by
  apply Fields.Moving.transfer p ν _ (Fields.Moving.measurable_cancels 1 u)
  filter_upwards [hb,hc] with z hz h
  filter_upwards [h] with D hD
  filter_upwards [Fields.Moving.centered_aux p u hu z hz D 1 (by intro n _; simp)] with w hw
  simpa only [sub_add_cancel, zero_add, Fields.Cancels] using
    hw.add (prediction_limit p u z D hD)

theorem measurable_corner_path :
    MeasurableSet {x : Increments (Lattice k) × Field k |
      Fields.Cancels 1 (position x.1) x.2} := by
  apply measurableSet_tendsto (𝓝 0) (f := fun N (x : Increments (Lattice k) × Field k) =>
    Fields.movingAvg 1 (position x.1) x.2 N)
  intro N
  have hm : Measurable (fun x : Field k × Lattice k => x.1 x.2) :=
    measurable_from_prod_countable_left fun t => measurable_pi_apply t
  have hy (n : ℕ) (hn : 1 ≤ n) : Measurable (fun x : Increments (Lattice k) × Field k =>
      Fields.Y (position x.1 n) n x.2) := by
    have hs : Measurable sign := measurable_of_countable _
    simp only [← corner_as_Y _ hn,corner]
    refine Finset.measurable_fun_prod _ fun i _ =>
      hs.comp (hm.comp (measurable_snd.prodMk ?_))
    unfold position
    fun_prop
  unfold Fields.movingAvg Fields.avg
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun n hn => ?_) _
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    (hy n (Finset.mem_Icc.mp hn).1))

theorem corner_of_cancels {y : Field k} {u : ℕ → Lattice k} (hc : Fields.Cancels 1 u y) :
    Tendsto (mean fun n => corner y (u n) n) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto _).comp hc
  rw [Complex.zero_re] at h
  refine h.congr fun N => ?_
  have he : Fields.movingAvg 1 u y N =
      (mean (fun n => corner y (u n) n) N : ℂ) := by
    simp only [Fields.movingAvg,Fields.avg,mean,Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast,Pi.one_apply,one_mul]
    congr 1
    exact Finset.sum_congr rfl fun n hn => by rw [corner_as_Y _ (Finset.mem_Icc.mp hn).1]
  simp only [Function.comp_apply, he, Complex.ofReal_re]

end StationaryWords.Walks.Jumps
