-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PlaneData
public import StationaryWords.FiberPairs
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
open ProbabilityTheory

variable {k q : ℕ}

theorem abs_sign_one (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

theorem abs_value (s : Env k) : |value s| = 1 := by
  simp [value, axialProduct, abs_mul, Finset.abs_prod, abs_sign_one]

theorem abs_signal (d : Fin k → ℤ) (n : ℕ) (s : Env k) : |signal d n s| = 1 := by
  simp [signal, axialProduct, abs_mul, Finset.abs_prod, abs_sign_one]

theorem measurable_value : Measurable (value (k := k)) := by
  unfold value axialProduct
  fun_prop

theorem abs_masked (s : ZMod q × Env k) : |masked q s| ≤ 1 := by
  unfold masked
  split <;> simp [abs_value]

theorem measurable_masked [NeZero q] : Measurable (masked (k := k) q) := by
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (measurable_value.comp measurable_snd) measurable_const

theorem phase_preserving [NeZero q] :
    MeasurePreserving (fun a : ZMod q => a + 1) (uniformOn univ) (uniformOn univ) := by
  have hm := measurable_of_countable (fun a : ZMod q => a + 1)
  refine ⟨hm, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he : (fun b : ZMod q => b + 1) ⁻¹' {a} = {a - 1} := by
    ext b
    exact eq_sub_iff_add_eq.symm
  rw [he, uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton]

theorem phase_iterate (d : Fin k → ℤ) (n : ℕ) (a : ZMod q) (s : Env k) :
    (rot q d)^[n] (a,s) = (a + n,(evolve d)^[n] s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    simp [rot,add_assoc]

theorem mean_le_one (u : ℕ → ℝ) (h : ∀ n, |u n| ≤ 1) (N : ℕ) :
    |mean u N| ≤ 1 := by
  by_cases hn : N = 0
  · simp [hn,mean]
  rw [mean,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)),div_le_iff₀ (by positivity)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun n _ => h n).trans (by simp [Nat.card_Icc]))

/-- The phase extension reads the progression as an observable taking
three values. Two finite-measure indicator averages suffice. -/
theorem masked_limit [NeZero q] (hb : Words.Grids.IndicatorBirkhoff.{0})
    {μ : Measure (ZMod q × Env k)} [IsProbabilityMeasure μ] (d : Fin k → ℤ)
    (hp : MeasurePreserving (rot q d) μ μ) :
    ∀ᵐ z ∂μ, ∃ p, Tendsto (mean (fun n => masked q ((rot q d)^[n] z))) atTop (𝓝 p) := by
  let E (r : ℝ) := {s : ZMod q × Env k | masked q s = r}
  have h (r : ℝ) := hb _ μ inferInstance _ hp (E r)
    (measurableSet_eq_fun measurable_masked measurable_const) (measure_ne_top _ _)
  have he (s : ZMod q × Env k) :
      (E 1).indicator (fun _ => (1:ℝ)) s - (E (-1)).indicator (fun _ => (1:ℝ)) s =
        masked q s := by
    have hs : masked q s = 0 ∨ masked q s = 1 ∨ masked q s = -1 := by
      unfold masked
      split
      · exact Or.inr ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_value _))
      · exact Or.inl rfl
    rcases hs with h0|h0|h0 <;> norm_num [indicator,E,h0]
  filter_upwards [h 1,h (-1)] with z hz hz'
  obtain ⟨p,hp'⟩ := hz
  obtain ⟨r,hr⟩ := hz'
  refine ⟨p-r,(hp'.sub hr).congr' (Eventually.of_forall fun N => ?_)⟩
  simp only [mean, ← sub_div, ← Finset.sum_sub_distrib,he]

end StationaryWords.Fields.Planes
