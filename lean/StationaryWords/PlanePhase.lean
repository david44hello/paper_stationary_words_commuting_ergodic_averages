-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PlaneDecay
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
open ProbabilityTheory

variable {k q : ℕ} [NeZero q] {μ : Measure (Env k)} [IsProbabilityMeasure μ]

/-- The extra cyclic coordinate costs a factor at most one in each
correlation. The uniform initial phase permits recovery at phase zero. -/
theorem phase_decay (d : Fin k → ℤ)
    (hc : Tendsto (fun n : ℕ => ∫ s, value s * value ((evolve d)^[n] s) ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ s, masked q s * masked q ((rot q d)^[n] s)
      ∂(uniformOn univ).prod μ) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ (by simpa only [norm_zero] using hc.norm)
  intro n
  let f (a : ZMod q) := if a = 1 ∧ a + n = 1 then (1:ℝ) else 0
  let g (s : Env k) := value s * value ((evolve d)^[n] s)
  have he (s : ZMod q × Env k) : masked q s * masked q ((rot q d)^[n] s) = f s.1 * g s.2 := by
    rcases s with ⟨a,s⟩
    rw [phase_iterate]
    by_cases ha : a = 1 <;> by_cases hb : a + n = 1 <;>
      simp only [masked, f, g, if_pos, if_neg, ha, and_self, true_and, false_and,
        zero_mul,one_mul,mul_zero] <;> simp_all
  simp_rw [he]
  rw [integral_prod_mul,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  simpa using norm_integral_le_of_norm_le_const
    (μ := uniformOn univ) (C := (1:ℝ)) (f := f) (Eventually.of_forall fun a => by
      unfold f; split <;> simp)

theorem measurable_mean (d : Fin k → ℤ) (h : Measurable (evolve d)) (N : ℕ) :
    Measurable (fun z => mean (fun n => masked q ((rot q d)^[n] z)) N) := by
  have hr : Measurable (rot q d) := (measurable_of_countable _).prodMap h
  exact (Finset.measurable_fun_sum _ (fun n _ => measurable_masked.comp
    (hr.iterate n))).div_const _

theorem zero_phase (d : Fin k → ℤ)
    (ho : ∀ n : ℕ, ∀ s : Env k, value ((evolve d)^[n] s) = signal d n s)
    (h : ∀ᵐ p ∂(uniformOn univ).prod μ,
      Tendsto (mean fun n => masked q ((rot q d)^[n] p)) atTop (𝓝 0)) :
    ∀ᵐ s ∂μ, Tendsto (mean fun n => if Allowed q n then signal d n s else 0) atTop (𝓝 0) := by
  have hs := ae_iff_of_countable.mp (Measure.ae_ae_of_ae_prod h) 0 (by simp [uniformOn_univ])
  filter_upwards [hs] with s hlim
  have he (n : ℕ) : ((n : ZMod q) = 1) ↔ Allowed q n := by
    simpa only [Int.cast_natCast,Int.cast_one,Allowed] using
      ZMod.intCast_eq_intCast_iff n 1 q
  simpa only [phase_iterate,masked,zero_add,he,ho] using hlim

end StationaryWords.Fields.Planes
