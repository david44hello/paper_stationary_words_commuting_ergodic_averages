-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FiberPairs
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ}
    {X : Model k R Y} {B C : Set Y} {i : Fin k}

theorem hit_measurable (X : Model k R Y) (hc : MeasurableSet C) (i : Fin k) (n : ℕ) :
    Measurable (fun y => hit X C i y (X.word y) n) := by
  have hm := (X.T i).measurable.iterate n
  exact Measurable.ite ((hm hc).inter (measurableSet_eq_fun
    (X.measurable_word.comp hm) ((measurable_shift _).comp X.measurable_word)))
    measurable_const measurable_const

theorem freq_mem (X : Model k R Y) (C : Set Y) (i : Fin k) (y : Y) (z : Word R) (N : ℕ) :
    freq X C i y z N ∈ Set.Icc (0:ℝ) 1 := by
  unfold freq
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => by unfold hit; split <;> norm_num)
      (Nat.cast_nonneg N)
  by_cases hn : N = 0
  · simp [hn]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ =>
    by unfold hit; split <;> norm_num).trans_eq (by simp)

theorem freq_mono (X : Model k R Y) (h : C ⊆ B) (i : Fin k) (y : Y) (z : Word R) (N : ℕ) :
    freq X C i y z N ≤ freq X B i y z N := by
  unfold freq
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine Finset.sum_le_sum fun n _ => ?_
  unfold hit
  split
  · rename_i hs
    rw [ite_eq_left (And.intro (h hs.1) hs.2)]
  · split <;> norm_num

private theorem match_integral (X : Model k R Y) (hc : MeasurableSet C) (i : Fin k) (N : ℕ) :
    (∫ y in C, freq X C i y (X.word y) N ∂X.μ) = matchRate X C i N := by
  have := X.prob
  have hi (n : ℕ) : Integrable (fun y => hit X C i y (X.word y) n) (X.μ.restrict C) := by
    apply Integrable.of_bound (hit_measurable X hc i n).aestronglyMeasurable 1
    exact Eventually.of_forall fun y => by unfold hit; split <;> simp
  simp only [freq,matchRate]
  rw [integral_div,integral_finsetSum _ (fun n _ => hi n)]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hm := (X.T i).measurable.iterate n
  let E := {y | (X.T i)^[n] y ∈ C ∧ X.word ((X.T i)^[n] y) = shift n (X.word y)}
  have hE : MeasurableSet E := (hm hc).inter (measurableSet_eq_fun
    (X.measurable_word.comp hm) ((measurable_shift _).comp X.measurable_word))
  have he : (fun y => hit X C i y (X.word y) n) = E.indicator (fun _ => (1:ℝ)) := by
    funext y
    by_cases h : y ∈ E
    · rw [indicator_of_mem h,hit]
      exact ite_eq_left h
    rw [indicator_of_notMem h,hit]
    exact ite_eq_right h
  rw [he,setIntegral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  rfl

/-- The actual mean return mass gives the limit of the diagonal
collision probabilities. The final clause allows a pointwise bound
only on the set being tested. -/
theorem match_limit (hc : MeasurableSet C) (ht : Convergent X C i) :
    ∃ p, Tendsto (matchRate X C i) atTop (𝓝 p) ∧
      ∀ c : ℝ, (∀ᵐ y ∂X.μ.restrict C, ∀ b, Tendsto (freq X C i y (X.word y)) atTop (𝓝 b) →
        b ≤ c) → p ≤ X.μ.real C * c := by
  have := X.prob
  let F (n : ℕ) (y : Y) := freq X C i y (X.word y) n
  let v (y : Y) := limsup (freq X C i y (X.word y)) atTop
  have hv : ∀ᵐ y ∂X.μ.restrict C, Tendsto (fun n => F n y) atTop (𝓝 (v y)) := by
    filter_upwards [ht] with y hy
    obtain ⟨b,hb⟩ := hy
    rw [show v y = b from hb.limsup_eq]
    exact hb
  have hm (n : ℕ) : Measurable (F n) := by
    exact Measurable.div_const (Finset.measurable_fun_sum _ fun j _ => hit_measurable X hc i j) _
  have hb (n : ℕ) (y : Y) : ‖F n y‖ ≤ 1 := by
    obtain ⟨hl,hu⟩ := freq_mem X C i y (X.word y) n
    rw [Real.norm_eq_abs,abs_of_nonneg hl]
    exact hu
  have hlim := tendsto_integral_of_dominated_convergence (μ := X.μ.restrict C)
    (fun _ => (1:ℝ)) (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) hv
  refine ⟨_,hlim.congr (match_integral X hc i), fun c h => ?_⟩
  have hi : Integrable v (X.μ.restrict C) := by
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae _
      (fun n => (hm n).aestronglyMeasurable) hv) 1 ?_
    filter_upwards [hv] with y hy
    exact le_of_tendsto hy.norm (Eventually.of_forall fun n => hb n y)
  rw [← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_ae hi (integrable_const _) (h.and hv |>.mono fun _ h => h.1 _ h.2)

theorem match_limit_tail (hc : MeasurableSet C) (hs : C ⊆ B)
    (ht : Convergent X C i) (hu : Convergent X B i)
    {M : ℕ} (he : ∀ y ∈ C, X.word y ∉ levels X B i M y) :
    ∃ p, Tendsto (matchRate X C i) atTop (𝓝 p) ∧ p ≤ X.μ.real C * (1 / M) := by
  obtain ⟨p,hp,h⟩ := match_limit hc ht
  refine ⟨p,hp,h _ ?_⟩
  filter_upwards [ae_restrict_mem hc, ae_restrict_of_ae_restrict_of_subset hs hu] with y hy hy'
  obtain ⟨a,ha⟩ := hy'
  intro b hb
  exact (le_of_tendsto_of_tendsto hb ha (Eventually.of_forall
    (freq_mono X hs i y (X.word y)))).trans
      (le_of_not_gt fun h => he y hy ⟨a,h.le,ha⟩)

end StationaryWords.Words.Grids
