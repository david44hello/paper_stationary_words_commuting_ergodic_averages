-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Cross
public import StationaryWords.Geometry
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
variable {k q : ℕ}

private lemma cylinder_factor (a b : Bool) :
    (1 / 2 : ℝ) * (1 + sign a * sign b) =
      if b = a then (1 : ℝ) else 0 := by
  cases a <;> cases b <;> norm_num [sign]

private lemma cylinder_indicator (G : Sites k) (w y : Field k) :
    (pattern G w).indicator (fun _ => (1 : ℝ)) y =
      (1 / 2 : ℝ) ^ G.card *
        ∑ A ∈ G.powerset, X A w * X A y := by
  have hexp :
      (∏ t ∈ G, (1 + sign (w t) * sign (y t))) =
        ∑ A ∈ G.powerset, X A w * X A y := by
    rw [Finset.prod_one_add]
    simp only [X, Finset.prod_mul_distrib]
  rw [← hexp, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp_rw [cylinder_factor]
  by_cases hy : y ∈ pattern G w
  · rw [Set.indicator_of_mem hy]
    change ∀ t ∈ G, y t = w t at hy
    symm
    refine Finset.prod_eq_one ?_
    intro t ht
    exact if_pos (hy t ht)
  · rw [Set.indicator_of_notMem hy]
    change ¬ (∀ t ∈ G, y t = w t) at hy
    obtain ⟨t, ht⟩ := not_forall.mp hy
    obtain ⟨ht, hne⟩ := not_imp.mp ht
    symm
    apply Finset.prod_eq_zero ht
    exact if_neg hne

private lemma measurable_cylinder (G : Sites k) (w : Field k) :
    MeasurableSet (pattern G w) := by
  have heq : pattern G w = ⋂ t ∈ G, {y : Field k | y t = w t} := by
    ext y
    change (∀ t ∈ G, y t = w t) ↔ _
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
  rw [heq]
  refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
  have hm : Measurable (fun y : Field k => y t) := measurable_pi_apply t
  exact hm (measurableSet_singleton (w t))

private lemma integrable_cylinder_X {μ : Law k} [IsFiniteMeasure μ]
    (A : Sites k) : Integrable (X A) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (measurable_X A).aestronglyMeasurable ?_
  filter_upwards with y
  have hn : ‖X A y‖ = (1 : ℝ) := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, X_sq, Real.sqrt_one]
  exact hn.le

theorem moment_cylinder {μ : Law k} [IsProbabilityMeasure μ]
    (E : Set (Field k)) (hE : MeasurableSet E) (G : Sites k)
    (h : ∀ A : Sites k, A ⊆ G → A.Nonempty → (∫ y in E, X A y ∂μ) = 0)
    (w : Field k) :
    μ.real (E ∩ pattern G w) = (1 / 2 : ℝ) ^ G.card * μ.real E := by
  have hp := measurable_cylinder G w
  have hind :
      E.indicator ((pattern G w).indicator (fun _ => (1 : ℝ))) =
        (E ∩ pattern G w).indicator (fun _ => (1 : ℝ)) := by
    funext y
    by_cases hy : y ∈ E <;> by_cases hw : y ∈ pattern G w <;>
      simp [Set.indicator, hy, hw]
  have hi (A : Sites k) :
      Integrable (fun y => X A w * X A y) (μ.restrict E) :=
    (integrable_cylinder_X (μ := μ.restrict E) A).const_mul (X A w)
  calc
    μ.real (E ∩ pattern G w) =
        ∫ y in E, (pattern G w).indicator (fun _ => (1 : ℝ)) y ∂μ := by
      rw [← integral_indicator hE, hind,
        integral_indicator (hE.inter hp), setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ y in E, (1 / 2 : ℝ) ^ G.card *
          (∑ A ∈ G.powerset, X A w * X A y) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => cylinder_indicator G w y)
    _ = (1 / 2 : ℝ) ^ G.card *
          ∑ A ∈ G.powerset, X A w * (∫ y in E, X A y ∂μ) := by
      rw [integral_const_mul, integral_finsetSum]
      · simp_rw [integral_const_mul]
      · intro A _
        exact hi A
    _ = (1 / 2 : ℝ) ^ G.card * μ.real E := by
      rw [Finset.sum_eq_single (∅ : Sites k)]
      · simp only [X, Finset.prod_empty, one_mul, setIntegral_const,
          smul_eq_mul, mul_one]
      · intro A hA hne
        rw [h A (Finset.mem_powerset.mp hA)
          (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
      · simp

end StationaryWords.Fields
