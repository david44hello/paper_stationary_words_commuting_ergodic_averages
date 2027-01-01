-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SceneryPairs
public import StationaryWords.SignMixing
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology

open StationaryWords.Shift.Suspension.Signs

theorem sign_one (x : Bool) : |sign x| = 1 := by cases x <;> norm_num [sign]

theorem mono_abs (r : ℕ) (A : List ℕ) (x : Name) : |mono r A x| = 1 := by
  induction A with
  | nil => simp [mono,sign_one]
  | cons a A ih =>
    simp only [mono, List.map_cons, List.prod_cons, abs_mul, sign_one, one_mul] at ih ⊢
    exact ih

theorem mono_measurable (r : ℕ) (A : List ℕ) : Measurable (mono r A) := by
  have h (n : ℕ) : Measurable (fun x : Name => sign (x n)) :=
    (measurable_of_finite sign).comp (measurable_pi_apply _)
  unfold mono
  apply (h r).mul
  induction A with
  | nil => simpa using (measurable_const (a := (1:ℝ)) : Measurable (fun _ : Name => (1:ℝ)))
  | cons a A ih => simp only [List.map_cons,List.prod_cons]; exact (h a).mul ih

private theorem fixed_signs (r : ℕ) (A : List ℕ) (c : Increments ℤ)
    (h : ¬∃ a ∈ A, position c r = position c a) :
    (∫ w, mono r A (readScenery (c,w)) ∂fair ℤ) = 0 := by
  let f := fun w => mono r A (readScenery (c,w))
  have hf : Measurable f := (mono_measurable r A).comp
    (measurable_readScenery.comp (measurable_const.prodMk measurable_id))
  let u := fun j : ℤ => decide (j = position c r)
  have hg (w : Name) : f (flipBy u w) = -f w := by
    have ho : (A.map fun a : ℕ => sign (readScenery (c,flipBy u w) a)).prod =
        (A.map fun a : ℕ => sign (readScenery (c,w) a)).prod := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro a ha
      have hne : position c a ≠ position c r := fun he => h ⟨a,ha,he.symm⟩
      change sign (w (position c a) ^^ decide (position c a = position c r)) = _
      simp [hne,readScenery,positionZ]
    unfold f mono
    rw [ho, ← neg_mul]
    congr 1
    change sign (w (position c r) ^^ decide (position c r = position c r)) =
      -sign (w (position c r))
    cases w (position c r) <;> norm_num [sign]
  have he : (∫ w, f w ∂fair ℤ) = -(∫ w, f w ∂fair ℤ) := by
    calc
      _ = ∫ w, f (flipBy u w) ∂fair ℤ := by
        rw [← integral_map (fair_flip u).measurable.aemeasurable hf.aestronglyMeasurable,
          (fair_flip u).map_eq]
      _ = _ := by simp only [hg, integral_neg]
  change (∫ w, f w ∂fair ℤ) = 0
  linarith

theorem monomial_bound {μ : WalkLaw} [IsProbabilityMeasure μ] (r : ℕ) (A : List ℕ) :
    |∫ x, mono r A x ∂sceneryLaw μ| ≤ overlap μ r A := by
  let E := {c : Increments ℤ | ∃ a ∈ A, position c r = position c a}
  have hE : MeasurableSet E := by
    simp only [E,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
      (measurableSet_eq_fun (measurable_position _) (measurable_position _))
  let f (p : Sample) := mono r A (readScenery p)
  have hi : Integrable f (μ.prod (fair ℤ)) :=
    Integrable.of_bound ((mono_measurable r A).comp measurable_readScenery).aestronglyMeasurable
      1 (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, mono_abs])
  rw [sceneryLaw,integral_map measurable_readScenery.aemeasurable
    (mono_measurable r A).aestronglyMeasurable,integral_prod f hi,← Real.norm_eq_abs]
  unfold overlap
  rw [← integral_indicator_one hE]
  refine norm_integral_le_of_norm_le ((integrable_const (1:ℝ)).indicator hE) ?_
  apply ae_of_all
  intro c
  by_cases hc : c ∈ E
  · rw [indicator_of_mem hc,Pi.one_apply]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := fair ℤ) (f := fun w => f (c,w))
        (C := 1) (ae_of_all _ fun w => by dsimp only [f]; rw [Real.norm_eq_abs,mono_abs])
  · rw [indicator_of_notMem hc, fixed_signs r A c hc, norm_zero]

end StationaryWords.Walks.Scenery
