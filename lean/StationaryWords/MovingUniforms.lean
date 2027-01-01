-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Layers

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

private theorem moving_linear_vertex {k : ℕ} (u : Site k) (n : ℤ) (i : Fin k) :
    linear (vertex u n i) = linear u + ((i.val : ℤ) + 1) * n := by
  exact form_vertex (fun j : Fin k => (j.val : ℤ) + 1) u n i

private theorem moving_vertex_twice {k : ℕ} (u : Site k) (n m : ℤ) (i : Fin k) :
    vertex (vertex u n i) m i = vertex u (n + m) i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [vertex, axis, add_assoc]
  · simp [vertex, axis, hj]

private def movingTest (a : ℝ) (x : unitInterval) : ℝ :=
  if (x : ℝ) ≤ (1 + a) / 2 then 1 else -1

private theorem movingTest_measurable (a : ℝ) : Measurable (movingTest a) := by
  unfold movingTest
  exact Measurable.ite (measurableSet_le measurable_subtypeVal measurable_const)
    measurable_const measurable_const

private theorem movingTest_integral (a : ℝ) (ha : |a| ≤ 1) :
    (∫ x : unitInterval, movingTest a x) = a := by
  obtain ⟨hal, hau⟩ := abs_le.mp ha
  let t : unitInterval := ⟨(1 + a) / 2, by
    constructor <;> linarith⟩
  have he : movingTest a = fun x : unitInterval =>
      (Set.Iic t).indicator (fun _ : unitInterval => (2 : ℝ)) x - 1 := by
    funext x
    unfold movingTest
    by_cases hx : (x : ℝ) ≤ (1 + a) / 2
    · have hmem : x ∈ Set.Iic t := hx
      rw [ite_eq_left hx, Set.indicator_of_mem hmem]
      norm_num
    · have hmem : x ∉ Set.Iic t := hx
      rw [ite_eq_right hx, Set.indicator_of_notMem hmem]
      norm_num
  have h₂ : Integrable ((Set.Iic t).indicator (fun _ : unitInterval => (2 : ℝ)))
      volume :=
    (integrable_const _).indicator measurableSet_Iic
  have h₁ : Integrable (fun _ : unitInterval => (1 : ℝ)) volume :=
    integrable_const _
  rw [he, integral_sub h₂ h₁, integral_indicator measurableSet_Iic,
    setIntegral_const, integral_const]
  simp only [Measure.real, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal t.property.1, measure_univ, ENNReal.toReal_one, smul_eq_mul]
  dsimp only [t]
  ring

private theorem movingTest_eval_integral (j : ℤ × ℤ) (a : ℝ) (ha : |a| ≤ 1) :
    (∫ U : ℤ × ℤ → unitInterval, movingTest a (U j)
      ∂Measure.infinitePi (fun _ => volume)) = a := by
  let ν := fun _ : ℤ × ℤ => (volume : Measure unitInterval)
  have hmap : (Measure.infinitePi ν).map (fun U => U j) = ν j := by
    apply Measure.infinitePi_map_eval
  have hm : Measurable (fun U : ℤ × ℤ → unitInterval => U j) :=
    measurable_pi_apply j
  calc
    _ = ∫ x, movingTest a x ∂(Measure.infinitePi ν).map (fun U => U j) := by
      exact (integral_map hm.aemeasurable
        (movingTest_measurable a).aestronglyMeasurable).symm
    _ = a := by
      rw [hmap]
      exact movingTest_integral a ha

theorem moving_uniforms {k : ℕ} (p : Params k) (z : Base k) (hz : ∀ i t, |z i t| ≤ 1)
    (u : Site k) (n : ℤ) (hn : n ≠ 0) :
    (∫ U : ℤ × ℤ → unitInterval, ∏ i : Fin k,
      (if (U (layer (vertex u n i), linear (vertex u n i)) : ℝ) ≤
          (1 + z i (vertex (vertex u n i) ((p.r : ℤ) - 1) i)) / 2 then (1 : ℝ) else -1)
      ∂Measure.infinitePi (fun _ => volume)) =
      originalProduct z u (n + p.r - 1) := by
  let idx : Fin k → ℤ × ℤ :=
    fun i => (layer (vertex u n i), linear (vertex u n i))
  have hidx : Function.Injective idx := by
    intro i j hij
    have he : linear (vertex u n i) = linear (vertex u n j) :=
      congrArg Prod.snd hij
    rw [moving_linear_vertex, moving_linear_vertex] at he
    have hv := mul_right_cancel₀ hn (add_left_cancel he)
    apply Fin.ext
    omega
  let μ : Measure (ℤ × ℤ → unitInterval) :=
    Measure.infinitePi (fun _ : ℤ × ℤ => (volume : Measure unitInterval))
  let a : Fin k → ℝ :=
    fun i => z i (vertex (vertex u n i) ((p.r : ℤ) - 1) i)
  let f : Fin k → (ℤ × ℤ → unitInterval) → ℝ :=
    fun i U => movingTest (a i) (U (idx i))
  have hU : iIndepFun (fun j (U : ℤ × ℤ → unitInterval) => U j) μ := by
    exact iIndepFun_infinitePi
      (ι := ℤ × ℤ)
      (𝓧 := fun _ => unitInterval)
      (Ω := fun _ => unitInterval)
      (P := fun _ => (volume : Measure unitInterval))
      (X := fun _ => id)
      (fun _ => measurable_id)
  have hcoord : iIndepFun (fun i (U : ℤ × ℤ → unitInterval) => U (idx i)) μ := by
    exact hU.precomp hidx
  have hind : iIndepFun f μ := by
    exact hcoord.comp (fun i => movingTest (a i))
      (fun i => movingTest_measurable (a i))
  have hm (i : Fin k) : Measurable (f i) :=
    (movingTest_measurable (a i)).comp (measurable_pi_apply (idx i))
  change (∫ U, ∏ i, f i U ∂μ) = _
  calc
    (∫ U, ∏ i, f i U ∂μ) = ∏ i, ∫ U, f i U ∂μ := by
      exact hind.integral_fun_prod_eq_prod_integral fun i => (hm i).aestronglyMeasurable
    _ = ∏ i, a i := by
      apply Finset.prod_congr rfl
      intro i _
      exact movingTest_eval_integral (idx i) (a i) (hz i _)
    _ = originalProduct z u (n + p.r - 1) := by
      unfold originalProduct
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [a]
      rw [moving_vertex_twice, ← add_sub_assoc]

end StationaryWords.Fields
