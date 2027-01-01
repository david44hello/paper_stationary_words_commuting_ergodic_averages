-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FaceDraw
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

open scoped BigOperators
variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y} {a : FaceList k m}

private theorem expect_abs {I : Type} [Fintype I] [Nonempty I] (F : I → ℝ)
    {b : ℝ} (h : ∀ i, |F i| ≤ b) : |𝔼 i, F i| ≤ b := by
  rw [Fintype.expect_eq_sum_div_card,abs_div,Nat.abs_cast,
    div_le_iff₀ (by positivity),mul_comm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ b (fun i _ => h i)).trans_eq
      (by rw [Finset.card_univ,nsmul_eq_mul]))

private theorem expect_diff {I : Type} [Fintype I] (F G : I → ℝ) :
    (𝔼 i, F i) - (𝔼 i, G i) = 𝔼 i, (F i - G i) := by
  simp only [Fintype.expect_eq_sum_div_card,Finset.sum_sub_distrib,sub_div]

private theorem next (s : ℕ) (x : Face k m R) :
    together 1 (together s x) = together (↑(s+1 : ℕ)) x := by
  funext i n
  simp [together,shift,add_assoc]

/-- Conditional on all entries except the one governing the reset,
the defect of invariance has exactly two boundary terms. -/
private theorem conditional_bound (ha : ListsFaces a) (X : Model k R Y)
    (V : (Fin k → ℤ) → Y → Y) (i : Vertex k m) (ℓ : Fin k) (v : Draw k m H)
    (f : C(Face k m R,ℝ)) :
    |𝔼 s : Fin H, ((∫ y, f (together 1
      (face a i ℓ (center X V i (replaceEntry ℓ (i ℓ) v s) y))) ∂X.μ) -
        ∫ y, f (face a i ℓ (center X V i (replaceEntry ℓ (i ℓ) v s) y)) ∂X.μ)| ≤
      (2*‖f‖) / H := by
  have := X.prob
  let z (y : Y) := together (∑ t ∈ Finset.univ.erase ℓ, position (draw v) i t)
    (face a i ℓ (aligned X V (draw v) y))
  let F (n : ℕ) := ∫ y, f (together n (z y)) ∂X.μ
  have hb (n) : ‖F n‖ ≤ ‖f‖ := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (f := fun y => f (together n (z y))) (μ := X.μ) (C := ‖f‖)
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  simp only [resample_face ha,next]
  change |𝔼 s : Fin H, (F (s.val+1) - F s.val)| ≤ _
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,Fin.sum_univ_eq_sum_range
    (fun n => F (n+1) - F n), Finset.sum_range_sub,abs_div,Nat.abs_cast,← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    ((add_le_add (hb H) (hb 0)).trans_eq (two_mul _).symm)) (by positivity)

private def readFace (a : FaceList k m) (i : Vertex k m) (ℓ : Fin k)
    (f : C(Face k m R,ℝ)) : C(Grid k m R,ℝ) :=
  f.comp ⟨_,continuous_face a i ℓ⟩

private def nextFace (f : C(Face k m R,ℝ)) : C(Face k m R,ℝ) :=
  f.comp ⟨together 1,continuous_pi fun i => continuous_pi fun n =>
    (continuous_apply (1+n)).comp (continuous_apply i)⟩

private theorem shift_defect [NeZero H] (h : Acts X V) (ha : ListsFaces a)
    (i : Vertex k m) (ℓ : Fin k) (f : C(Face k m R,ℝ)) :
    |(∫ z, readFace a i ℓ (nextFace f) z ∂drawLaw X V i H) -
      ∫ z, readFace a i ℓ f z ∂drawLaw X V i H| ≤ (2*‖f‖) / H := by
  rw [drawLaw_integral h,drawLaw_integral h,expect_diff,← resample_entry ℓ (i ℓ)]
  exact expect_abs _ (fun v => conditional_bound ha X V i ℓ v f)

def centeredLaw (h : Acts X V) (i : Vertex k m) (H : ℕ) : ProbabilityMeasure (Grid k m R) :=
  ⟨drawLaw X V i (H+1),drawLaw_probability h i _⟩

theorem stationary_face (h : Acts X V) (ha : ListsFaces a) {i : Vertex k m}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ρ : ProbabilityMeasure (Grid k m R)}
    (hw : Tendsto (centeredLaw h i ∘ φ) atTop (𝓝 ρ)) (ℓ : Fin k) :
    Stationary (together 1) ((ρ : Measure (Grid k m R)).map (face a i ℓ)) := by
  have hm := (continuous_face (R := R) a i ℓ).measurable
  have hT : Measurable (together 1 : Face k m R → Face k m R) :=
    Measurable.of_eval fun i => (measurable_shift 1).comp (measurable_pi_apply i)
  have hp : IsProbabilityMeasure ((ρ : Measure (Grid k m R)).map (face a i ℓ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hp,hT,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  let f : C(Face k m R,ℝ) := ⟨g,g.continuous⟩
  have hl (F : C(Grid k m R,ℝ)) := ProbabilityMeasure.tendsto_integral_of_compactSpace F hw
  have hd := (hl (readFace a i ℓ (nextFace f))).sub (hl (readFace a i ℓ f))
  have he : Tendsto (fun j : ℕ => (2*‖f‖) / (↑(φ j+1:ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp
      ((tendsto_add_atTop_nat 1).comp hφ)
  have hz := sub_eq_zero.mp (tendsto_nhds_unique hd
    (squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact shift_defect h ha i ℓ f) he))
  have hcomp : Measurable (fun z : Face k m R => g (together 1 z)) :=
    g.continuous.measurable.comp hT
  rw [integral_map hT.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable hcomp.aestronglyMeasurable,
    integral_map hm.aemeasurable g.continuous.aestronglyMeasurable]
  exact hz

end StationaryWords.Words.Grids
