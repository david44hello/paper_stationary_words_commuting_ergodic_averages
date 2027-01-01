-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TowerRate
public import StationaryWords.WalshComplex
public import StationaryWords.WalshOdd
public import StationaryWords.WalshApprox
public import StationaryWords.WalshLaw
public import StationaryWords.WalshStationary
public import StationaryWords.WeightMatchTypical
public import StationaryWords.OddConsequences
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Walks.Jumps
open scoped Classical

namespace TowerJump

variable {σ : Measure Residues} {b : Schedule} {g : Waves}
    {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
    {k : ℕ} {R : Fin k → Y ≃ᵐ Y} {f : Fin k → Y → ℝ}
    {a : Base → ℝ} {E : Finset ℤ}

private theorem unweighted_signs (hm : Model σ b g) (hj : GoelJumps.{0})
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) (hk : 3 ≤ k)
    (hc : Walks.Commuting η R) (hf : Walks.UnitInputs η f) :
    ∀ᵐ z ∂((towerLaw b σ).prod η).prod (Walks.fair ℤ),
      Tendsto (sample (path b g z.1) (multipliers b a R f z.1) z.2) atTop (𝓝 0) := by
  have := hm.1.1
  have := Suspension.tower_probability b σ
  have he : MeasurePreserving Prod.fst ((towerLaw b σ).prod η) (towerLaw b σ) :=
    measurePreserving_fst
  exact sampled_limit (p := path b g) (w := multipliers b a R f)
    (he.quasiMeasurePreserving.ae (tower_light hm)) (multipliers_unit b _ hb hc hf)
    (sampled_measurable (fun n =>
      (Suspension.Signs.measurable_displacement b g n).comp measurable_fst)
      (multipliers_measurable b ha hc hf)) (control hm hj ha hb hk hc hf)

private theorem field_read (E : Finset ℤ) (D : Word) (j : ℤ) :
    Walks.sign (walshField E D j) = walsh E (fun i => D (i+j)) := by
  have h : |walsh E (fun i => D (i+j))| = 1 := by
    rw [walsh,Finset.abs_prod]
    have hsign (a : Bool) : |sign a| = 1 := Walks.abs_sign a
    simp [hsign]
  simp only [Walks.sign, walshField,decide_eq_true_eq]
  split
  · rename_i hp
    exact (abs_of_pos hp).symm.trans h |>.symm
  · rename_i hp
    rw [abs_of_nonpos (le_of_not_gt hp)] at h
    linarith

theorem real_product (hm : Model σ b g) (hj : GoelJumps.{0})
    (ha : Measurable a) (hb : ∃ C : ℝ, ∀ x, |a x| ≤ C) (hE : E.Nonempty)
    (hk : 3 ≤ k) (hc : Walks.Commuting η R) (hf : Walks.UnitInputs η f) :
    ∀ᵐ z ∂(law b σ).prod η, Tendsto (Walks.mean fun n =>
      (a (((T b g)^[n] z.1).1) * walsh E (((T b g)^[n] z.1).2)) *
      ∏ i, f i ((R i)^[n] z.2)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  let M := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let a' := fun x => a x / M
  have hb' (x) : |a' x| ≤ 1 := by
    rw [show a' x = a x / M from rfl, abs_div, abs_of_pos hM, div_le_iff₀ hM,one_mul]
    exact (hC x).trans (le_max_left _ _)
  have hu := unweighted_signs hm hj (ha.div_const M) hb' hk hc hf
  have := hm.1.1
  have := Suspension.tower_probability b σ
  have he := (exchange (towerLaw b σ) (Walks.fair ℤ) η).comp
    (((MeasurePreserving.id (towerLaw b σ)).prod (walsh_law hE)).prod (MeasurePreserving.id η))
  filter_upwards [he.quasiMeasurePreserving.ae hu] with z hz
  have ht : Tendsto (sample (path b g (z.1.1,z.2)) (multipliers b a' R f (z.1.1,z.2))
      (walshField E z.1.2)) atTop (𝓝 0) := hz
  have hl := ht.const_mul M
  rw [mul_zero] at hl
  refine hl.congr fun N => ?_
  rw [sample,Walks.mean,Walks.mean,← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [signed,path,multipliers,field_read,Suspension.Signs.iterate_T,a']
  field_simp

private theorem birkhoff_mean (hm : Model σ b g) (v : State → ℝ)
    (hv : Integrable v (law b σ)) :
    ∀ᵐ x ∂law b σ, Tendsto (Walks.mean fun n => v ((T b g)^[n] x)) atTop
      (𝓝 (∫ x, v x ∂law b σ)) := by
  have := hm.1.1
  have := Suspension.probability b σ
  have he := model_ergodic hm
  have ht := he.ae_tendsto_birkhoffAverage hv
  filter_upwards [he.toMeasurePreserving.quasiMeasurePreserving.ae ht] with x hx
  refine hx.congr fun N => ?_
  rw [Walks.mean,← Walks.WeightMatch.sum_range_succ_eq_Icc]
  simp only [birkhoffAverage,birkhoffSum,smul_eq_mul,Function.iterate_succ_apply,div_eq_inv_mul]

theorem typical_products (hm : Model σ b g) (hj : GoelJumps.{0})
    {F : State → Bool} (hf : OddSign (law b σ) F) :
    TypicalProducts (law b σ) (T b g) F := by
  have := hm.1.1
  have := Suspension.probability b σ
  have := Suspension.tower_probability b σ
  have he := model_ergodic hm
  have h := odd_projection walsh_approx hf (flip_preserving b σ) (towerLaw b σ) rfl
  refine walsh_stationary he.toMeasurePreserving he hf.1 h ?_ (birkhoff_mean hm)
  intro a ha hb E hE Y _ η _ k R f hR hc hF
  let u : State → ℕ → ℝ := fun x n =>
    a (((T b g)^[n] x).1) * walsh E (((T b g)^[n] x).2)
  simpa only [u,Complex.ofReal_mul] using complex_extension (μ := law b σ) (η := η) u (fun _ hk _ _ hr hf' =>
    real_product hm hj ha hb hE hk hr hf') k R f ⟨hR,hc⟩ hF

end TowerJump

/-- Theorem 5.2. The external jump estimate is used only for the
almost sure product averages. -/
theorem odd_tests (hj : GoelJumps.{0}) : OddTests :=
  odd_tests_of_products fun _ _ _ hm _ hf => TowerJump.typical_products hm hj hf

end StationaryWords.Shift
