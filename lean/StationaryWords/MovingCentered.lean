-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MovingAxes

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical NNReal ENNReal Topology

namespace Moving

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem centered_subgaussian (X : Ω → ℝ) (hX : Measurable X) (hb : ∀ x, |X x| ≤ 1) :
    HasSubgaussianMGF (fun x => X x - ∫ y, X y ∂μ) 1 μ := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := -1) (b := 1)
    hX.aemeasurable (ae_of_all _ fun x => abs_le.mp (hb x))
  convert h using 1
  ext
  norm_num

private theorem weighted_real {f : I → Ω → ℝ} (hi : iIndepFun f μ)
    (hg : ∀ i, HasSubgaussianMGF (f i) 1 μ) (s : Finset I) (a : I → ℝ)
    {C : ℝ} (hC : 0 < C) (ha : ∑ i ∈ s, (a i) ^ 2 ≤ C) {r : ℝ} (hr : 0 < r) :
    μ.real {x | r ≤ |∑ i ∈ s, a i * f i x|} ≤ 2 * Real.exp (-r ^ 2 / (2 * C)) := by
  let c (i : I) : ℝ≥0 := Real.toNNReal (a i ^ 2)
  have hi' : iIndepFun (fun i x => a i * f i x) μ :=
    hi.comp (fun i x => a i * x) (fun _ => by fun_prop)
  have h := HasSubgaussianMGF.sum_of_iIndepFun hi' (s := s) (c := c)
    (fun i _ => by
      convert (hg i).const_mul (a i) using 1
      apply NNReal.eq
      change (↑(c i) : ℝ) = (a i)^2 * 1
      rw [mul_one]
      exact Real.coe_toNNReal _ (sq_nonneg _))
  have hle : ∑ i ∈ s, c i ≤ (⟨C, hC.le⟩ : ℝ≥0) := by
    change ((∑ i ∈ s, c i : ℝ≥0) : ℝ) ≤ C
    rw [NNReal.coe_sum]
    simpa only [c, Real.coe_toNNReal _ (sq_nonneg _)] using ha
  have h' : HasSubgaussianMGF (fun x => ∑ i ∈ s, a i * f i x) ⟨C, hC.le⟩ μ := by
    refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans ?_⟩
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg t)) (by norm_num)
  rw [two_mul]
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (h'.measure_ge_le hr.le)
      (h'.neg.measure_ge_le hr.le)))
  intro x hx
  simpa only [Set.mem_union, Set.mem_ofPred_eq, Pi.neg_apply, abs_eq_max_neg, le_max_iff] using hx

/-- Hoeffding estimate with a prescribed positive upper bound on the
coefficient energy. Handles the zero vector as well. -/
theorem weighted_tail {f : I → Ω → ℝ} (hi : iIndepFun f μ)
    (hg : ∀ i, HasSubgaussianMGF (f i) 1 μ) (s : Finset I) (a : I → ℂ)
    {C : ℝ} (hC : 0 < C) (ha : ∑ i ∈ s, ‖a i‖ ^ 2 ≤ C) {r : ℝ} (hr : 0 < r) :
    μ.real {x | r ≤ ‖∑ i ∈ s, a i * (f i x : ℂ)‖} ≤ 4 * Real.exp (-r ^ 2 / (8 * C)) := by
  have hb (g : ℂ → ℝ) (h : ∀ z, |g z| ≤ ‖z‖) : ∑ i ∈ s, g (a i) ^ 2 ≤ C := by
    refine (Finset.sum_le_sum ?_).trans ha
    intro i _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h _) _
  have hre := weighted_real hi hg s _ hC (hb _ Complex.abs_re_le_norm) (half_pos hr)
  have him := weighted_real hi hg s _ hC (hb _ Complex.abs_im_le_norm) (half_pos hr)
  refine (measureReal_mono ?_).trans
    (((measureReal_union_le _ _).trans (add_le_add hre him)).trans (le_of_eq ?_))
  · intro x hx
    let z := ∑ i ∈ s, a i * (f i x : ℂ)
    have h : r ≤ |z.re| + |z.im| := le_trans hx (Complex.norm_le_abs_re_add_abs_im _)
    have he : r / 2 ≤ |z.re| ∨ r / 2 ≤ |z.im| := by by_contra! h'; linarith
    simpa [z, Complex.re_sum, Complex.im_sum] using he
  · rw [show -(r/2)^2 / (2*C) = -r^2 / (8*C) by ring]
    ring

theorem ae_of_summable_real (E : ℕ → Set Ω) (hs : Summable (fun n => μ.real (E n))) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  apply ae_eventually_notMem
  have he : (∑' n, μ (E n)) = ENNReal.ofReal (∑' n, μ.real (E n)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    exact tsum_congr fun n => (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  rw [he]
  exact ENNReal.ofReal_ne_top

end Moving

open Moving in
theorem moving_centered {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n))
    (hi : iIndepFun f μ) (hb : ∀ n x, |f n x| ≤ 1)
    (a : ℕ → ℂ) (ha : UnitWeights a) :
    ∀ᵐ x ∂μ, Tendsto (avg fun n => a n * ((f n x - ∫ y, f n y ∂μ : ℝ) : ℂ))
      atTop (𝓝 0) := by
  let g (n : ℕ) (x : Ω) := f n x - ∫ y, f n y ∂μ
  have hg (n) : HasSubgaussianMGF (g n) 1 μ := centered_subgaussian _ (hf n) (hb n)
  have hi' : iIndepFun g μ :=
    hi.comp (fun n x => x - ∫ y, f n y ∂μ) (fun _ => by fun_prop)
  let s (N : ℕ) := Finset.Icc 1 N
  let Z (x : Ω) (N : ℕ) := ∑ n ∈ s N, a n * (g n x : ℂ)
  have he (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ x ∂μ, ∀ᶠ N in atTop, ‖Z x N‖ < δ * N := by
    let E (N : ℕ) := {x | δ * N ≤ ‖Z x N‖}
    have ht : Summable (fun N => μ.real (E N)) := by
      have hneg : -(δ^2 / 8) < 0 := by have := sq_pos_of_pos hδ; linarith
      have hs := (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr hneg)).mul_left (4 : ℝ)
      apply Summable.of_norm_bounded_eventually_nat hs
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hp : 0 < (N : ℝ) := by positivity
      have hC : ∑ i ∈ s N, ‖a i‖ ^ 2 ≤ (N : ℝ) := by
        calc
          _ ≤ ∑ _i ∈ s N, (1 : ℝ) := Finset.sum_le_sum fun i hi =>
            pow_le_one₀ (norm_nonneg _) (ha i (Finset.mem_Icc.mp hi).1)
          _ = _ := by simp [s]
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      refine (weighted_tail hi' hg (s N) a hp hC (mul_pos hδ hp)).trans ?_
      rw [← Real.exp_natCast_mul, show -(δ * N)^2 / (8 * N) =
        (N : ℝ) * -(δ^2 / 8) by field_simp]
    simpa only [E, Set.mem_ofPred_eq, not_le] using ae_of_summable_real E ht
  have hc := ae_all_iff.mpr (fun m : ℕ => he (1 / (m + 1)) (by positivity))
  filter_upwards [hc] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx m, eventually_gt_atTop (0 : ℕ)] with N hN hp
  rw [dist_zero_right, avg, norm_div, Complex.norm_natCast, div_lt_iff₀ (by positivity)]
  exact hN.trans (mul_lt_mul_of_pos_right hm (by positivity))


end StationaryWords.Fields
