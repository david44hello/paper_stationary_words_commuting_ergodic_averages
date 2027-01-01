-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpData
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {ξ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]

theorem ae_avoid (E : ℕ → Set X) (hs : Summable (fun n => μ.real (E n))) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  apply ae_eventually_notMem
  have he : (∑' n, μ (E n)) = ENNReal.ofReal (∑' n, μ.real (E n)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    exact tsum_congr fun n => (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  rw [he]
  exact ENNReal.ofReal_ne_top

/-- Integrate out the signs first. A summable bound on the exceptional
base events avoids having to choose a measurable list of vector jumps. -/
theorem conditional {u : X × Ω → ℕ → ℝ} (h : JumpControl (μ.prod ξ) u) :
    ∃ d : ℕ, ∀ᵐ x ∂μ, ∀ᶠ s : ℕ in atTop, ∃ J : Ω → ℝ, Integrable J ξ ∧
      (∀ᵐ z ∂ξ, Covers s (u (x,z)) (J z)) ∧ (∫ z, J z ∂ξ) ≤ (s:ℝ)^d := by
  obtain ⟨d,h⟩ := h
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 h
  choose J hJ hcov hsum using hs₀
  let f (s : ℕ) (x : X) := if hs : s₀ ≤ s then ∫ z, J s hs (x,z) ∂ξ else (0:ℝ)
  let E (s : ℕ) := {x | (s:ℝ)^(d+2) ≤ f s x}
  have hs : Summable (fun s => μ.real (E s)) := by
    apply Summable.of_norm_bounded_eventually_nat
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
    filter_upwards [eventually_ge_atTop s₀,eventually_gt_atTop 0] with s h₀ hpos
    have hint : Integrable (f s) μ := by
      simpa only [f,dite_eq_left h₀] using (hJ s h₀).integral_prod_left
    have hn : 0 ≤ᵐ[μ] f s := by
      filter_upwards [Measure.ae_ae_of_ae_prod (hcov s h₀)] with x hx
      simp only [Pi.zero_apply,f,dite_eq_left h₀]
      exact integral_nonneg_of_ae (hx.mono fun _ hz => hz.1)
    have hE : (s:ℝ)^(d+2) * μ.real (E s) ≤ (s:ℝ)^d := by
      refine (mul_meas_ge_le_integral_of_nonneg hn hint _).trans ?_
      simp only [f,dite_eq_left h₀]
      rw [← integral_prod _ (hJ s h₀)]
      exact hsum s h₀
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)^d)
    rw [mul_one, mul_comm (μ.real (E s)), ← mul_assoc, ← pow_add]
    exact hE
  have hc : ∀ᵐ x ∂μ, ∀ s, ∀ h₀ : s₀ ≤ s, Integrable (fun z => J s h₀ (x,z)) ξ ∧
      (∀ᵐ z ∂ξ, Covers s (u (x,z)) (J s h₀ (x,z))) := by
    refine ae_all_iff.mpr fun s => ae_all_iff.mpr fun h₀ => ?_
    filter_upwards [(hJ s h₀).prod_right_ae, Measure.ae_ae_of_ae_prod (hcov s h₀)] with x hi hx
    exact ⟨hi, hx.mono fun _ hz => hz.2⟩
  refine ⟨d+2, ?_⟩
  filter_upwards [ae_avoid E hs,hc] with x he hx
  filter_upwards [he,eventually_ge_atTop s₀] with s he' h₀
  refine ⟨_, (hx s h₀).1, (hx s h₀).2, ?_⟩
  have hf : f s x < (s:ℝ)^(d+2) := lt_of_not_ge he'
  simpa only [f,dite_eq_left h₀] using hf.le

def energy (ξ : Measure Ω) (u : Ω → ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∫ z, (u z n - u z m)^2 ∂ξ

/-- Each large squared distance consumes at least a constant times 1/s²
in the conditional expected scalar jump count. Here the weaker polynomial
estimate from boundedness and the second moment suffices. -/
theorem packing_bound {s d : ℕ} (hs : 0 < s) {P : Finset (ℕ × ℕ)}
    (hp : Ordered s P) {u : Ω → ℕ → ℝ}
    (hu : ∀ n, Measurable fun z => u z n) (hb : ∀ z n, 1 ≤ n → |u z n| ≤ 1)
    (hl : ∀ p ∈ P, 1/(s:ℝ)^2 < energy ξ u p.2 p.1)
    {J : Ω → ℝ} (hi : Integrable J ξ) (hc : ∀ᵐ z ∂ξ, Covers s (u z) (J z))
    (hj : (∫ z, J z ∂ξ) ≤ (s:ℝ)^d) :
    P.card ≤ 8*s^(d+2) := by
  let F (p : ℕ × ℕ) (z : Ω) := (u z p.2 - u z p.1)^2
  have hd (p : ℕ × ℕ) (h : p ∈ P) (z : Ω) : F p z ≤ 4 := by
    have h₁ := hp.1 p h
    have h₂ := abs_le.mp (hb z p.1 h₁.1)
    have h₃ := abs_le.mp (hb z p.2 (h₁.1.trans h₁.2.1.le))
    unfold F
    nlinarith
  have hf (p : ℕ × ℕ) (h : p ∈ P) : Integrable (F p) ξ := by
    refine Integrable.of_bound (((hu p.2).sub (hu p.1)).pow_const 2).aestronglyMeasurable
      4 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hd p h z
  have he : (P.card:ℝ) * (1/(s:ℝ)^2) ≤
      (P.card:ℝ) * ((1:ℝ)/(2*s))^2 + 4*(s:ℝ)^d := by
    calc
      _ = ∑ _p ∈ P, 1/(s:ℝ)^2 := by simp
      _ ≤ ∑ p ∈ P, ∫ z, F p z ∂ξ := Finset.sum_le_sum fun p h => (hl p h).le
      _ = ∫ z, ∑ p ∈ P, F p z ∂ξ := (integral_finsetSum P hf).symm
      _ ≤ ∫ z, (P.card:ℝ) * ((1:ℝ)/(2*s))^2 + 4 * J z ∂ξ := by
        refine integral_mono_ae (integrable_finsetSum P hf)
          ((integrable_const _).add (hi.const_mul 4)) ?_
        filter_upwards [hc] with z hz
        apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz P hp)
          (by norm_num : (0:ℝ) ≤ 4)))
        rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p h => ?_
        by_cases hq : (1:ℝ)/(2*s) < |u z p.2 - u z p.1|
        · rw [ite_eq_left hq,mul_one]
          exact (hd p h z).trans (le_add_of_nonneg_left (sq_nonneg _))
        rw [ite_eq_right hq,mul_zero,add_zero]
        unfold F
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hq) 2
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (hi.const_mul 4),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        gcongr
  have hsr : 0 < (s:ℝ) := by positivity
  have hh : (P.card:ℝ) ≤ 8*(s:ℝ)^(d+2) := by
    rw [pow_add]
    field_simp at he
    nlinarith [show 0 ≤ (s:ℝ)^d * (s:ℝ)^2 by positivity]
  exact_mod_cast hh

end StationaryWords.Walks.Jumps
