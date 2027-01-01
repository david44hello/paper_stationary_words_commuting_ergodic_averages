-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpGrid
public import StationaryWords.JumpPack
public import StationaryWords.JumpSum
public import StationaryWords.JumpTail
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {G : Type*} {p : ℕ → G} {w : ℕ → ℝ}

private theorem signed_unit (hw : ∀ n, 1 ≤ n → |w n| ≤ 1)
    (p : ℕ → G) (D : G → Bool) (n : ℕ) (hn : 1 ≤ n) : |signed p w D n| ≤ 1 := by
  simpa only [signed,abs_mul,abs_sign,one_mul] using hw n hn

private theorem sample_unit (hw : ∀ n, 1 ≤ n → |w n| ≤ 1)
    (p : ℕ → G) (D : G → Bool) (n : ℕ) (hn : 1 ≤ n) : |sample p w D n| ≤ 1 :=
  (abs_mean_le _ _).trans ((mean_mono (signed_unit hw p D) n).trans_eq (mean_const hn 1))

theorem sample_measurable (p : ℕ → G) (w : ℕ → ℝ) (n : ℕ) :
    Measurable (fun D => sample p w D n) := by
  have hm : Measurable sign := measurable_of_countable _
  unfold sample mean signed
  fun_prop

/-- For fixed base data, sum the two kinds of errors separately.
All vector tests, representatives and truncations are chosen on this
fiber before the signs are sampled. -/
private theorem grid_small (hp : Light p) (hw : ∀ n, 1 ≤ n → |w n| ≤ 1)
    {d : ℕ} (h : ∀ᶠ s : ℕ in atTop, ∃ J : (G → Bool) → ℝ, Integrable J (fair G) ∧
      (∀ᵐ D ∂fair G, Covers s (sample p w D) (J D)) ∧ (∫ D, J D ∂fair G) ≤ (s:ℝ)^d)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ D ∂fair G, ∀ᶠ s : ℕ in atTop, ∀ n ∈ grid s, |sample p w D n| < 2*ε := by
  let E (s : ℕ) := {D | ∃ n ∈ grid s, 2*ε ≤ |sample p w D n|}
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tail_single hp hw he (2*(d+4)))
  suffices hbad : ∀ᵐ D ∂fair G, ∀ᶠ s in atTop, D ∉ E s by
    filter_upwards [hbad] with D hD
    filter_upwards [hD] with s hs n hn
    exact lt_of_not_ge fun hc => hs ⟨n,hn,hc⟩
  apply grid_avoid E d he
  filter_upwards [h,grid_size,grid_log,grid_large M,eventually_gt_atTop 0]
    with s hs hcard hlog hlarge hs₀
  obtain ⟨J,hi,hc,hj⟩ := hs
  obtain ⟨R,hr,hsize,hcover⟩ := representatives hs₀ (grid s) (fun _ => grid_range)
    (sample_measurable p w) (sample_unit hw p) hi hc hj
  have h₁ (m : ℕ) (hm : m ∈ R) := (hM m (hlarge m (hr hm))).trans
    (representative_exp hs₀ d _ (hlog m (hr hm)))
  have h₂ (n : ℕ) (hn : n ∈ grid s) : ∃ m ∈ R,
      (fair G).real {D | ε ≤ |sample p w D n - sample p w D m|} ≤
        2 * Real.exp (-ε^2 / (2 * (1/(s:ℝ)^2))) := by
    obtain ⟨m,hm,hd⟩ := hcover n hn
    exact ⟨m,hm,tail_difference p w n m (by positivity) he hd⟩
  refine (union_estimate h₁ h₂).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))

theorem conditional_sample (hp : Light p) (hw : ∀ n, 1 ≤ n → |w n| ≤ 1)
    {d : ℕ} (h : ∀ᶠ s : ℕ in atTop, ∃ J : (G → Bool) → ℝ, Integrable J (fair G) ∧
      (∀ᵐ D ∂fair G, Covers s (sample p w D) (J D)) ∧ (∫ D, J D ∂fair G) ≤ (s:ℝ)^d) :
    ∀ᵐ D ∂fair G, Tendsto (sample p w D) atTop (𝓝 0) := by
  have hsmall (k : ℕ) := grid_small hp hw h (by positivity : 0 < (1:ℝ) / (↑(k+1:ℕ)))
  filter_upwards [ae_all_iff.mpr hsmall] with D hD
  apply tendsto_of_grid _ (signed_unit hw p D)
  intro ε he
  have ht : Tendsto (fun n : ℕ => (2:ℝ) / (↑(n+1:ℕ))) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const he).exists
  filter_upwards [hD k] with s hs n hn
  exact (hs n hn).trans (by rw [mul_one_div]; exact hk)

/-- Common signed-average argument for Theorems 4.5 and 5.2. A path and
its multipliers may be arbitrarily dependent. They are both fixed
before sampling the independent signs. -/
theorem sampled_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : X → ℕ → G} {w : X → ℕ → ℝ}
    (hp : ∀ᵐ x ∂μ, Light (p x)) (hw : ∀ᵐ x ∂μ, ∀ n, 1 ≤ n → |w x n| ≤ 1)
    (hm : ∀ n, Measurable fun z : X × (G → Bool) => sample (p z.1) (w z.1) z.2 n)
    (hj : JumpControl (μ.prod (fair G)) (fun z => sample (p z.1) (w z.1) z.2)) :
    ∀ᵐ z ∂μ.prod (fair G), Tendsto (sample (p z.1) (w z.1) z.2) atTop (𝓝 0) := by
  obtain ⟨d,h⟩ := conditional hj
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto (𝓝 0) hm)).mpr
  filter_upwards [hp,hw,h] with x hx hx' hx''
  exact conditional_sample hx hx' hx''

end StationaryWords.Walks.Jumps
