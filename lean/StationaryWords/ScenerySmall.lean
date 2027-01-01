-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Scenery
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology

variable {μ : WalkLaw}

theorem measurable_position (n : ℕ) : Measurable (fun c : Increments ℤ => position c n) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply _

theorem return_rate {c : Increments ℤ} (hc : CriticalRate c) (z : ℤ) :
    Tendsto (fun N : ℕ => (visits c z N : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨C,hC,_⟩ := EReal.exists_between_coe_real hc.2.2
  have he : ∀ᶠ N in atTop, scaledVisits c z N < C :=
    (eventually_lt_of_limsup_lt hC).mono fun N h =>
      EReal.coe_lt_coe_iff.mp ((le_iSup (fun a => (scaledVisits c a N : EReal)) z).trans_lt h)
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => C / Real.log (Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim
  filter_upwards [he,ht.eventually (eventually_gt_atTop 0)] with n hn hp
  apply (le_div_iff₀ hp).mpr
  rw [div_mul_eq_mul_div]
  exact hn.le

private theorem range_rate {c : Increments ℤ} (hc : CriticalRate c) (z : ℤ) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => position c n = z).card : ℝ) / N) atTop (𝓝 0) := by
  have h := (return_rate hc z).add (show Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h
  refine squeeze_zero (fun _ => by positivity) (fun N => ?_) h
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : ((Finset.range N).filter fun n => position c n = z) ⊆
      insert 0 ((Finset.Icc 1 N).filter fun n => position c n = z) := by
    intro n hn
    obtain ⟨h,hz⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_range] at h
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun h0 =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hz⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have he : visits c z N =
      ((Finset.Icc 1 N).filter fun n => position c n = z).card := by
    unfold visits
    congr 1
    ext n
    simp only [Finset.mem_filter]
  rw [he]
  exact_mod_cast hcard

/-- The target may depend on the walk. This permits comparisons with
any finite collection of earlier positions as well as deterministic sites. -/
theorem average_collisions (hp : CriticalPath 2 μ)
    {w : Increments ℤ → ℤ} (hw : Measurable w) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ *
      ∑ n ∈ Finset.range N, μ.real {c | position c n = w c}) atTop (𝓝 0) := by
  have := hp.1
  let E (n : ℕ) := {c : Increments ℤ | position c n = w c}
  have hm (n) : MeasurableSet (E n) := measurableSet_eq_fun (measurable_position n) hw
  let a (n : ℕ) := (E n).indicator (1 : Increments ℤ → ℝ)
  let f (j : ℕ) (c : Increments ℤ) := (∑ n ∈ Finset.range j, a n c) / (j:ℝ)
  have ha (n) : Integrable (a n) μ := (integrable_const (1 : ℝ)).indicator (hm n)
  have hf (j : ℕ) (c : Increments ℤ) :
      f j c = (((Finset.range j).filter fun n => position c n = w c).card : ℝ) / j := by
    simp only [f, a, E, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
  have ht : Tendsto (fun j => ∫ c, f j c ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (Increments ℤ) ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro j
      exact ((integrable_finsetSum _ (fun n _ => ha n)).div_const _).aestronglyMeasurable
    · intro j
      apply ae_of_all
      intro c
      rw [hf, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hn : j = 0
      · simp [hn]
      · apply (div_le_one (by positivity : (0 : ℝ) < j)).mpr
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    · filter_upwards [hp.2.2.1] with c hc
      simpa only [hf] using range_rate hc.2 (w c)
  refine ht.congr (fun N => ?_)
  rw [← div_eq_inv_mul]
  unfold f
  rw [integral_div, integral_finsetSum _ (fun n _ => ha n)]
  exact congrArg (fun t : ℝ => t / N)
    (Finset.sum_congr rfl fun n _ => integral_indicator_one (hm n))

theorem small_of_rate (hp : CriticalPath 2 μ) : small μ := fun u =>
  average_collisions hp (measurable_position u)

end StationaryWords.Walks.Scenery
