-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma continuous_shift {A : Type*} [TopologicalSpace A] (n : ℤ) :
    Continuous (shift (A := A) n) := by
  exact continuous_pi fun m => continuous_apply (n + m)

private lemma measurable_avg_testSeq {R : ℝ} (f : C(Word R, ℂ)) (N : ℕ) :
    Measurable (fun z : Word R => avg (testSeq f z) N) := by
  unfold avg testSeq
  refine Measurable.div_const ?_ _
  exact Finset.measurable_sum _ fun n _ => f.continuous.measurable.comp (measurable_shift n)

private lemma measurableSet_tendsto_testSeq {R : ℝ} (γ : Measure (Word R)) (f : C(Word R, ℂ)) :
    MeasurableSet {z : Word R | Tendsto (avg (testSeq f z)) atTop (𝓝 (∫ w, f w ∂γ))} := by
  exact measurableSet_tendsto (𝓝 (∫ w, f w ∂γ)) fun N => measurable_avg_testSeq f N

private lemma norm_avg_sub_le {R : ℝ} [CompactSpace (Word R)]
    (f g : C(Word R, ℂ)) (z : Word R) {N : ℕ} (hN : 1 ≤ N) :
    ‖avg (testSeq f z) N - avg (testSeq g z) N‖ ≤ ‖f - g‖ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hN |> Nat.pos_of_ne_zero)
  have hcard : (Finset.Icc 1 N).card = N := by simp
  calc
    ‖avg (testSeq f z) N - avg (testSeq g z) N‖
      = ‖(∑ n ∈ Finset.Icc 1 N, (f (shift n z) - g (shift n z))) / (N : ℂ)‖ := by
          simp only [avg, testSeq, ← sub_div, Finset.sum_sub_distrib]
    _ = ‖∑ n ∈ Finset.Icc 1 N, (f (shift n z) - g (shift n z))‖ / (N : ℝ) := by
          rw [norm_div, Complex.norm_natCast]
    _ ≤ (∑ n ∈ Finset.Icc 1 N, ‖f (shift n z) - g (shift n z)‖) / (N : ℝ) := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ (∑ _n ∈ Finset.Icc 1 N, ‖f - g‖) / (N : ℝ) := by
          gcongr with n _
          exact ContinuousMap.norm_coe_le_norm (f - g) (shift n z)
    _ = ((N : ℝ) * ‖f - g‖) / (N : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = ‖f - g‖ := mul_div_cancel_left₀ _ hN0.ne'

private lemma norm_integral_sub_le {R : ℝ} [CompactSpace (Word R)]
    (γ : Measure (Word R)) [IsProbabilityMeasure γ] (f g : C(Word R, ℂ)) :
    ‖(∫ w, f w ∂γ) - (∫ w, g w ∂γ)‖ ≤ ‖f - g‖ := by
  have hf : Integrable f γ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g γ := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hf hg]
  calc
    ‖∫ w, (f w - g w) ∂γ‖ ≤ ∫ w, ‖f w - g w‖ ∂γ := norm_integral_le_integral_norm _
    _ ≤ ∫ _w, ‖f - g‖ ∂γ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun w => ?_)
          exact ContinuousMap.norm_coe_le_norm (f - g) w
    _ = ‖f - g‖ := by simp

private lemma generic_iff_of_dense {R : ℝ} [CompactSpace (Word R)]
    (γ : Measure (Word R)) [IsProbabilityMeasure γ]
    {D : Set C(Word R, ℂ)} (hD : Dense D) (z : Word R) :
    Generic γ z ↔ ∀ f ∈ D, Tendsto (avg (testSeq f z)) atTop (𝓝 (∫ w, f w ∂γ)) := by
  refine ⟨fun h f _ => h.2 f, fun h => ⟨‹_›, fun f => ?_⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  rcases Metric.dense_iff.mp hD f (ε / 3) hε3 with ⟨g, hfg, hgD⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hfg
  have hg_lim := Metric.tendsto_atTop.mp (h g hgD) (ε / 3) hε3
  rcases hg_lim with ⟨N₀, hN₀⟩
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right 1 N₀) hN
  rw [dist_eq_norm]
  calc
    ‖avg (testSeq f z) N - ∫ w, f w ∂γ‖
      = ‖(avg (testSeq f z) N - avg (testSeq g z) N) +
          (avg (testSeq g z) N - ∫ w, g w ∂γ) +
          ((∫ w, g w ∂γ) - ∫ w, f w ∂γ)‖ := by ring_nf
    _ ≤ ‖avg (testSeq f z) N - avg (testSeq g z) N‖ +
          ‖avg (testSeq g z) N - ∫ w, g w ∂γ‖ +
          ‖(∫ w, g w ∂γ) - ∫ w, f w ∂γ‖ := by
          have h1 := norm_add_le
            ((avg (testSeq f z) N - avg (testSeq g z) N) + (avg (testSeq g z) N - ∫ w, g w ∂γ))
            ((∫ w, g w ∂γ) - ∫ w, f w ∂γ)
          have h2 := norm_add_le
            (avg (testSeq f z) N - avg (testSeq g z) N)
            (avg (testSeq g z) N - ∫ w, g w ∂γ)
          linarith
    _ ≤ ‖f - g‖ + dist (avg (testSeq g z) N) (∫ w, g w ∂γ) + ‖g - f‖ := by
          rw [← dist_eq_norm (avg (testSeq g z) N)]
          gcongr
          · exact norm_avg_sub_le f g z hN1
          · exact norm_integral_sub_le γ g f
    _ < ε / 3 + ε / 3 + ε / 3 := by
          have hfg' : ‖g - f‖ < ε / 3 := by simpa [norm_sub_rev] using hfg
          linarith [hN₀ N hNN₀]
    _ = ε := by ring

theorem measurable_generic {R : ℝ} (γ : Measure (Word R)) [IsProbabilityMeasure γ] :
    MeasurableSet {z : Word R | Generic γ z} := by
  by_cases hne : Nonempty (Word R)
  · haveI : Nonempty (Disk R) := ⟨hne.some 0⟩
    haveI : CompactSpace (Disk R) := isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall 0 R)
    haveI : CompactSpace (Word R) := Pi.compactSpace
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(Word R, ℂ)
    have h_eq : {z : Word R | Generic γ z} =
        ⋂ f ∈ D, {z : Word R | Tendsto (avg (testSeq f z)) atTop (𝓝 (∫ w, f w ∂γ))} := by
      ext z
      simp only [mem_setOf_eq, mem_iInter, generic_iff_of_dense γ hD_dense z]
    rw [h_eq]
    exact MeasurableSet.biInter hD_count fun f _ => measurableSet_tendsto_testSeq γ f
  · have h_empty : {z : Word R | Generic γ z} = ∅ := by
      ext z
      exact False.elim (hne ⟨z⟩)
    rw [h_empty]
    exact MeasurableSet.empty

end StationaryWords.Words.Grids
