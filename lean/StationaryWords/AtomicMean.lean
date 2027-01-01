-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

section HilbertMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →ₗᵢ[ℂ] E)

private def hilbertSum (n : ℕ) (x : E) : E :=
  ∑ i ∈ Finset.range n, U^[i] x

private lemma hilbert_iterate_sub (i : ℕ) (x y : E) :
    U^[i] (x - y) = U^[i] x - U^[i] y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply', ih, map_sub]

private lemma hilbert_iterate_norm (i : ℕ) (x : E) :
    ‖U^[i] x‖ = ‖x‖ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', U.norm_map, ih]

private lemma hilbertSum_sub (n : ℕ) (x y : E) :
    hilbertSum U n (x - y) = hilbertSum U n x - hilbertSum U n y := by
  simp only [hilbertSum, hilbert_iterate_sub, Finset.sum_sub_distrib]

private lemma hilbertSum_coboundary (n : ℕ) (w : E) :
    hilbertSum U n (w - U w) = w - U^[n] w := by
  unfold hilbertSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hilbert_iterate_sub,
      Function.iterate_succ_apply]
    abel

private lemma hilbertSum_norm (n : ℕ) (x : E) :
    ‖hilbertSum U n x‖ ≤ (n : ℝ) * ‖x‖ := by
  unfold hilbertSum
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖U^[i] x‖ := norm_sum_le _ _
    _ = _ := by simp [hilbert_iterate_norm, nsmul_eq_mul]

private lemma hilbertSum_fixed (n : ℕ) (F : E) (hF : U F = F) :
    hilbertSum U n F = (n : ℂ) • F := by
  have hi : ∀ i : ℕ, U^[i] F = F := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, hF]
  simp only [hilbertSum, hi, Finset.sum_const, Finset.card_range,
    Nat.cast_smul_eq_nsmul]

private lemma hilbertMean_sub_fixed (n : ℕ) (hn : n ≠ 0)
    (x F : E) (hF : U F = F) :
    (n : ℂ)⁻¹ • hilbertSum U n x - F =
      (n : ℂ)⁻¹ • hilbertSum U n (x - F) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [hilbertSum_sub, smul_sub, hilbertSum_fixed U n F hF,
    smul_smul, inv_mul_cancel₀ hn', one_smul]

private lemma hilbertMean_bound (v w : E) (δ : ℝ) (hδ : 0 < δ)
    (hv : ‖v - (w - U w)‖ < δ / 2) (n : ℕ) (hn : 0 < n)
    (hw : 2 * ‖w‖ / (δ / 2) < (n : ℝ)) :
    ‖(n : ℂ)⁻¹ • hilbertSum U n v‖ < δ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ := hilbertSum_norm U n (v - (w - U w))
  rw [hilbertSum_sub, hilbertSum_coboundary] at h₁
  have h₂ := norm_sub_le w (U^[n] w)
  rw [hilbert_iterate_norm] at h₂
  have h₃ := norm_sub_norm_le (hilbertSum U n v) (w - U^[n] w)
  have h₄ := (div_lt_iff₀ (half_pos hδ)).mp hw
  have h₅ := mul_lt_mul_of_pos_left hv hn'
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hn']
  linarith

private lemma hilbertMean_decomposition [CompleteSpace E] (x : E) :
    ∃ v : E, v ∈ closure (Set.range (fun w : E => w - U w)) ∧
      U (x - v) = x - v := by
  let D : E →ₗ[ℂ] E := LinearMap.id - U.toLinearMap
  let K : Submodule ℂ E := (LinearMap.range D).topologicalClosure
  have hK : IsClosed (K : Set E) := isClosed_closure
  let : CompleteSpace K := hK.completeSpace_coe
  let v : E := K.orthogonalProjectionOnto x
  have hv : v ∈ K := (K.orthogonalProjectionOnto x).property
  have ho : x - v ∈ K.orthogonal :=
    K.sub_starProjection_mem_orthogonal x
  have hr : ∀ w : E, w - U w ∈ K := by
    intro w
    apply (LinearMap.range D).le_topologicalClosure
    exact ⟨w, rfl⟩
  have hm : U (x - v) - (x - v) ∈ K := by
    rw [← neg_sub]
    exact K.neg_mem (hr (x - v))
  have hinner : inner ℂ (U (x - v) - (x - v)) (x - v) = 0 :=
    ho _ hm
  have he : ‖U (x - v) - (x - v) + (x - v)‖ ^ 2 =
      ‖U (x - v) - (x - v)‖ ^ 2 + ‖x - v‖ ^ 2 := by
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (U (x - v) - (x - v)) (x - v) hinner
  rw [sub_add_cancel, U.norm_map] at he
  refine ⟨v, hv, ?_⟩
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith

private theorem hilbert_mean_ergodic [CompleteSpace E] (x : E) :
    ∃ F : E, U F = F ∧
      Tendsto (fun k : ℕ =>
        ((k + 1 : ℕ) : ℂ)⁻¹ • hilbertSum U (k + 1) x)
        atTop (𝓝 F) := by
  obtain ⟨v, hv, hF⟩ := hilbertMean_decomposition U x
  refine ⟨x - v, hF, Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  obtain ⟨z, hz, hdist⟩ :=
    Metric.mem_closure_iff.mp hv (δ / 2) (half_pos hδ)
  obtain ⟨w, rfl⟩ := hz
  rw [dist_eq_norm] at hdist
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ‖w‖ / (δ / 2))
  filter_upwards [eventually_ge_atTop m] with k hk
  have hk' : 2 * ‖w‖ / (δ / 2) < ((k + 1 : ℕ) : ℝ) := by
    apply hm.trans_le
    exact_mod_cast (Nat.le_succ_of_le hk)
  rw [dist_eq_norm, hilbertMean_sub_fixed U (k + 1)
    (Nat.succ_ne_zero k) x (x - v) hF, sub_sub_cancel]
  exact hilbertMean_bound U v w δ hδ hdist (k + 1)
    (Nat.succ_pos k) hk'

end HilbertMean

section Koopman

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {T : Z → Z}

private def koopman (hT : MeasurePreserving T μ μ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ T hT

private lemma koopman_ae (hT : MeasurePreserving T μ μ)
    (u : Lp ℂ 2 μ) :
    ⇑(koopman hT u) =ᵐ[μ] fun y => u (T y) := by
  unfold koopman
  apply Lp.coeFn_compMeasurePreserving

private lemma koopman_iterate_ae (hT : MeasurePreserving T μ μ)
    (g : Z → ℂ) (G : Lp ℂ 2 μ) (hG : ⇑G =ᵐ[μ] g) (i : ℕ) :
    ⇑((koopman hT)^[i] G) =ᵐ[μ] fun y => g (T^[i] y) := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine (koopman_ae hT _).trans ?_
    filter_upwards [hT.quasiMeasurePreserving.ae ih] with y hy
    exact hy

private lemma koopman_sum_ae (hT : MeasurePreserving T μ μ)
    (g : Z → ℂ) (G : Lp ℂ 2 μ) (hG : ⇑G =ᵐ[μ] g) (n : ℕ) :
    ⇑(hilbertSum (koopman hT) n G) =ᵐ[μ]
      fun y => ∑ i ∈ Finset.range n, g (T^[i] y) := by
  unfold hilbertSum
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    apply Lp.coeFn_zero
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [ih, koopman_iterate_ae hT g G hG n] with y hy hi
    exact congrArg₂ (fun a b : ℂ => a + b) hy hi

private lemma koopman_mean_sub_ae (hT : MeasurePreserving T μ μ)
    (g : Z → ℂ) (G : Lp ℂ 2 μ) (hG : ⇑G =ᵐ[μ] g)
    (F : Lp ℂ 2 μ) (n : ℕ) (c : ℂ) :
    ⇑(c • hilbertSum (koopman hT) n G - F) =ᵐ[μ]
      fun y => c * (∑ i ∈ Finset.range n, g (T^[i] y)) - F y := by
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [Lp.coeFn_smul c (hilbertSum (koopman hT) n G),
    koopman_sum_ae hT g G hG n] with y hy hs
  change (c • hilbertSum (koopman hT) n G : Lp ℂ 2 μ) y =
    c * (hilbertSum (koopman hT) n G) y at hy
  change (c • hilbertSum (koopman hT) n G : Lp ℂ 2 μ) y - F y =
    c * (∑ i ∈ Finset.range n, g (T^[i] y)) - F y
  rw [hy, hs]

private lemma integral_norm_le_L2_norm [IsProbabilityMeasure μ]
    (u : Lp ℂ 2 μ) :
    (∫ y, ‖u y‖ ∂μ) ≤ ‖u‖ := by
  have hu : AEStronglyMeasurable (⇑u) μ :=
    (Lp.memLp u).aestronglyMeasurable
  rw [integral_norm_eq_lintegral_eNorm hu, Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_eNorm hu]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

end Koopman

theorem atomic_mean_approx {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {T : Z → Z} (hT : MeasurePreserving T μ μ)
    (g : Z → ℂ) (hg : Integrable g μ) (B : ℝ) (hb : ∀ y, ‖g y‖ ≤ B) :
    ∃ F : Z → ℂ, Integrable F μ ∧ (∀ᵐ y ∂μ, F (T y) = F y) ∧
      ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
        (∫ y, ‖((k + 1 : ℕ) : ℂ)⁻¹ *
          (∑ i ∈ Finset.range (k+1), g (T^[i] y)) - F y‖ ∂μ) < δ := by
  have hg₂ : MemLp g 2 μ :=
    MemLp.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hb)
  let G : Lp ℂ 2 μ := hg₂.toLp g
  have hG : ⇑G =ᵐ[μ] g := hg₂.coeFn_toLp
  obtain ⟨F, hF, hlim⟩ := hilbert_mean_ergodic (koopman hT) G
  refine ⟨⇑F, (Lp.memLp F).integrable (by norm_num), ?_, ?_⟩
  · have hinv := koopman_ae hT F
    rw [hF] at hinv
    exact hinv.symm
  · intro δ hδ
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim δ hδ).exists
    rw [dist_eq_norm] at hk
    refine ⟨k, lt_of_le_of_lt ?_ hk⟩
    refine le_trans ?_ (integral_norm_le_L2_norm _)
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [koopman_mean_sub_ae hT g G hG F (k + 1)
      ((k + 1 : ℕ) : ℂ)⁻¹] with y hy
    exact congrArg norm hy.symm

end StationaryWords.Shift
