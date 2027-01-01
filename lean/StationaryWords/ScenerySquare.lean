-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
public import StationaryWords.Scenery
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction BigOperators

open scoped Classical ENNReal

private lemma shift_iterate_apply (m : ℕ) (c : Increments ℤ) (t : ℤ) :
    (shift^[m] c) t = c ((m : ℤ) + t) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shift, SymbolicDynamics.FullShift.shift]
    apply congrArg c
    omega

private lemma position_add_shift (c : Increments ℤ) (m d : ℕ) :
    position c (m + d) = position c m + position (shift^[m] c) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, position_succ, ih, position_succ, shift_iterate_apply]
    push_cast
    abel

private lemma measurable_position (n : ℕ) :
    Measurable (fun c : Increments ℤ => position c n) := by
  unfold position
  exact Finset.measurable_sum _ fun j _ => measurable_pi_apply (j : ℤ)

private lemma overlap_singleton_eq_dist {μ : WalkLaw}
    (h : MeasurePreserving shift μ μ) (n k : ℕ) :
    overlap μ n [k] = μ.real {c | position c (Int.natAbs ((n : ℤ) - k)) = 0} := by
  have hmeas : ∀ m : ℕ, MeasurableSet {c : Increments ℤ | position c m = 0} :=
    fun m => measurableSet_eq_fun (measurable_position m) measurable_const
  have hstat : ∀ m d : ℕ,
      μ.real {c | position c (m + d) = position c m} =
      μ.real {c | position c d = 0} := by
    intro m d
    have hset : {c : Increments ℤ | position c (m + d) = position c m} =
        (shift^[m]) ⁻¹' {c : Increments ℤ | position c d = 0} := by
      ext c
      simp only [mem_setOf_eq, mem_preimage, position_add_shift]
      omega
    rw [hset, measureReal_def, measureReal_def, (h.iterate m).measure_preimage (hmeas d).nullMeasurableSet]
  unfold overlap
  simp only [List.mem_singleton, exists_eq_left]
  rcases le_total k n with hkn | hnk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hnat : Int.natAbs (((k + d : ℕ) : ℤ) - (k : ℤ)) = d := by omega
    rw [hnat, hstat k d]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    have hnat : Int.natAbs ((n : ℤ) - ((n + d : ℕ) : ℤ)) = d := by omega
    have hsym : {c : Increments ℤ | position c n = position c (n + d)} =
        {c : Increments ℤ | position c (n + d) = position c n} := by
      ext c; simp [eq_comm]
    rw [hnat, hsym, hstat n d]

private lemma measurable_sign_at (n : ℕ) :
    Measurable (fun z : Name => sign (z n)) := by
  have h1 : Measurable (fun b : Bool => sign b) := measurable_of_finite _
  exact h1.comp (measurable_pi_apply (n : ℤ))

private lemma integrable_sign_mul {ν : Law} [IsProbabilityMeasure ν] (n k : ℕ) :
    Integrable (fun z : Name => sign (z n) * sign (z k)) ν := by
  refine Integrable.of_bound
    ((measurable_sign_at n).mul (measurable_sign_at k)).aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_sign, abs_sign, mul_one]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using (integrable_zero α ℝ μ)
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    have hfi : Integrable (f i) μ := hf i (Finset.mem_cons_self i s)
    have hfs : ∀ j ∈ s, Integrable (f j) μ :=
      fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have hsum : Integrable (fun a => ∑ j ∈ s, f j a) μ :=
      integrable_finset_sum_real μ s f hfs
    rw [integral_add hfi hsum, ih hfs]

private lemma tested_norm_sq (b : ℕ → ℂ) (z : Name) {N : ℕ} (hN : 0 < N) :
    ‖tested b z N‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (b n * starRingEnd ℂ (b k)).re * (sign (z n) * sign (z k)) := by
  unfold tested complexMean
  rw [norm_div, Complex.norm_natCast, div_pow, div_eq_inv_mul]
  congr 1
  rw [← Complex.normSq_eq_norm_sq]
  have hnsq : Complex.normSq (∑ n ∈ Finset.Icc 1 N, b n * (sign (z n) : ℂ)) =
      (starRingEnd ℂ (∑ n ∈ Finset.Icc 1 N, b n * (sign (z n) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 N, b n * (sign (z n) : ℂ)).re := by
    have h1 := congrArg Complex.re
      (Complex.normSq_eq_conj_mul_self (z := ∑ n ∈ Finset.Icc 1 N, b n * (sign (z n) : ℂ)))
    simpa only [Complex.ofReal_re] using h1
  dsimp only
  rw [hnsq]
  have hconj : starRingEnd ℂ (∑ n ∈ Finset.Icc 1 N, b n * (sign (z n) : ℂ)) =
      ∑ k ∈ Finset.Icc 1 N, starRingEnd ℂ (b k) * (sign (z k) : ℂ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal]
  rw [hconj, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : starRingEnd ℂ (b k) * (sign (z k) : ℂ) * (b n * (sign (z n) : ℂ)) =
      (b n * starRingEnd ℂ (b k)) * ((sign (z n) * sign (z k) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma integral_tested_sq_le {μ : WalkLaw} [IsProbabilityMeasure μ]
    (h : MeasurePreserving shift μ μ)
    (hm : ∀ n k : ℕ, |∫ x, mono n [k] x ∂sceneryLaw μ| ≤ overlap μ n [k])
    {N : ℕ} (hN : 0 < N) (b : ℕ → ℂ) (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ 1) :
    (∫ z, ‖tested b z N‖ ^ 2 ∂sceneryLaw μ) ≤ ((N : ℝ) ^ 2)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        μ.real {c | position c (Int.natAbs ((n : ℤ) - k)) = 0} := by
  have hrew : (fun z => ‖tested b z N‖ ^ 2) = fun z => ((N : ℝ) ^ 2)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (b n * starRingEnd ℂ (b k)).re * (sign (z n) * sign (z k)) := by
    funext z
    exact tested_norm_sq b z hN
  rw [hrew, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  rw [integral_finset_sum_real (sceneryLaw μ) (Finset.Icc 1 N)]
  · refine Finset.sum_le_sum fun n hn => ?_
    rw [integral_finset_sum_real (sceneryLaw μ) (Finset.Icc 1 N)]
    · refine Finset.sum_le_sum fun k hk => ?_
      rw [integral_const_mul]
      have h1 : (b n * starRingEnd ℂ (b k)).re * ∫ z, sign (z n) * sign (z k) ∂sceneryLaw μ ≤
          |(b n * starRingEnd ℂ (b k)).re| * |∫ z, sign (z n) * sign (z k) ∂sceneryLaw μ| := by
        rw [← abs_mul]
        exact le_abs_self _
      have hbn : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hbk : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcoeff : |(b n * starRingEnd ℂ (b k)).re| ≤ 1 := by
        calc |(b n * starRingEnd ℂ (b k)).re|
            ≤ ‖b n * starRingEnd ℂ (b k)‖ := Complex.abs_re_le_norm _
          _ = ‖b n‖ * ‖starRingEnd ℂ (b k)‖ := norm_mul _ _
          _ = ‖b n‖ * ‖b k‖ := by rw [Complex.norm_conj]
          _ ≤ 1 * 1 := mul_le_mul (hb n hbn) (hb k hbk) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hmono_eq : (fun z : Name => sign (z n) * sign (z k)) = mono n [k] := by
        funext z
        simp [mono]
      have hcorr : |∫ z, sign (z n) * sign (z k) ∂sceneryLaw μ| ≤
          μ.real {c | position c (Int.natAbs ((n : ℤ) - k)) = 0} := by
        rw [hmono_eq, ← overlap_singleton_eq_dist h n k]
        exact hm n k
      calc (b n * starRingEnd ℂ (b k)).re * ∫ z, sign (z n) * sign (z k) ∂sceneryLaw μ
          ≤ |(b n * starRingEnd ℂ (b k)).re| * |∫ z, sign (z n) * sign (z k) ∂sceneryLaw μ| := h1
        _ ≤ 1 * μ.real {c | position c (Int.natAbs ((n : ℤ) - k)) = 0} :=
            mul_le_mul hcoeff hcorr (abs_nonneg _) zero_le_one
        _ = μ.real {c | position c (Int.natAbs ((n : ℤ) - k)) = 0} := one_mul _
    · intro k _
      exact (integrable_sign_mul n k).const_mul _
  · intro n _
    exact integrable_finset_sum_real _ _ _ fun k _ => (integrable_sign_mul n k).const_mul _

private lemma card_pairs_natAbs_le (N d : ℕ) :
    (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p : ℕ × ℕ => Int.natAbs ((p.1 : ℤ) - p.2) = d)).card ≤ 2 * N := by
  let S := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun p : ℕ × ℕ => Int.natAbs ((p.1 : ℤ) - p.2) = d)
  let S₁ := (Finset.Icc 1 N).image (fun k => (k + d, k))
  let S₂ := (Finset.Icc 1 N).image (fun n => (n, n + d))
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro ⟨n, k⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hn1, hnN⟩, ⟨hk1, hkN⟩⟩, hd⟩
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    rcases le_total k n with hkn | hnk
    · left
      refine ⟨k, ⟨hk1, hkN⟩, ?_, rfl⟩
      omega
    · right
      refine ⟨n, ⟨hn1, hnN⟩, rfl, ?_⟩
      omega
  calc S.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ (Finset.Icc 1 N).card + (Finset.Icc 1 N).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ N + N := by
        have hc : (Finset.Icc 1 N).card ≤ N := by simp
        omega
    _ = 2 * N := by omega

private lemma double_sum_le_two_mul (N : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, f (Int.natAbs ((n : ℤ) - k))) ≤
      2 * (N : ℝ) * ∑ d ∈ Finset.range N, f d := by
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N),
      Int.natAbs ((p.1 : ℤ) - p.2) ∈ Finset.range N := by
    intro ⟨n, k⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have hconst : ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p : ℕ × ℕ => Int.natAbs ((p.1 : ℤ) - p.2) = d), f (Int.natAbs ((p.1 : ℤ) - p.2)) =
      ∑ _p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p : ℕ × ℕ => Int.natAbs ((p.1 : ℤ) - p.2) = d), f d := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_nat : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p : ℕ × ℕ => Int.natAbs ((p.1 : ℤ) - p.2) = d)).card ≤ 2 * N :=
    card_pairs_natAbs_le N d
  have hcard : ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p : ℕ × ℕ => Int.natAbs ((p.1 : ℤ) - p.2) = d)).card : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast hcard_nat
  exact mul_le_mul_of_nonneg_right hcard (hf d)

theorem uniform_square {μ : WalkLaw} [IsProbabilityMeasure μ]
    (h : MeasurePreserving shift μ μ) (hs : small μ)
    (hm : ∀ n k : ℕ, |∫ x, mono n [k] x ∂sceneryLaw μ| ≤ overlap μ n [k]) :
    UniformMeanSquare (sceneryLaw μ) := by
  intro ε hε
  have hs0 : Tendsto (fun N : ℕ => 2 * ((N : ℝ)⁻¹ *
      ∑ d ∈ Finset.range N, μ.real {c | position c d = 0})) atTop (𝓝 0) := by
    have h0 := hs 0
    simp only [position_zero] at h0
    simpa using h0.const_mul (2 : ℝ)
  have hev : ∀ᶠ N : ℕ in atTop,
      2 * ((N : ℝ)⁻¹ * ∑ d ∈ Finset.range N, μ.real {c | position c d = 0}) < ε :=
    hs0.eventually (gt_mem_nhds hε)
  filter_upwards [hev, eventually_gt_atTop 0] with N hNε hNpos b hb
  have h1 := integral_tested_sq_le h hm hNpos b hb
  have h2 := double_sum_le_two_mul N (fun d => μ.real {c | position c d = 0})
    (fun _ => measureReal_nonneg)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have halg : ((N : ℝ) ^ 2)⁻¹ * (2 * (N : ℝ) *
      ∑ d ∈ Finset.range N, μ.real {c | position c d = 0}) =
      2 * ((N : ℝ)⁻¹ * ∑ d ∈ Finset.range N, μ.real {c | position c d = 0}) := by
    field_simp [hN0]
  calc (∫ z, ‖tested b z N‖ ^ 2 ∂sceneryLaw μ)
      ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          μ.real {c | position c (Int.natAbs ((n : ℤ) - k)) = 0} := h1
    _ ≤ ((N : ℝ) ^ 2)⁻¹ * (2 * (N : ℝ) *
          ∑ d ∈ Finset.range N, μ.real {c | position c d = 0}) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg _))
    _ = 2 * ((N : ℝ)⁻¹ * ∑ d ∈ Finset.range N, μ.real {c | position c d = 0}) := halg
    _ < ε := hNε

end StationaryWords.Walks.Scenery
