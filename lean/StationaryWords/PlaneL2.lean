-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
public import StationaryWords.PlaneData
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
open ProbabilityTheory

private lemma measurable_iter {Z : Type} [MeasurableSpace Z]
    (T : Z → Z) (hT : Measurable T) (f : Z → ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (fun z => f (T^[n] z)) := by
  exact hf.comp (hT.iterate n)

private lemma integrable_pair {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] (T : Z → Z) (hT : Measurable T)
    (f : Z → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) (i j : ℕ) :
    Integrable (fun z => f (T^[i] z) * f (T^[j] z)) μ := by
  refine Integrable.of_bound ((measurable_iter T hT f hf i).mul (measurable_iter T hT f hf j)).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |f (T^[i] z)| * |f (T^[j] z)|
      ≤ 1 * 1 := mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma integrable_finset_sum_real {Z ι : Type} [MeasurableSpace Z] {μ : Measure Z}
    (s : Finset ι) {g : ι → Z → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun z => ∑ i ∈ s, g i z) μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    have ha_int : Integrable (g a) μ := hg a (Finset.mem_cons_self a s)
    have hs_int : Integrable (fun z => ∑ i ∈ s, g i z) μ :=
      ih (fun i hi => hg i (Finset.mem_cons_of_mem hi))
    exact ha_int.add hs_int

private lemma integral_finset_sum_real {Z ι : Type} [MeasurableSpace Z] {μ : Measure Z}
    (s : Finset ι) {g : ι → Z → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ z, (∑ i ∈ s, g i z) ∂μ) = ∑ i ∈ s, ∫ z, g i z ∂μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    have ha_int : Integrable (g a) μ := hg a (Finset.mem_cons_self a s)
    have hs_fn : ∀ i ∈ s, Integrable (g i) μ :=
      fun i hi => hg i (Finset.mem_cons_of_mem hi)
    have hs_int : Integrable (fun z => ∑ i ∈ s, g i z) μ :=
      integrable_finset_sum_real s hs_fn
    rw [integral_add ha_int hs_int, ih hs_fn]

private lemma cov_lag {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] (T : Z → Z) (ht : MeasurePreserving T μ μ)
    (f : Z → ℝ) (hf : Measurable f) (i j : ℕ) :
    (∫ z, f (T^[i] z) * f (T^[j] z) ∂μ) = ∫ z, f z * f (T^[max i j - min i j] z) ∂μ := by
  let m := min i j
  let d := max i j - min i j
  have hpres : MeasurePreserving (T^[m]) μ μ := ht.iterate m
  have hgm : AEStronglyMeasurable (fun z => f z * f (T^[d] z)) μ :=
    (hf.mul (measurable_iter T ht.measurable f hf d)).aestronglyMeasurable
  have hmap : (∫ z, f z * f (T^[d] z) ∂μ) = ∫ z, f (T^[m] z) * f (T^[d] (T^[m] z)) ∂μ := by
    conv_lhs => rw [← hpres.map_eq]
    rw [integral_map hpres.measurable.aemeasurable]
    rwa [hpres.map_eq]
  rw [hmap]
  congr 1
  ext z
  by_cases hij : i ≤ j
  · have hm : m = i := min_eq_left hij
    have hd : d = j - i := by simp [d, max_eq_right hij, min_eq_left hij]
    have hcomp : T^[d] (T^[m] z) = T^[j] z := by
      rw [← Function.iterate_add_apply, hd, hm, Nat.sub_add_cancel hij]
    rw [hcomp, hm]
  · have hji : j ≤ i := le_of_not_ge hij
    have hm : m = j := min_eq_right hji
    have hd : d = i - j := by simp [d, max_eq_left hji, min_eq_right hji]
    have hcomp : T^[d] (T^[m] z) = T^[i] z := by
      rw [← Function.iterate_add_apply, hd, hm, Nat.sub_add_cancel hji]
    rw [hcomp, hm, mul_comm]

private lemma row_sum_le {N i : ℕ} (hi : i ∈ Finset.Icc 1 N)
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) :
    (∑ j ∈ Finset.Icc 1 N, c (max i j - min i j)) ≤ 2 * ∑ d ∈ Finset.range N, c d := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 i ∪ Finset.Ioc i N := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Ioc i N) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hle1 : (∑ j ∈ Finset.Icc 1 i, c (max i j - min i j)) ≤ ∑ d ∈ Finset.range N, c d := by
    have hinj1 : Set.InjOn (fun j => max i j - min i j) (Finset.Icc 1 i : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj1 hj2
      simp only [max_eq_left hj1.2, min_eq_right hj1.2, max_eq_left hj2.2, min_eq_right hj2.2] at heq
      omega
    rw [← Finset.sum_image hinj1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hc d)
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    simp only [Finset.mem_Icc] at hj
    rw [Finset.mem_range, max_eq_left hj.2, min_eq_right hj.2]
    omega
  have hle2 : (∑ j ∈ Finset.Ioc i N, c (max i j - min i j)) ≤ ∑ d ∈ Finset.range N, c d := by
    have hinj2 : Set.InjOn (fun j => max i j - min i j) (Finset.Ioc i N : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      simp only [Finset.coe_Ioc, Set.mem_Ioc] at hj1 hj2
      have h1 : i ≤ j1 := le_of_lt hj1.1
      have h2 : i ≤ j2 := le_of_lt hj2.1
      simp only [max_eq_right h1, min_eq_left h1, max_eq_right h2, min_eq_left h2] at heq
      omega
    rw [← Finset.sum_image hinj2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hc d)
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    simp only [Finset.mem_Ioc] at hj
    have hji : i ≤ j := le_of_lt hj.1
    rw [Finset.mem_range, max_eq_right hji, min_eq_left hji]
    omega
  linarith

private lemma cesaro_tendsto_zero (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n)
    (hlim : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ d ∈ Finset.range N, c d) / (N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨M, hM⟩ := hlim (ε / 2) hε2
  have hM_bound : ∀ d ≥ M, c d ≤ ε / 2 := by
    intro d hd
    have := hM d hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc0 d)] at this
    exact le_of_lt this
  let S : ℝ := ∑ d ∈ Finset.range M, c d
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max (max M 1) N0, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left M 1) (le_trans (le_max_left _ _) hN)
  have hN1 : 1 ≤ N := le_trans (le_max_right M 1) (le_trans (le_max_left _ _) hN)
  have hNN0 : N0 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum_nonneg : 0 ≤ (∑ d ∈ Finset.range N, c d) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun d _ => hc0 d)) (le_of_lt hNpos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nonneg]
  have hsum_eq : (∑ d ∈ Finset.range N, c d) =
      S + ∑ d ∈ Finset.Ico M N, c d := by
    dsimp [S]
    rw [← Finset.sum_range_add_sum_Ico c hNM]
  rw [hsum_eq]
  have htail : (∑ d ∈ Finset.Ico M N, c d) ≤ (N : ℝ) * (ε / 2) := by
    calc (∑ d ∈ Finset.Ico M N, c d)
        ≤ ∑ _d ∈ Finset.Ico M N, (ε / 2) := by
          refine Finset.sum_le_sum fun d hd => ?_
          exact hM_bound d (Finset.mem_Ico.mp hd).1
      _ = ((Finset.Ico M N).card : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (ε / 2) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hε2)
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le N M
  have hhead : S / (N : ℝ) < ε / 2 := by
    have hgt : 2 * S / ε < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hNN0)
    rw [div_lt_iff₀ hε] at hgt
    rw [div_lt_iff₀ hNpos]
    linarith
  calc (S + ∑ d ∈ Finset.Ico M N, c d) / (N : ℝ)
      = S / (N : ℝ) + (∑ d ∈ Finset.Ico M N, c d) / (N : ℝ) := add_div _ _ _
    _ ≤ S / (N : ℝ) + ((N : ℝ) * (ε / 2)) / (N : ℝ) := by
        gcongr
    _ = S / (N : ℝ) + ε / 2 := by
        rw [mul_div_cancel_left₀ _ (ne_of_gt hNpos)]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

theorem mean_square {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    (T : Z → Z) (ht : MeasurePreserving T μ μ) (f : Z → ℝ) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ 1)
    (hc : Tendsto (fun n : ℕ => ∫ z, f z * f (T^[n] z) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ z, (mean (fun n => f (T^[n] z)) N)^2 ∂μ) atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun n => |∫ z, f z * f (T^[n] z) ∂μ|
  have hc0 : ∀ n, 0 ≤ c n := fun n => abs_nonneg _
  have hclim : Tendsto c atTop (𝓝 0) := by
    simpa [c] using hc.abs
  have hbound_lim : Tendsto (fun N : ℕ => 2 * ((∑ d ∈ Finset.range N, c d) / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa using (cesaro_tendsto_zero c hc0 hclim).const_mul 2
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hnonneg : 0 ≤ ∫ z, (mean (fun n => f (T^[n] z)) N) ^ 2 ∂μ :=
    integral_nonneg (fun z => sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hexpand : ∀ z, (mean (fun n => f (T^[n] z)) N) ^ 2 =
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, f (T^[i] z) * f (T^[j] z)) / ((N : ℝ) ^ 2) := by
    intro z
    simp only [mean, div_pow, sq (∑ n ∈ Finset.Icc 1 N, f (T^[n] z)), Finset.sum_mul_sum]
  simp_rw [hexpand, integral_div]
  have hint_inner : ∀ i ∈ Finset.Icc 1 N,
      Integrable (fun z => ∑ j ∈ Finset.Icc 1 N, f (T^[i] z) * f (T^[j] z)) μ := by
    intro i _
    exact integrable_finset_sum_real _ (fun j _ => integrable_pair T ht.measurable f hf hb i j)
  rw [integral_finset_sum_real _ hint_inner]
  have hsum_eq : (∑ i ∈ Finset.Icc 1 N, ∫ z, (∑ j ∈ Finset.Icc 1 N, f (T^[i] z) * f (T^[j] z)) ∂μ) =
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∫ z, f (T^[i] z) * f (T^[j] z) ∂μ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finset_sum_real _ (fun j _ => integrable_pair T ht.measurable f hf hb i j)
  rw [hsum_eq]
  have hsum_le : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∫ z, f (T^[i] z) * f (T^[j] z) ∂μ) ≤
      (N : ℝ) * (2 * ∑ d ∈ Finset.range N, c d) := by
    calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∫ z, f (T^[i] z) * f (T^[j] z) ∂μ)
        ≤ ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, c (max i j - min i j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [cov_lag T ht f hf i j]
          exact le_abs_self _
      _ ≤ ∑ _i ∈ Finset.Icc 1 N, (2 * ∑ d ∈ Finset.range N, c d) := by
          refine Finset.sum_le_sum fun i hi => row_sum_le hi c hc0
      _ = ((Finset.Icc 1 N).card : ℝ) * (2 * ∑ d ∈ Finset.range N, c d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * (2 * ∑ d ∈ Finset.range N, c d) := by
          have hcard : (Finset.Icc 1 N).card = N := by
            rw [Nat.card_Icc]
            omega
          rw [hcard]
  calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∫ z, f (T^[i] z) * f (T^[j] z) ∂μ) / ((N : ℝ) ^ 2)
      ≤ ((N : ℝ) * (2 * ∑ d ∈ Finset.range N, c d)) / ((N : ℝ) ^ 2) := by
        exact div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    _ = 2 * ((∑ d ∈ Finset.range N, c d) / (N : ℝ)) := by
        rw [sq, mul_div_mul_left _ _ hNne, mul_div_assoc]

end StationaryWords.Fields.Planes
