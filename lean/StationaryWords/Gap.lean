-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

private theorem gap_integrable {μ : Law k} [IsProbabilityMeasure μ]
    {p : Field k → ℝ} (hp : Measurable p) (hs : ∀ y, p y ^ 2 = 1) :
    Integrable p μ := by
  refine (integrable_const (1 : ℝ)).mono' hp.aestronglyMeasurable ?_
  filter_upwards with y
  change ‖p y‖ ≤ (1 : ℝ)
  apply le_of_eq
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hs y, Real.sqrt_one]

private theorem gap_prod_bound {μ : Law k} [IsProbabilityMeasure μ]
    (f : Site k → Field k → ℝ)
    (hf : ∀ t, Measurable (f t))
    (hs : ∀ t y, f t y ^ 2 = 1)
    (c : ℝ) (hc : ∀ t, (∫ y, f t y ∂μ) = c)
    (s : Sites k) :
    Measurable (fun y => ∏ t ∈ s, f t y) ∧
    (∀ y, (∏ t ∈ s, f t y) ^ 2 = 1) ∧
    1 - (s.card : ℝ) * (1 - c) ≤ (∫ y, ∏ t ∈ s, f t y ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [integral_const]
  | @insert a s ha ih =>
    let g : Field k → ℝ := fun y => ∏ t ∈ s, f t y
    have hg : Measurable g := ih.1
    have hg2 : ∀ y, g y ^ 2 = 1 := ih.2.1
    have hind : 1 - (s.card : ℝ) * (1 - c) ≤ (∫ y, g y ∂μ) := ih.2.2
    have hmul : Measurable (fun y => f a y * g y) := (hf a).mul hg
    have hmul2 : ∀ y, (f a y * g y) ^ 2 = 1 := by
      intro y
      rw [mul_pow, hs a y, hg2 y, one_mul]
    have hfa : Integrable (f a) μ := gap_integrable (hf a) (hs a)
    have hgi : Integrable g μ := gap_integrable hg hg2
    have hmi : Integrable (fun y => f a y * g y) μ :=
      gap_integrable hmul hmul2
    have hsum : Integrable (fun y => f a y + g y) μ := hfa.add hgi
    have hlow : Integrable (fun y => f a y + g y - 1) μ :=
      hsum.sub (integrable_const (1 : ℝ))
    have hineq :
        (∫ y, f a y + g y - 1 ∂μ) ≤ (∫ y, f a y * g y ∂μ) := by
      refine integral_mono hlow hmi ?_
      intro y
      change f a y + g y - 1 ≤ f a y * g y
      have hu : f a y ≤ 1 := by
        nlinarith [hs a y, sq_nonneg (f a y - 1)]
      have hv : g y ≤ 1 := by
        nlinarith [hg2 y, sq_nonneg (g y - 1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
    have hone : (∫ _ : Field k, (1 : ℝ) ∂μ) = 1 := by
      simp [integral_const]
    rw [integral_sub hsum (integrable_const (1 : ℝ)),
      integral_add hfa hgi, hc a, hone] at hineq
    have hcard : (insert a s).card = s.card + 1 := by
      simp [ha]
    simp only [Finset.prod_insert ha, hcard, Nat.cast_add, Nat.cast_one]
    refine ⟨hmul, hmul2, ?_⟩
    refine le_trans ?_ hineq
    linarith only [hind]

theorem gap_from_doubling {q : ℕ} {μ : Law k} (hk : 3 ≤ k) (hq : k ≤ q)
    (hm : MomentField q μ) {n m : ℤ} (hn : Allowed q n) (hp : Allowed q m)
    (hne : n ≠ m)
    (hd : (∫ y, ∏ t ∈ (corner (0 : Site k) n ∪ corner 0 m), sign (y (t+t)) ∂μ) = 0) :
    |gamma μ n m| ≤ 1 - 1 / (2 * (k : ℝ)) := by
  classical
  letI : IsProbabilityMeasure μ := hm.1.1
  let E : Sites k := corner (0 : Site k) n ∪ corner 0 m
  have hdis := disjoint_corners (0 : Site k) hne
  have hq3 : 3 ≤ q := hk.trans hq
  have hn0 : n ≠ 0 := allowed_ne_zero hq3 hn
  have hm0 : m ≠ 0 := allowed_ne_zero hq3 hp
  have hcard : E.card = 2 * k := by
    dsimp only [E]
    rw [Finset.card_union_of_disjoint hdis, corner_card _ hn0,
      corner_card _ hm0, two_mul]
  have hex : (∫ y, X E y ∂μ) = gamma μ n m := by
    unfold gamma gram
    apply integral_congr_ae
    filter_upwards with y
    simp only [X, E, Finset.prod_union hdis]
  have hbound (σ : ℝ) (hσ : σ ^ 2 = 1) :
      1 - (2 * (k : ℝ)) * (1 - σ * gamma μ n m) ≤ 0 := by
    let f : Site k → Field k → ℝ := fun t y => σ * X E (shift t y)
    have hf : ∀ t, Measurable (f t) := by
      intro t
      change Measurable (fun y => σ * X E (shift t y))
      exact measurable_const.mul ((measurable_X E).comp (hm.1.2 t).measurable)
    have hs : ∀ t y, f t y ^ 2 = 1 := by
      intro t y
      dsimp only [f]
      rw [mul_pow, hσ, X_sq, one_mul]
    have hc : ∀ t, (∫ y, f t y ∂μ) = σ * gamma μ n m := by
      intro t
      have ht := hm.1.2 t
      have hmap : (∫ y, X E (shift t y) ∂μ) = (∫ y, X E y ∂μ) := by
        calc
          _ = (∫ y, X E y ∂Measure.map (shift t) μ) :=
            (integral_map ht.measurable.aemeasurable
              (measurable_X E).aestronglyMeasurable).symm
          _ = _ := by rw [ht.map_eq]
      dsimp only [f]
      rw [integral_const_mul, hmap, hex]
    have hzero : (∫ y, ∏ t ∈ E, f t y ∂μ) = 0 := by
      refine Eq.trans ?_ hd
      apply integral_congr_ae
      filter_upwards with y
      change (∏ t ∈ E, σ * X E (shift t y)) =
        ∏ t ∈ E, sign (y (t + t))
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, pow_mul,
        hσ, one_pow, one_mul, doubled_product]
    have hb := (gap_prod_bound (μ := μ) f hf hs (σ * gamma μ n m) hc E).2.2
    rw [hzero, hcard] at hb
    push_cast at hb
    exact hb
  have hk' : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hpos : 0 < 2 * (k : ℝ) := by positivity
  have hsign (σ : ℝ) (hσ : σ ^ 2 = 1) :
      σ * gamma μ n m ≤ 1 - 1 / (2 * (k : ℝ)) := by
    have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 - σ * gamma μ n m := by
      apply (div_le_iff₀ hpos).2
      linarith only [hbound σ hσ]
    linarith only [hdiv]
  apply abs_le.mpr
  constructor
  · linarith only [hsign (-1) (by norm_num)]
  · simpa using hsign 1 (by norm_num)

end StationaryWords.Fields
