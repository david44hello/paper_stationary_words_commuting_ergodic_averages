-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridTerms

noncomputable section
namespace StationaryWords.Words.Grids
open MeasureTheory Filter Set
open scoped Topology ENNReal

universe u
variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}
  {X : Model k R Y} {B A : Set Y} {C : Set (Word R)}
  {N : ℕ → ℕ} {γ : Measure (Word R)}

/-- Enlarge the starting set and majorize the return indicator. No assumption
on the measurability of the original starting set is needed. -/
public lemma return_majorant (hc : IsCompact C) (hs : starts X B C ⊆ A)
    (ha : MeasurableSet A) (f : C(Word R, ℝ)) (hone : EqOn f 1 C)
    (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) (d : ℕ) :
    returns X (starts X B C) C d ≤ ∫ y in A, f (shift d (X.word y)) ∂X.μ := by
  have := X.prob
  let T (y : Y) := shift d (X.word y)
  have ht : Measurable T := (measurable_shift _).comp X.measurable_word
  have he : MeasurableSet (T ⁻¹' C) := ht hc.measurableSet
  have hint : Integrable (fun y => f (T y)) (X.μ.restrict A) := by
    refine Integrable.of_bound (f.continuous.measurable.comp ht).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf (T y)).1]
      exact (hf (T y)).2
  calc
    X.μ.real (T ⁻¹' C ∩ starts X B C) ≤ X.μ.real (T ⁻¹' C ∩ A) :=
      measureReal_mono (fun _ hy => ⟨hy.1, hs hy.2⟩)
    _ ≤ ∫ y in A, f (T y) ∂X.μ := by
      rw [← measureReal_restrict_apply' ha, ← integral_indicator_one he]
      refine integral_mono ((integrable_const _).indicator he) hint ?_
      intro y
      by_cases hy : T y ∈ C
      · rw [indicator_of_mem (show y ∈ T ⁻¹' C from hy)]
        exact (hone hy).ge
      · rw [indicator_of_notMem (show y ∉ T ⁻¹' C from hy)]
        exact (hf (T y)).1

/-- The zero lag costs at most one. All remaining summands are dominated by
the terms of the positive-prefix average through n. -/
private lemma prefix_bound (hc : IsCompact C) (hs : starts X B C ⊆ A)
    (ha : MeasurableSet A) (f : C(Word R, ℝ)) (hone : EqOn f 1 C)
    (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) {l n : ℕ} (hl : l ≤ n) (hn : 0 < n) :
    ∑ d ∈ Finset.Icc 0 l, returns X (starts X B C) C d ≤ 1 + n * estimate X A f n := by
  have := X.prob
  have he : Finset.Icc 0 l = insert 0 (Finset.Icc 1 l) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsub : Finset.Icc 1 l ⊆ Finset.Icc 1 n :=
    Finset.Icc_subset_Icc le_rfl hl
  rw [he, Finset.sum_insert (by simp), estimate, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  refine add_le_add (show returns X (starts X B C) C 0 ≤ 1 from measureReal_le_one) ?_
  refine (Finset.sum_le_sum (fun d _ => return_majorant hc hs ha f hone hf d)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
    integral_nonneg fun y => (hf _).1

/-- Clear the floor denominator using n - k ≤ k * (n / k). Only k/n and
the zero-lag error 1/n will need to vanish in the limit. -/
private lemma clear_floor {n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    {p c s e : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hc₁ : p ≤ c * (s / ((n / k : ℕ) : ℝ))) (hs : s ≤ 1 + n * e) :
    p * (1 - (k : ℝ) / n) ≤ (k : ℝ) * c * (1 / (n : ℝ) + e) := by
  have hn' : 0 < n := hk.trans hn
  have hnR : (0 : ℝ) < n := by positivity
  have hq : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hn hk
  have hd : n ≤ k + k * (n / k) := by
    have hm := Nat.mod_lt n hk
    have he := Nat.mod_add_div n k
    omega
  have hd' : (n : ℝ) - k ≤ k * ((n / k : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add', ← Nat.cast_mul, ← Nat.cast_add]
    exact_mod_cast hd
  rw [← mul_div_assoc, le_div_iff₀ hq] at hc₁
  have hmul := hc₁.trans (mul_le_mul_of_nonneg_left hs hc)
  calc
    _ = (p * ((n : ℝ) - k)) / n := by
      rw [mul_div_assoc, sub_div, div_self hnR.ne']
    _ ≤ (p * (k * ((n / k : ℕ) : ℝ))) / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hp) hnR.le
    _ = (k * (p * ((n / k : ℕ) : ℝ))) / n := by rw [mul_left_comm p]
    _ ≤ (k * (c * (1 + n * e))) / n := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)) hnR.le
    _ = _ := by
      rw [← mul_assoc, mul_div_assoc, add_div, mul_div_cancel_left₀ _ hnR.ne']

private lemma squeeze_test (hk : 1 ≤ k) (hc : IsCompact C)
    (hs : starts X B C ⊆ A) (ha : MeasurableSet A)
    (hcnt : CountBound X B m) (hn : Tendsto N atTop atTop) (ht : AveragesTo X A N γ)
    (f : C(Word R, ℝ)) (hone : EqOn f 1 C) (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    (X.μ.real (starts X B C)) ^ (m^k) ≤
      ((k * m^k * (m^k - 1) : ℕ) : ℝ) * X.μ.real A * ∫ z, f z ∂γ := by
  let p := (X.μ.real (starts X B C)) ^ (m^k)
  let c := ((m^k * (m^k - 1) : ℕ) : ℝ)
  have hz (x : ℝ) : Tendsto (fun j => x / (N j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hl : Tendsto (fun j => p * (1 - (k : ℝ) / N j)) atTop (𝓝 p) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hz k)).const_mul p
  have hr := ((hz 1).add (ht f)).const_mul ((k : ℝ) * c)
  rw [zero_add] at hr
  have he : ((k * m^k * (m^k - 1) : ℕ) : ℝ) = k * c := by
    rw [Nat.mul_assoc, Nat.cast_mul]
  rw [he, mul_assoc ((k : ℝ) * c)]
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [hn.eventually (eventually_ge_atTop k)] with j hj
  have hq : 1 ≤ N j / k := Nat.div_pos hj hk
  exact clear_floor hk hj (pow_nonneg measureReal_nonneg _) (Nat.cast_nonneg _)
    (hcnt C hc _ hq)
    (prefix_bound hc hs ha f hone hf (Nat.mul_div_le (N j) k) (hk.trans hj))

/-- Choose a continuous majorant that vanishes outside U and whose integral
is at most the mass of U. -/
public lemma open_test [IsProbabilityMeasure γ] (hc : IsCompact C)
    {U : Set (Word R)} (hU : IsOpen U) (hsub : C ⊆ U) :
    ∃ f : C(Word R, ℝ), EqOn f 1 C ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧
      (∫ z, f z ∂γ) ≤ γ.real U := by
  obtain ⟨f, hzero, hone, hf⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl hc.isClosed (disjoint_left.mpr fun _ hz hC => hz (hsub hC))
  refine ⟨f, hone, hf, ?_⟩
  rw [← integral_indicator_one hU.measurableSet]
  refine integral_mono
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const _).indicator hU.measurableSet) ?_
  intro z
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz]
    exact (hf z).2
  · rw [indicator_of_notMem hz]
    exact (hzero hz).le

/-- Section 6.1, compact-set estimate after the counting inequality. -/
public theorem squeeze_count {Y : Type*} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}
    {X : Model k R Y} {B A : Set Y} {C : Set (Word R)}
    {N : ℕ → ℕ} {γ : Measure (Word R)} [IsProbabilityMeasure γ]
    (hk : 1 ≤ k) (hc : IsCompact C) (hs : starts X B C ⊆ A) (ha : MeasurableSet A)
    (hcnt : CountBound X B m) (hn : Tendsto N atTop atTop) (ht : AveragesTo X A N γ) :
    (X.μ.real (starts X B C))^(m^k) ≤
      ((k * m^k * (m^k - 1) : ℕ) : ℝ) * X.μ.real A * γ.real C := by
  let K := ((k * m^k * (m^k - 1) : ℕ) : ℝ) * X.μ.real A
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hlim : Tendsto (fun r : ℝ => K * r) (𝓝[>] (γ.real C)) (𝓝 (K * γ.real C)) :=
    (continuous_const.mul continuous_id).continuousWithinAt.tendsto
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hlt : γ C < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hr
  obtain ⟨U, hsub, hU, hmass⟩ := Set.exists_isOpen_lt_of_lt _ _ hlt
  obtain ⟨f, hone, hf, hint⟩ := open_test (γ := γ) hc hU hsub
  exact (squeeze_test hk hc hs ha hcnt hn ht f hone hf).trans
    (mul_le_mul_of_nonneg_left (hint.trans (ENNReal.toReal_lt_of_lt_ofReal hmass).le) hK)

end StationaryWords.Words.Grids
