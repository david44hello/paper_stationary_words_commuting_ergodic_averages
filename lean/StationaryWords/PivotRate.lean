-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PivotData

noncomputable section
namespace StationaryWords.Words.Grids
open MeasureTheory Filter Set
open scoped Topology ENNReal

universe u
variable {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ}
  {X : Model k R Y} {B : Set Y} {K U : Set (Word R)}
  {N : ℕ → ℕ} {γ γ' : Measure (Word R)}

private def testSum (ρ : Measure (Word R)) (f : C(Word R, ℝ)) (d : ℤ) (M : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M, ∫ z, f (shift (d * n) z) ∂ρ

/-- Use exactly the same lengths for the positive and negative directions.
The factor from the starting set restores the unnormalized image measure. -/
private lemma testSum_limit {d : ℤ} (hi : IntegratedAlong X B d N γ) (f : C(Word R, ℝ)) :
    Tendsto (fun j => testSum (X.imageLaw B) f d (N j) / N j)
      atTop (𝓝 (X.μ.real B * ∫ z, f z ∂γ)) := by
  have := X.prob
  have : IsFiniteMeasure (X.imageLaw B) := by unfold Model.imageLaw; infer_instance
  let g : C(Word R, ℂ) := ⟨fun z => f z, Complex.continuous_ofReal.comp f.continuous⟩
  have hb : 0 < X.μ.real B := ENNReal.toReal_pos hi.2.1.ne' (measure_ne_top _ _)
  have he (M : ℕ) :
      (∫ z, g z ∂orbitLaw (X.imageLaw B) (X.μ B) d M).re =
        (X.μ.real B)⁻¹ * (testSum (X.imageLaw B) f d M / M) := by
    rw [Companion.integral_orbit]
    simp only [g, ContinuousMap.coe_mk, integral_complex_ofReal, Complex.real_smul,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def, testSum, mul_inv]
    ring
  have ht := hi.2.2.2.2 g
  have hg : (∫ z, g z ∂γ) = Complex.ofReal (∫ z, f z ∂γ) := integral_complex_ofReal
  rw [hg] at ht
  have hr := (Complex.continuous_re.tendsto _).comp ht
  simpa only [Function.comp_def, he, Complex.ofReal_re, ← mul_assoc,
    mul_inv_cancel₀ hb.ne', one_mul] using hr.const_mul (X.μ.real B)

/-- A nonnegative test equal to one off U bounds the bad starting mass
at every lag, before imposing the fixed separation cutoff. -/
private lemma bad_start_le (X : Model k R Y) (B : Set Y) (ho : IsOpen U)
    (f : C(Word R, ℝ)) (hone : EqOn f 1 Uᶜ) (hf : ∀ z, 0 ≤ f z) (d : ℤ) :
    X.μ.real (starts X B (shift d ⁻¹' Uᶜ)) ≤ ∫ z, f (shift d z) ∂X.imageLaw B := by
  have := X.prob
  have : IsFiniteMeasure (X.imageLaw B) := by unfold Model.imageLaw; infer_instance
  have hm : MeasurableSet (shift d ⁻¹' Uᶜ) := measurable_shift d ho.measurableSet.compl
  have he : X.μ.real (starts X B (shift d ⁻¹' Uᶜ)) = (X.imageLaw B).real (shift d ⁻¹' Uᶜ) := by
    rw [Model.imageLaw, measureReal_def, measureReal_def, Measure.map_apply X.measurable_word hm,
      Measure.restrict_apply (X.measurable_word hm)]
    rfl
  rw [he, ← integral_indicator_one hm]
  have hcont : Continuous (fun z => f (shift d z)) :=
    f.continuous.comp (StationaryTests.continuous_shift d)
  refine integral_mono ((integrable_const _).indicator hm)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro z
  by_cases hz : z ∈ shift d ⁻¹' Uᶜ
  · rw [indicator_of_mem hz]
    exact (hone hz).ge
  · rw [indicator_of_notMem hz]
    exact hf _

/-- On either side of zero at most L positive indices incur the full cost. -/
private lemma side_loss (X : Model k R Y) (B : Set Y) (ho : IsOpen U) (L M : ℕ)
    (f : C(Word R, ℝ)) (hone : EqOn f 1 Uᶜ) (hf : ∀ z, 0 ≤ f z)
    (d : ℤ) (hd : |d| = 1) :
    ∑ n ∈ Finset.Icc 1 M, loss X B U L (d * n) ≤ L + testSum (X.imageLaw B) f d M := by
  have hsmall : ∑ n ∈ Finset.Icc 1 M, (if n ≤ L then (1 : ℝ) else 0) ≤ L := by
    rw [Finset.sum_boole]
    have hsub : (Finset.Icc 1 M).filter (fun n => n ≤ L) ⊆ Finset.Icc 1 L := by
      intro n hn
      obtain ⟨hi, hl⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hl⟩
    exact Nat.cast_le.mpr (by simpa [Nat.card_Icc] using Finset.card_le_card hsub)
  refine le_trans ?_ (add_le_add hsmall le_rfl)
  rw [testSum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have he : |d * (n : ℤ)| ≤ L ↔ n ≤ L := by
    rw [abs_mul, hd, one_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
    omega
  rw [loss, if_congr he rfl rfl]
  by_cases hn : n ≤ L
  · rw [ite_eq_left hn, ite_eq_left hn]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => hf _)
  · rw [ite_eq_right hn, ite_eq_right hn, zero_add]
    exact bad_start_le X B ho f hone hf _

private lemma split_lags (g : ℤ → ℝ) (M : ℕ) :
    ∑ d ∈ Finset.Icc (-(M : ℤ)) M, g d =
      g 0 + (∑ n ∈ Finset.Icc 1 M, g (1 * (n : ℤ))) +
        ∑ n ∈ Finset.Icc 1 M, g (-1 * (n : ℤ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have he : Finset.Icc (-((M+1 : ℕ) : ℤ)) ((M+1 : ℕ) : ℤ) =
        insert (-((M+1 : ℕ) : ℤ)) (insert ((M+1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
      ext d
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hn : Finset.Icc 1 (M+1) = insert (M+1) (Finset.Icc 1 M) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [he, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, hn,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [one_mul, neg_mul]
    ring

/-- Extend the symmetric interval to ±M by nonnegativity. The separation
charge is at most 2L+1 including zero, independent of M. -/
private lemma loss_bound (X : Model k R Y) (B : Set Y) (ho : IsOpen U) (L M : ℕ)
    (f : C(Word R, ℝ)) (hone : EqOn f 1 Uᶜ) (hf : ∀ z, 0 ≤ f z) :
    ∑ d ∈ Finset.Icc (-((k * (M / k) : ℕ) : ℤ)) ((k * (M / k) : ℕ) : ℤ), loss X B U L d ≤
      (2 * (L : ℝ) + 1) + testSum (X.imageLaw B) f 1 M + testSum (X.imageLaw B) f (-1) M := by
  have hl : ((k * (M / k) : ℕ) : ℤ) ≤ M := by exact_mod_cast Nat.mul_div_le M k
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc (neg_le_neg hl) hl) (fun d _ _ => loss_nonneg X B U L d)).trans ?_
  rw [split_lags]
  have he : loss X B U L 0 = 1 := by simp [loss]
  have hp := side_loss X B ho L M f hone hf 1 (by norm_num)
  have hn := side_loss X B ho L M f hone hf (-1) (by norm_num)
  linarith only [he, hp, hn]

/-- Failure at H = M / k gives a lower bound for the two directional
averages and the separation charge, up to the floor error k/M. -/
private lemma floor_bound {M : ℕ} (hk : 1 ≤ k) (hM : k ≤ M)
    {ε s c a b : ℝ} (hε : 0 ≤ ε) (hl : ε ≤ s / ((M / k : ℕ) : ℝ))
    (hu : s ≤ c + a + b) :
    ε * (1 - (k : ℝ) / M) ≤ k * (c / M + a / M + b / M) := by
  have hpos : 0 < M := hk.trans hM
  have hm : (0 : ℝ) < M := by positivity
  have hq : (0 : ℝ) < ((M / k : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hM hk
  have hd : M ≤ k + k * (M / k) := by
    have hr := Nat.mod_lt M hk
    have he := Nat.mod_add_div M k
    omega
  have hd' : (M : ℝ) - k ≤ k * ((M / k : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add', ← Nat.cast_mul, ← Nat.cast_add]
    exact_mod_cast hd
  have hmul := ((le_div_iff₀ hq).mp hl).trans hu
  calc
    _ = (ε * ((M : ℝ) - k)) / M := by rw [mul_div_assoc, sub_div, div_self hm.ne']
    _ ≤ (ε * (k * ((M / k : ℕ) : ℝ))) / M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hε) hm.le
    _ = (k * (ε * ((M / k : ℕ) : ℝ))) / M := by rw [mul_left_comm ε]
    _ ≤ (k * (c + a + b)) / M := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)) hm.le
    _ = _ := by rw [mul_div_assoc, add_div, add_div]

private lemma limit_le_compl (X : Model k R Y) (B : Set Y) (hK : IsCompact K)
    (γ : Measure (Word R)) [IsProbabilityMeasure γ] (f : C(Word R, ℝ))
    (hzero : EqOn f 0 K) (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    X.μ.real B * (∫ z, f z ∂γ) ≤ γ.real Kᶜ := by
  have := X.prob
  refine (mul_le_of_le_one_left (integral_nonneg fun z => (hf z).1)
    (show X.μ.real B ≤ 1 from measureReal_le_one)).trans ?_
  rw [← integral_indicator_one hK.measurableSet.compl]
  refine integral_mono
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const _).indicator hK.measurableSet.compl) ?_
  intro z
  by_cases hz : z ∈ K
  · rw [indicator_of_notMem (show z ∉ Kᶜ from not_not.mpr hz)]
    exact (hzero hz).le
  · rw [indicator_of_mem (show z ∈ Kᶜ from hz)]
    exact (hf z).2

/-- Theorem 6.3, two-sided shift loss. Both directional laws are tested on
the same subsequence, with one continuous majorant for the complement of U. -/
public theorem cheap_of_both {Y : Type*} [MeasurableSpace Y] {k : ℕ} {R : ℝ}
    {X : Model k R Y} {B : Set Y} {γ γ' : Measure (Word R)} {N : ℕ → ℕ}
    (hk : 1 ≤ k) (hi : IntegratedAlong X B 1 N γ) (hi' : IntegratedAlong X B (-1) N γ')
    {K U : Set (Word R)} (hK : IsCompact K) (ho : IsOpen U) (hsub : K ⊆ U)
    (L : ℕ) {ε : ℝ} (h : (k : ℝ) * (γ.real Kᶜ + γ'.real Kᶜ) < ε) :
    cheap X B U L ε := by
  have := Companion.limit_probability X B N 1 γ hi
  have := Companion.limit_probability X B N (-1) γ' hi'
  obtain ⟨f, hzero, hone, hf⟩ := exists_continuous_zero_one_of_isClosed
    hK.isClosed ho.isClosed_compl (disjoint_left.mpr fun _ hz hu => hu (hsub hz))
  have hε : 0 ≤ ε := (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg measureReal_nonneg measureReal_nonneg)).trans h.le
  have hlim := (mul_le_mul_of_nonneg_left
    (add_le_add (limit_le_compl X B hK γ f hzero hf) (limit_le_compl X B hK γ' f hzero hf))
    (Nat.cast_nonneg (α := ℝ) k)).trans_lt h
  have hn := hi.2.2.1
  have hz (x : ℝ) : Tendsto (fun j => x / (N j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hl : Tendsto (fun j => ε * (1 - (k : ℝ) / N j)) atTop (𝓝 ε) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hz k)).const_mul ε
  have hr := (((hz (2 * L + 1)).add (testSum_limit hi f)).add
    (testSum_limit hi' f)).const_mul (k : ℝ)
  rw [zero_add] at hr
  obtain ⟨j, hj, hj'⟩ := ((hn.eventually (eventually_ge_atTop k)).and
    (hr.eventually_lt hl hlim)).exists
  have hq : 1 ≤ N j / k := Nat.div_pos hj hk
  refine ⟨N j / k, hq, lt_of_not_ge fun hbad => ?_⟩
  exact (not_le_of_gt hj') (floor_bound hk hj hε hbad
    (loss_bound X B ho L (N j) f hone (fun z => (hf z).1)))

end StationaryWords.Words.Grids
