-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Companion

@[expose] public section
noncomputable section

namespace StationaryWords.Words

open Filter MeasureTheory
open scoped Topology ENNReal

universe u

/-! Birkhoff convergence for continuous observables on the compact disk shift.
Apply the maximal ergodic theorem to g minus an invariant minorant of its upper
average. This does not require a formula for the ergodic conditional expectation. -/

namespace BoundedBirkhoff

variable {R : ℝ}

def averages (g : C(Word R, ℝ)) (x : Word R) : ℕ → ℝ :=
  fun n => birkhoffAverage ℝ (shift 1) g n x

def upper (g : C(Word R, ℝ)) (x : Word R) : ℝ := limsup (averages g x) atTop

lemma bound (g : C(Word R, ℝ)) (x : Word R) (n : ℕ) : |averages g x n| ≤ ‖g‖ := by
  rw [averages, birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, abs_div,
    Nat.abs_cast]
  by_cases hn : n = 0
  · simp [hn]
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))]
  unfold birkhoffSum
  calc
    _ ≤ ∑ j ∈ Finset.range n, |g ((shift 1)^[j] x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n, ‖g‖ := Finset.sum_le_sum fun _ _ => g.norm_coe_le_norm _
    _ = _ := by simp [mul_comm]

lemma above (g : C(Word R, ℝ)) (x : Word R) :
    IsBoundedUnder (· ≤ ·) atTop (averages g x) :=
  ⟨‖g‖, eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (bound g x n)).2)⟩

lemma cobounded (g : C(Word R, ℝ)) (x : Word R) :
    IsCoboundedUnder (· ≤ ·) atTop (averages g x) :=
  isCoboundedUnder_le_of_le atTop (x := -‖g‖) fun n => (abs_le.mp (bound g x n)).1

lemma upper_bound (g : C(Word R, ℝ)) (x : Word R) : ‖upper g x‖ ≤ ‖g‖ := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · apply le_limsup_of_le (above g x)
    intro b hb
    obtain ⟨n, hn⟩ := hb.exists
    exact (abs_le.mp (bound g x n)).1.trans hn
  · exact limsup_le_of_le (cobounded g x) (Eventually.of_forall fun n =>
      (abs_le.mp (bound g x n)).2)

lemma upper_integrable (g : C(Word R, ℝ)) (ν : Measure (Word R)) [IsFiniteMeasure ν] :
    Integrable (upper g) ν := by
  have hm : Measurable (upper g) :=
    Measurable.limsup (f := fun n => birkhoffAverage ℝ (shift 1) g n)
      (fun _ => measurable_birkhoffAverage (measurable_shift 1) g.continuous.measurable)
  exact Integrable.of_bound hm.aestronglyMeasurable ‖g‖ (Eventually.of_forall (upper_bound g))

lemma upper_eventually (g : C(Word R, ℝ)) (x : Word R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, averages g x n < upper g x + ε :=
  eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) (above g x)

lemma upper_le (g : C(Word R, ℝ)) (x y : Word R)
    (ht : Tendsto (fun n => averages g x n - averages g y n) atTop (𝓝 0)) :
    upper g x ≤ upper g y := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le (cobounded g x)
  filter_upwards [upper_eventually g y (half_pos hε),
    ht.eventually (gt_mem_nhds (half_pos hε))] with n hn hdiff
  linarith

lemma upper_invariant (g : C(Word R, ℝ)) : upper g ∘ shift 1 = upper g := by
  funext x
  have ht : Tendsto (fun n => averages g (shift 1 x) n - averages g x n) atTop (𝓝 0) :=
    tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ (isCompact_range g.continuous).isBounded
      (shift 1) x
  exact le_antisymm (upper_le g _ _ ht) (upper_le g _ _ (by simpa using ht.neg))

lemma positive_sum (g : C(Word R, ℝ)) (ε : ℝ) (hε : 0 < ε) (x : Word R) :
    0 < birkhoffSumSup (shift 1) (⇑g - fun z => upper g z - ε) x := by
  let a : Word R → ℝ := fun z => upper g z - ε
  have ha : a ∘ shift 1 = a := by
    funext z
    exact congrArg (· - ε) (congrFun (upper_invariant g) z)
  have hf : ∃ᶠ n in atTop, a x < averages g x n :=
    frequently_lt_of_lt_limsup (cobounded g x) (sub_lt_self _ hε)
  obtain ⟨n, hn, hn'⟩ := (hf.and_eventually (eventually_gt_atTop 0)).exists
  have hpos : 0 < birkhoffAverage ℝ (shift 1) (⇑g - a) n x := by
    rw [birkhoffAverage_sub_apply, birkhoffAverage_apply_of_comp_eq ℝ ha
      (by positivity : (n : ℝ) ≠ 0)]
    exact sub_pos.mpr hn
  have hs : 0 < birkhoffSum (shift 1) (⇑g - a) n x := by
    rw [birkhoffAverage, smul_eq_mul] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  rw [birkhoffSumSup]
  exact lt_iSup_iff.mpr ⟨n, EReal.coe_pos.mpr hs⟩


/-- The maximal ergodic lemma gives the integral inequality, including the
nonergodic case where the upper average need not be constant. -/
lemma integral_upper_le (g : C(Word R, ℝ)) (ν : Measure (Word R))
    (hν : Stationary (shift 1) ν) :
    (∫ x, upper g x ∂ν) ≤ ∫ x, g x ∂ν := by
  let _ := hν.1
  have hg : Integrable g ν :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := fun x => upper g x - ε
  have ha : Integrable a ν := (upper_integrable g ν).sub (integrable_const ε)
  have he : {x | 0 < birkhoffSumSup (shift 1) (⇑g - a) x} = Set.univ :=
    Set.eq_univ_iff_forall.mpr (positive_sum g ε hε)
  have hmax := setIntegral_birkhoffSumSup_nonneg ν hν.2 (hg.sub ha)
  rw [he, setIntegral_univ] at hmax
  have hdiff : 0 ≤ ∫ x, g x - (upper g x - ε) ∂ν := hmax
  rw [integral_sub hg ha, integral_sub (upper_integrable g ν) (integrable_const ε)] at hdiff
  simp only [integral_const, probReal_univ, one_smul] at hdiff
  linarith

lemma averages_neg (g : C(Word R, ℝ)) (x : Word R) (n : ℕ) :
    averages (-g) x n = -averages g x n :=
  birkhoffAverage_neg_apply (R := ℝ) (f := shift 1) (g := ⇑g) n x

lemma upper_pair_nonneg (g : C(Word R, ℝ)) : 0 ≤ upper g + upper (-g) := by
  intro x
  change 0 ≤ upper g x + upper (-g) x
  by_contra! h
  let ε := -(upper g x + upper (-g) x) / 3
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨n, hn, hn'⟩ := ((upper_eventually g x hε).and (upper_eventually (-g) x hε)).exists
  rw [averages_neg] at hn'
  unfold ε at hn hn'
  linarith

lemma upper_pair_ae (g : C(Word R, ℝ)) (ν : Measure (Word R)) (hν : Stationary (shift 1) ν) :
    ∀ᵐ x ∂ν, upper g x + upper (-g) x = 0 := by
  let _ := hν.1
  have h := upper_pair_nonneg g
  apply (integral_eq_zero_iff_of_nonneg h
    ((upper_integrable g ν).add (upper_integrable (-g) ν))).mp
  apply le_antisymm _ (integral_nonneg h)
  simp only [Pi.add_apply, integral_add (upper_integrable g ν) (upper_integrable (-g) ν)]
  have hneg := integral_upper_le (-g) ν hν
  simp only [neg_apply, integral_neg] at hneg
  linarith [integral_upper_le g ν hν]

theorem real_ae (g : C(Word R, ℝ)) (ν : Measure (Word R)) (hν : Stationary (shift 1) ν) :
    ∀ᵐ x ∂ν, Tendsto (averages g x) atTop (𝓝 (upper g x)) := by
  filter_upwards [upper_pair_ae g ν hν] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [upper_eventually g x hε, upper_eventually (-g) x hε] with n hn hn'
  rw [averages_neg] at hn'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem complex_ae (g : C(Word R, ℂ)) (ν : Measure (Word R)) (hν : Stationary (shift 1) ν) :
    ∀ᵐ x ∂ν, ∃ c, Tendsto (fun n => birkhoffAverage ℂ (shift 1) g n x) atTop (𝓝 c) := by
  let a : C(Word R, ℝ) := ⟨Complex.reCLM ∘ g, Complex.continuous_re.comp g.continuous⟩
  let b : C(Word R, ℝ) := ⟨Complex.imCLM ∘ g, Complex.continuous_im.comp g.continuous⟩
  filter_upwards [real_ae a ν hν, real_ae b ν hν] with x ha hb
  have ha' := (Complex.continuous_ofReal.tendsto _).comp ha
  have hb' := (Complex.continuous_ofReal.tendsto _).comp hb
  refine ⟨_, (ha'.add (hb'.mul_const Complex.I)).congr' (Eventually.of_forall ?_)⟩
  intro n
  have ar : averages a x n = (birkhoffAverage ℂ (shift 1) g n x).re :=
    (map_birkhoffAverage ℂ ℝ Complex.reCLM (shift 1) g n x).symm
  have ai : averages b x n = (birkhoffAverage ℂ (shift 1) g n x).im :=
    (map_birkhoffAverage ℂ ℝ Complex.imCLM (shift 1) g n x).symm
  change (averages a x n : ℂ) + (averages b x n : ℂ) * Complex.I = _
  rw [ar, ai, Complex.re_add_im]

end BoundedBirkhoff

/-- The conull-set input to 6.4, now with no outside ergodic theorem as a hypothesis. -/
theorem stationaryTests : claimStationaryTests := by
  apply stationaryTests_of_ae
  intro R ν f hν
  filter_upwards [BoundedBirkhoff.complex_ae (Companion.shifted 1 f) ν hν] with z hz
  obtain ⟨c, hc⟩ := hz
  refine ⟨c, hc.congr' (Eventually.of_forall ?_)⟩
  intro N
  rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul]
  exact StationaryTests.reindex f z N

/-- 6.4 with only the preceding printed theorem 6.3 as an explicit input. -/
theorem gridrank_from_pivots (pivots : claimPivots.{u}) : claimGridrank.{u} :=
  gridrank_of_companion companionLaw stationaryTests pivots

end StationaryWords.Words
