-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

private def prefixMax {X : Type} (T : X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => max 0 (f x + prefixMax T f n (T x))

private theorem prefixMax_nonneg {X : Type} (T : X → X) (f : X → ℝ)
    (n : ℕ) (x : X) : 0 ≤ prefixMax T f n x := by
  cases n with
  | zero => simp [prefixMax]
  | succ n =>
    rw [prefixMax]
    exact le_max_left _ _

private theorem prefixMax_step {X : Type} (T : X → X) (f : X → ℝ)
    (n : ℕ) (x : X) : prefixMax T f n x ≤ prefixMax T f (n + 1) x := by
  induction n generalizing x with
  | zero =>
    simp only [prefixMax]
    exact le_max_left _ _
  | succ n ih =>
    simp only [prefixMax]
    exact max_le_max le_rfl (add_le_add le_rfl (ih (T x)))

private theorem prefixMax_sum {X : Type} (T : X → X) (f : X → ℝ)
    (n : ℕ) (x : X) :
    (∑ j ∈ Finset.range n, f (T^[j] x)) ≤ prefixMax T f n x := by
  induction n generalizing x with
  | zero => simp [prefixMax]
  | succ n ih =>
    rw [Finset.sum_range_succ', prefixMax]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [add_comm]
    exact (add_le_add (le_refl (f x)) (ih (T x))).trans (le_max_right _ _)

private theorem prefixMax_measurable {X : Type} [MeasurableSpace X]
    {T : X → X} {f : X → ℝ} (hT : Measurable T) (hf : Measurable f)
    (n : ℕ) : Measurable (prefixMax T f n) := by
  induction n with
  | zero =>
    rw [prefixMax]
    exact measurable_const
  | succ n ih =>
    rw [prefixMax]
    exact measurable_const.max (hf.add (ih.comp hT))

private theorem prefixMax_integrable {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {f : X → ℝ}
    (hT : MeasurePreserving T μ μ) (hf : Measurable f)
    (hfi : Integrable f μ) (n : ℕ) : Integrable (prefixMax T f n) μ := by
  induction n with
  | zero =>
    rw [prefixMax]
    exact integrable_const _
  | succ n ih =>
    have hc : Integrable ((prefixMax T f n) ∘ T) μ := by
      refine (integrable_map_measure
        (prefixMax_measurable hT.measurable hf n).aestronglyMeasurable
        hT.measurable.aemeasurable).mp ?_
      rw [hT.map_eq]
      exact ih
    have hsum : Integrable (fun x => f x + prefixMax T f n (T x)) μ :=
      hfi.add hc
    refine hsum.norm.mono'
      (prefixMax_measurable hT.measurable hf (n + 1)).aestronglyMeasurable ?_
    filter_upwards with x
    change ‖prefixMax T f (n + 1) x‖ ≤ ‖f x + prefixMax T f n (T x)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (prefixMax_nonneg T f (n + 1) x),
      prefixMax, Real.norm_eq_abs]
    exact max_le (abs_nonneg _) (le_abs_self _)

private theorem prefixMax_bound {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) (v : X → ℝ)
    (hv : Measurable v) (hvi : Integrable v μ) (hv0 : ∀ x, 0 ≤ v x)
    (ε : ℝ) (n : ℕ) :
    (μ {x | 0 < prefixMax T (fun z => v z - ε) n x}).toReal * ε ≤
      ∫ x, v x ∂μ := by
  let f : X → ℝ := fun x => v x - ε
  let M := prefixMax T f
  let E : Set X := {x | 0 < M n x}
  have hf : Measurable f := hv.sub measurable_const
  have hfi : Integrable f μ := hvi.sub (integrable_const ε)
  have hm : Measurable (M n) := prefixMax_measurable hT.measurable hf n
  have hi : Integrable (M n) μ := prefixMax_integrable hT hf hfi n
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  have hind : Integrable (E.indicator (fun _ : X => ε)) μ :=
    (integrable_const ε).indicator hE
  have hc : Integrable (fun x => M n (T x)) μ := by
    refine (integrable_map_measure hm.aestronglyMeasurable
      hT.measurable.aemeasurable).mp ?_
    rw [hT.map_eq]
    exact hi
  have hpt : ∀ x, M n x + E.indicator (fun _ => ε) x ≤ v x + M n (T x) := by
    intro x
    have hs : M n x ≤ max 0 (v x - ε + M n (T x)) :=
      prefixMax_step T f n x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have hp : 0 < M n x := hx
      rcases le_max_iff.mp hs with h | h
      · exact (hp.not_ge h).elim
      · linarith
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hn : M n x ≤ 0 := le_of_not_gt hx
      exact hn.trans (add_nonneg (hv0 x) (prefixMax_nonneg T f n (T x)))
  have heq : (∫ x, M n (T x) ∂μ) = ∫ x, M n x ∂μ := by
    calc
      _ = ∫ x, M n x ∂(μ.map T) :=
        (integral_map hT.measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by rw [hT.map_eq]
  have hineq : (∫ x, M n x + E.indicator (fun _ => ε) x ∂μ) ≤
      ∫ x, v x + M n (T x) ∂μ :=
    integral_mono (hi.add hind) (hvi.add hc) hpt
  rw [integral_add hi hind, integral_add hvi hc, heq,
    integral_indicator hE, setIntegral_const, smul_eq_mul] at hineq
  change μ.real E * ε ≤ ∫ x, v x ∂μ
  linarith only [hineq]

private theorem maximal_small_threshold {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) (v : ℕ → X → ℝ)
    (hv : ∀ k, Measurable (v k)) (hvi : ∀ k, Integrable (v k) μ)
    (hv0 : ∀ k x, 0 ≤ v k x)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ k, (∫ x, v k x ∂μ) < δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ k, ∀ N : ℕ,
      (∑ j ∈ Finset.range N, v k (T^[j] x)) ≤ ε * N := by
  let B : Set X := {x | ¬ ∃ k, ∀ N : ℕ,
    (∑ j ∈ Finset.range N, v k (T^[j] x)) ≤ ε * N}
  rw [ae_iff]
  change μ B = 0
  by_contra hB
  have hpos : 0 < (μ B).toReal :=
    ENNReal.toReal_pos hB (measure_ne_top μ B)
  obtain ⟨k, hk⟩ := hsmall _ (mul_pos hpos hε)
  let f : X → ℝ := fun x => v k x - ε
  let E : ℕ → Set X := fun n => {x | 0 < prefixMax T f n x}
  have hmono : Monotone E := by
    refine monotone_nat_of_le_succ fun n => ?_
    intro x hx
    have hp : 0 < prefixMax T f n x := hx
    exact hp.trans_le (prefixMax_step T f n x)
  have hsub : B ⊆ ⋃ n, E n := by
    intro x hx
    by_contra hn
    simp only [B, Set.mem_ofPred_eq] at hx
    apply hx
    refine ⟨k, fun N => ?_⟩
    have hN : prefixMax T f N x ≤ 0 := by
      apply le_of_not_gt
      intro hp
      exact hn (mem_iUnion.mpr ⟨N, hp⟩)
    have hs : (∑ j ∈ Finset.range N, (v k (T^[j] x) - ε)) ≤ 0 :=
      (prefixMax_sum T f N x).trans hN
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sub_nonpos, mul_comm (N : ℝ)] at hs
    exact hs
  have hlim : Tendsto (fun n => μ (E n)) atTop (𝓝 (μ (⋃ n, E n))) :=
    tendsto_measure_iUnion_atTop hmono
  have hlim' : Tendsto (fun n => (μ (E n)).toReal) atTop
      (𝓝 ((μ (⋃ n, E n)).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim
  have hbound : (μ (⋃ n, E n)).toReal * ε ≤ ∫ x, v k x ∂μ := by
    apply le_of_tendsto (hlim'.mul_const ε)
    exact Eventually.of_forall fun n =>
      prefixMax_bound hT (v k) (hv k) (hvi k) (hv0 k) ε n
  have hle : (μ B).toReal * ε ≤ (μ (⋃ n, E n)).toReal * ε :=
    mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)) hε.le
  exact (hle.trans hbound).not_gt hk

theorem atomic_maximal_small {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {R : Z → Z} (hR : MeasurePreserving R μ μ)
    (u : ℕ → Z → ℂ) (hu : ∀ k, Integrable (u k) μ)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ k, (∫ y, ‖u k y‖ ∂μ) < δ) :
    ∀ᵐ y ∂μ, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range N, ‖u k (R^[n] y)‖) ≤ ε * N := by
  let v : ℕ → Z → ℝ := fun k y => ‖(hu k).aemeasurable.mk (u k) y‖
  have hv : ∀ k, Measurable (v k) := by
    intro k
    exact (hu k).aemeasurable.measurable_mk.norm
  have hv0 : ∀ k y, 0 ≤ v k y := fun k y => norm_nonneg _
  have heq (k : ℕ) : (fun y => ‖u k y‖) =ᵐ[μ] v k := by
    filter_upwards [(hu k).aemeasurable.ae_eq_mk] with y hy
    exact congrArg (fun z : ℂ => ‖z‖) hy
  have hvi : ∀ k, Integrable (v k) μ :=
    fun k => (hu k).norm.congr (heq k)
  have hsmall' : ∀ δ : ℝ, 0 < δ → ∃ k, (∫ y, v k y ∂μ) < δ := by
    intro δ hδ
    obtain ⟨k, hk⟩ := hsmall δ hδ
    refine ⟨k, ?_⟩
    rw [← integral_congr_ae (heq k)]
    exact hk
  have horbit : ∀ᵐ y ∂μ, ∀ k n : ℕ,
      ‖u k (R^[n] y)‖ = v k (R^[n] y) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun n => ?_
    have h : ∀ᵐ z ∂μ, ‖u k z‖ = v k z := heq k
    exact (hR.iterate n).quasiMeasurePreserving.ae h
  have hall : ∀ᵐ y ∂μ, ∀ r : ℕ, ∃ k, ∀ N : ℕ,
      (∑ n ∈ Finset.range N, v k (R^[n] y)) ≤ (1 / ((r : ℝ) + 1)) * N := by
    refine ae_all_iff.mpr fun r => ?_
    exact maximal_small_threshold hR v hv hvi hv0 hsmall'
      (1 / ((r : ℝ) + 1)) (by positivity)
  filter_upwards [hall, horbit] with y hy he
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hy r
  refine ⟨k, Eventually.of_forall fun N => ?_⟩
  calc
    (∑ n ∈ Finset.range N, ‖u k (R^[n] y)‖) =
        ∑ n ∈ Finset.range N, v k (R^[n] y) :=
      Finset.sum_congr rfl fun n _ => he k n
    _ ≤ (1 / ((r : ℝ) + 1)) * N := hk N
    _ ≤ ε * N := mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg N)

end StationaryWords.Shift
