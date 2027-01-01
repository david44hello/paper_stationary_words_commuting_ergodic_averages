-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
public import StationaryWords.AtomicMaximal
public import StationaryWords.AtomicMean
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset

/-- The one-sided sequence used in Theorem 5.7, beginning at coordinate 1. -/
def atomicWeight (a : Word) (n : ℕ) : ℂ := sign (a ((n + 1 : ℕ) : ℤ))

@[simp] theorem norm_atomicWeight (a : Word) (n : ℕ) : ‖atomicWeight a n‖ = 1 := by
  simp [atomicWeight, sign]; split <;> simp

/-- A residue class is indexed from the beginning of the prefix. -/
def AtomicResidues (a : Word) (q : ℕ) : Prop :=
  ∀ r < q, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
    ∑ n ∈ range N, if n % q = r then atomicWeight a n else 0) atTop (𝓝 0)

/-- Strict slack in the discrepancy bound absorbs the finite endpoints. -/
def AtomicDiscrepancy (a : Word) (q : ℕ) (δ : ℝ) : Prop :=
  ∀ i : ℕ, ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ range N, ‖atomicWeight a n - atomicWeight a (q*i + n)‖) ≤ δ * N

def atomicSum (a : Word) (x : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ range N, atomicWeight a n * x n

theorem atomicSum_periodic {a : Word} {q : ℕ} (hq : 0 < q)
    (hr : AtomicResidues a q) (x : ℕ → ℂ) (hx : ∀ n, x (q+n) = x n) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * atomicSum a x N) atTop (𝓝 0) := by
  have hper (n k : ℕ) : x (n + q*k) = x n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ q, hx, ih]
  have hmod (n : ℕ) : x (n%q) = x n := by
    exact (hper (n%q) (n/q)).symm.trans (congrArg x (Nat.mod_add_div n q))
  have h := tendsto_finsetSum (range q) (fun r h =>
    (hr r (mem_range.mp h)).mul_const (x r))
  simp only [zero_mul, sum_const_zero] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [atomicSum, mul_assoc, sum_mul]
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simp [ite_mul, Nat.mod_lt n hq, hmod]

theorem atomic_endpoint (f : ℕ → ℂ) (B : ℝ) (hb : ∀ n, ‖f n‖ ≤ B) (d N : ℕ) :
    ‖(∑ n ∈ range N, f (d+n)) - ∑ n ∈ range N, f n‖ ≤ 2*d*B := by
  have h := sum_range_add f d N
  rw [Nat.add_comm, sum_range_add] at h
  have he : (∑ n ∈ range N, f (d+n)) - ∑ n ∈ range N, f n =
      (∑ n ∈ range d, f (N+n)) - ∑ n ∈ range d, f n := by
    linear_combination -h
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_sum_le_of_le (range d) (f := fun n => f (N+n))
    (n := fun _ => B) (fun n _ => hb _)
  have h2 := norm_sum_le_of_le (range d) (f := f) (n := fun _ => B) (fun n _ => hb _)
  simp only [sum_const, card_range, nsmul_eq_mul] at h1 h2
  linarith

theorem atomicSum_shift {a : Word} {q : ℕ} {δ : ℝ}
    (hd : AtomicDiscrepancy a q δ) (x : ℕ → ℂ) {B : ℝ} (hb : ∀ n, ‖x n‖ ≤ B)
    (i : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ‖atomicSum a (fun n => x (q*i+n)) N - atomicSum a x N‖ ≤
      (δ * B + η) * N := by
  let d := q*i
  have hB := (norm_nonneg _).trans (hb 0)
  have ht : ∀ᶠ N : ℕ in atTop, 2*d*B / η ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hd i, ht] with N hn he
  have hend := atomic_endpoint (fun n => atomicWeight a n * x n) B
    (fun n => by simpa [norm_mul] using hb n) d N
  unfold atomicSum
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ range N,
    atomicWeight a (d+n) * x (d+n)) _).trans ?_
  rw [← sum_sub_distrib]
  have h1 : ‖∑ n ∈ range N, (atomicWeight a n * x (d+n) -
      atomicWeight a (d+n) * x (d+n))‖ ≤ δ * N * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hB)
    rw [sum_mul]
    apply norm_sum_le_of_le
    intro n _
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have h2 := (div_le_iff₀ hη).mp he
  exact (add_le_add h1 hend).trans (by linarith)

theorem atomicSum_average {a : Word} {q : ℕ} {δ : ℝ}
    (hd : AtomicDiscrepancy a q δ) (x : ℕ → ℂ) {B : ℝ} (hb : ∀ n, ‖x n‖ ≤ B)
    (L : ℕ) (hL : 0 < L) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      ‖atomicSum a (fun n => (L : ℂ)⁻¹ * ∑ i ∈ range L, x (q*i+n)) N -
        atomicSum a x N‖ ≤ (δ * B + η) * N := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range L,
      ‖atomicSum a (fun n => x (q*i+n)) N - atomicSum a x N‖ ≤ (δ * B + η) * N :=
    (Finset.eventually_all _).mpr (fun i _ => atomicSum_shift hd x hb i η hη)
  filter_upwards [h] with N hn
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : atomicSum a (fun n => (L : ℂ)⁻¹ * ∑ i ∈ range L, x (q*i+n)) N -
      atomicSum a x N = (L : ℂ)⁻¹ *
        ∑ i ∈ range L, (atomicSum a (fun n => x (q*i+n)) N - atomicSum a x N) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hL']
    unfold atomicSum
    rw [sum_comm (s := range L), mul_sum]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [← mul_sum]
    ring
  rw [he, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  simpa [nsmul_eq_mul] using norm_sum_le_of_le (range L)
    (n := fun _ => (δ * B + η) * N) hn

theorem atomicSum_error (a : Word) (x y : ℕ → ℂ) (N : ℕ) :
    ‖atomicSum a x N - atomicSum a y N‖ ≤ ∑ n ∈ range N, ‖x n - y n‖ := by
  unfold atomicSum
  rw [← sum_sub_distrib]
  apply norm_sum_le_of_le
  intro n _
  rw [← mul_sub, norm_mul, norm_atomicWeight, one_mul]

theorem atomicSum_small {a : Word} {x : ℕ → ℂ}
    (h : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * atomicSum a x N) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖atomicSum a x N‖ ≤ ε * N := by
  filter_upwards [Metric.tendsto_nhds.mp h ε hε, eventually_gt_atTop 0] with N hn hN
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_lt_iff₀ (by positivity), mul_comm] at hn
  exact hn.le

theorem atomicSum_limit {a : Word} {x : ℕ → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ‖atomicSum a x N‖ ≤ ε * N) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * atomicSum a x N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/2) (by positivity), eventually_gt_atTop 0] with N hn hN
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_lt_iff₀ (by positivity), mul_comm]
  exact hn.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (by positivity))

/-- Weak maximal control for a countable family with arbitrarily small L¹ errors. -/
def AtomicMaximalPrinciple : Prop :=
  ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {R : Z → Z}, MeasurePreserving R μ μ →
    ∀ u : ℕ → Z → ℂ, (∀ k, Integrable (u k) μ) →
    (∀ δ : ℝ, 0 < δ → ∃ k, (∫ y, ‖u k y‖ ∂μ) < δ) →
    ∀ᵐ y ∂μ, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range N, ‖u k (R^[n] y)‖) ≤ ε * N

/-- L¹ approximation of an invariant observable by finite averages. -/
def AtomicMeanPrinciple : Prop :=
  ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {T : Z → Z}, MeasurePreserving T μ μ →
    ∀ g : Z → ℂ, Integrable g μ → ∀ B : ℝ, (∀ y, ‖g y‖ ≤ B) →
    ∃ F : Z → ℂ, Integrable F μ ∧ (∀ᵐ y ∂μ, F (T y) = F y) ∧
      ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
        (∫ y, ‖((k + 1 : ℕ) : ℂ)⁻¹ *
          (∑ i ∈ range (k+1), g (T^[i] y)) - F y‖ ∂μ) < δ

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {R : Z → Z}

theorem atomic_fixed_scale (hm : AtomicMaximalPrinciple) (hv : AtomicMeanPrinciple)
    {a : Word} {q : ℕ} {δ : ℝ} (hq : 0 < q) (hr : AtomicResidues a q)
    (hd : AtomicDiscrepancy a q δ) (hR : MeasurePreserving R μ μ)
    (g : Z → ℂ) (hg : Integrable g μ) (B : ℝ) (hb : ∀ y, ‖g y‖ ≤ B) :
    ∀ᵐ y ∂μ, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ‖atomicSum a (fun n => g (R^[n] y)) N‖ ≤ (δ * B + 3 * η) * N := by
  obtain ⟨F, hF, hi, ha⟩ := hv (hR.iterate q) g hg B hb
  let A (k : ℕ) (z : Z) := ((k+1 : ℕ) : ℂ)⁻¹ *
    ∑ i ∈ range (k+1), g ((R^[q])^[i] z)
  let u (k : ℕ) (z : Z) := A k z - F z
  have hu : ∀ k, Integrable (u k) μ := by
    intro k
    refine Integrable.sub (Integrable.const_mul ?_ _) hF
    apply integrable_finsetSum
    intro i _
    exact (((hR.iterate q).iterate i).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hp : ∀ᵐ y ∂μ, ∀ n : ℕ, F (R^[q+n] y) = F (R^[n] y) := by
    apply ae_all_iff.mpr
    intro n
    simp only [Function.iterate_add_apply]
    exact (hR.iterate n).quasiMeasurePreserving.ae hi
  filter_upwards [hp, hm hR u hu ha] with y hy hy'
  intro η hη
  obtain ⟨k, hk⟩ := hy' η hη
  have hs := atomicSum_small (atomicSum_periodic hq hr (fun n => F (R^[n] y)) hy) hη
  have he := atomicSum_average hd (fun n => g (R^[n] y)) (fun _ => hb _) (k+1)
    (Nat.succ_pos _) η hη
  simp only [Function.iterate_add_apply, Function.iterate_mul] at he
  filter_upwards [hs, he, hk] with N hs' he' hk'
  let X := atomicSum a (fun n => g (R^[n] y)) N
  let Y := atomicSum a (fun n => A k (R^[n] y)) N
  let W := atomicSum a (fun n => F (R^[n] y)) N
  have h1 : ‖Y - X‖ ≤ (δ * B + η) * N := he'
  have h2 : ‖Y - W‖ ≤ η * N :=
    (atomicSum_error a (fun n => A k (R^[n] y)) (fun n => F (R^[n] y)) N).trans hk'
  have h3 : ‖W‖ ≤ η * N := hs'
  change ‖X‖ ≤ _
  have h4 := norm_sub_le_norm_sub_add_norm_sub X Y W
  rw [norm_sub_rev X Y] at h4
  have h5 := norm_le_norm_sub_add X W
  linarith

/-- The two deterministic estimates needed from the word construction. -/
def AtomicScales (a : Word) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ q : ℕ, 0 < q ∧ AtomicResidues a q ∧ AtomicDiscrepancy a q δ

theorem atomic_bounded (hm : AtomicMaximalPrinciple) (hv : AtomicMeanPrinciple)
    {a : Word} (hs : AtomicScales a) (hR : MeasurePreserving R μ μ)
    (g : Z → ℂ) (hg : Integrable g μ) (B : ℝ) (hb : ∀ y, ‖g y‖ ≤ B) :
    ∀ᵐ y ∂μ, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      atomicSum a (fun n => g (R^[n] y)) N) atTop (𝓝 0) := by
  have h : ∀ᵐ y ∂μ, ∀ j : ℕ, ∀ᶠ N : ℕ in atTop,
      ‖atomicSum a (fun n => g (R^[n] y)) N‖ ≤ (1 / ((j : ℝ)+1) * B +
        3 * (1 / ((j : ℝ)+1))) * N := by
    apply ae_all_iff.mpr
    intro j
    obtain ⟨q, hq, hr, hd⟩ := hs (1 / ((j : ℝ)+1)) (by positivity)
    filter_upwards [atomic_fixed_scale hm hv hq hr hd hR g hg B hb] with y hy
    exact hy _ (by positivity)
  filter_upwards [h] with y hy
  apply atomicSum_limit
  intro ε hε
  have hB : 0 < B+3 := by linarith [(norm_nonneg _).trans (hb y)]
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (div_pos hε hB)
  filter_upwards [hy j] with N hn
  exact hn.trans (mul_le_mul_of_nonneg_right (by linarith [(lt_div_iff₀ hB).mp hj])
    (by positivity))

omit [IsProbabilityMeasure μ] in
theorem atomic_truncations (g : Z → ℂ) (hg : Integrable g μ) :
    ∃ b : ℕ → Z → ℂ, (∀ k, Integrable (b k) μ) ∧ (∀ k y, ‖b k y‖ ≤ k) ∧
      ∀ δ : ℝ, 0 < δ → ∃ k, (∫ y, ‖g y - b k y‖ ∂μ) < δ := by
  let f := hg.aestronglyMeasurable.mk g
  have hf : Measurable f := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : g =ᵐ[μ] f := hg.aestronglyMeasurable.ae_eq_mk
  let b (k : ℕ) := {y | ‖f y‖ ≤ (k : ℝ)}.indicator f
  have hb (k : ℕ) : Integrable (b k) μ :=
    (hg.congr he).indicator (measurableSet_le hf.norm measurable_const)
  refine ⟨b, hb, ?_, ?_⟩
  · intro k y
    by_cases hy : ‖f y‖ ≤ (k : ℝ)
    · simp [b, hy]
    · simp [b, hy]
  have ht : Tendsto (fun k => ∫ y, ‖g y - b k y‖ ∂μ) atTop
      (𝓝 (∫ _y : Z, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖g y‖)
      (fun k => (hg.sub (hb k)).norm.aestronglyMeasurable) hg.norm
    · intro k
      filter_upwards [he] with y hy
      simp only [Pi.sub_apply, b, Set.indicator, Set.mem_ofPred_eq, hy]
      split <;> simp
    · filter_upwards [he] with y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop ‖f y‖)] with k hk
      simp [b, Set.indicator, hy, hk]
  rw [integral_zero] at ht
  intro δ hδ
  exact (ht.eventually (gt_mem_nhds hδ)).exists

theorem atomic_integrable (hm : AtomicMaximalPrinciple) (hv : AtomicMeanPrinciple)
    {a : Word} (hs : AtomicScales a) (hR : MeasurePreserving R μ μ)
    (g : Z → ℂ) (hg : Integrable g μ) :
    ∀ᵐ y ∂μ, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      atomicSum a (fun n => g (R^[n] y)) N) atTop (𝓝 0) := by
  obtain ⟨b, hb, hB, hd⟩ := atomic_truncations g hg
  have h : ∀ᵐ y ∂μ, ∀ k, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      atomicSum a (fun n => b k (R^[n] y)) N) atTop (𝓝 0) :=
    ae_all_iff.mpr (fun k => atomic_bounded hm hv hs hR (b k) (hb k) k (hB k))
  filter_upwards [h, hm hR (fun k y => g y - b k y) (fun k => hg.sub (hb k)) hd] with y hy hy'
  apply atomicSum_limit
  intro ε hε
  obtain ⟨k, hk⟩ := hy' (ε/2) (by positivity)
  filter_upwards [hk, atomicSum_small (hy k) (half_pos hε)] with N hn hn'
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add
    ((atomicSum_error a _ (fun n => b k (R^[n] y)) N).trans hn) hn').trans ?_)
  linarith

theorem atomic_cancel_of_scales (hm : AtomicMaximalPrinciple) (hv : AtomicMeanPrinciple)
    {a : Word} (hs : AtomicScales a) : CancelsL1 a := by
  intro Z _ μ _ R hR g hg
  filter_upwards [hR.quasiMeasurePreserving.ae (atomic_integrable hm hv hs hR g hg)] with y hy
  refine hy.congr' (Eventually.of_forall fun N => ?_)
  have h : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by ext n; simp
  dsimp only [atomicSum]
  rw [h, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [Nat.add_comm 1 n, Function.iterate_succ_apply]
  rfl

theorem AtomicScales.cancels {a : Word} (hs : AtomicScales a) : CancelsL1 a :=
  atomic_cancel_of_scales @atomic_maximal_small @atomic_mean_approx hs

end StationaryWords.Shift
