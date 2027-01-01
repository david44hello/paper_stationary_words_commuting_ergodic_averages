-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.OddWalsh
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma abs_sign_eq_one (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

private lemma measurable_sign : Measurable sign := by
  exact measurable_of_countable sign

private lemma abs_walsh_eq_one (E : Finset ℤ) (D : Word) : |walsh E D| = 1 := by
  unfold walsh
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun j _ => abs_sign_eq_one (D j))

private lemma measurable_walsh (E : Finset ℤ) : Measurable (walsh E) := by
  unfold walsh
  exact Finset.measurable_prod E (fun j _ => measurable_sign.comp (measurable_pi_apply j))

private lemma integrable_walsh_error {μ : Measure State} [IsProbabilityMeasure μ]
    {F : State → Bool} (hm : Measurable F) {d : ℕ} (E : Fin d → Finset ℤ)
    {a : Fin d → Base → ℝ} (ha : ∀ i, Measurable (a i) ∧ ∃ C : ℝ, ∀ x, |a i x| ≤ C) :
    Integrable (fun p : State => |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2|) μ := by
  choose C hC using fun i => (ha i).2
  have hmeas_sum : Measurable (fun p : State => ∑ i, a i p.1 * walsh (E i) p.2) := by
    apply Finset.measurable_sum
    intro i _
    exact ((ha i).1.comp measurable_fst).mul ((measurable_walsh (E i)).comp measurable_snd)
  have hmeas : Measurable (fun p : State => |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2|) :=
    ((measurable_sign.comp hm).sub hmeas_sum).abs
  refine Integrable.of_bound hmeas.aestronglyMeasurable (1 + ∑ i : Fin d, |C i|) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_abs]
  calc
    |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2|
      ≤ |sign (F p)| + |∑ i, a i p.1 * walsh (E i) p.2| := abs_sub _ _
    _ ≤ 1 + ∑ i, |a i p.1 * walsh (E i) p.2| := by
      rw [abs_sign_eq_one]
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ = 1 + ∑ i, |a i p.1| := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_walsh_eq_one, mul_one]
    _ ≤ 1 + ∑ i, |C i| := by
      refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) 1
      exact (hC i p.1).trans (le_abs_self _)

private lemma norm_complexMean_le_mean_norm (v : ℕ → ℂ) (N : ℕ) :
    ‖Walks.complexMean v N‖ ≤ Walks.mean (fun n => ‖v n‖) N := by
  unfold Walks.complexMean Walks.mean
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg N)

private lemma complexMean_sub (u w : ℕ → ℂ) (N : ℕ) :
    Walks.complexMean (fun n => u n - w n) N = Walks.complexMean u N - Walks.complexMean w N := by
  unfold Walks.complexMean
  rw [Finset.sum_sub_distrib, sub_div]

private lemma complexMean_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℂ) (N : ℕ) :
    Walks.complexMean (fun n => ∑ i ∈ s, u i n) N = ∑ i ∈ s, Walks.complexMean (u i) N := by
  unfold Walks.complexMean
  rw [Finset.sum_comm, Finset.sum_div]

private lemma mean_mono_nonneg {u w : ℕ → ℝ} (h : ∀ n, u n ≤ w n) (N : ℕ) :
    Walks.mean u N ≤ Walks.mean w N := by
  unfold Walks.mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => h n) (Nat.cast_nonneg N)

private lemma mean_const_mul (c : ℝ) (u : ℕ → ℝ) (N : ℕ) :
    Walks.mean (fun n => c * u n) N = c * Walks.mean u N := by
  unfold Walks.mean
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [← add_zero (0 : ℂ)]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.prod_cons]
    have ha_nonneg : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hga_nonneg : 0 ≤ g a := ha_nonneg.trans (hfg a (Finset.mem_cons_self a s))
    have hs_nonneg : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
        (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      hs_nonneg hga_nonneg

theorem walsh_stationary {b : Schedule} {g : Waves} {σ : Measure Residues}
    [IsProbabilityMeasure (law b σ)] (hp : MeasurePreserving (T b g) (law b σ) (law b σ))
    (he : Ergodic (T b g) (law b σ)) {F : State → Bool} (hm : Measurable F)
    (h : Expanded b σ F)
    (ht : ∀ (a : Base → ℝ), Measurable a → (∃ C : ℝ, ∀ x, |a x| ≤ C) →
      ∀ E : Finset ℤ, E.Nonempty →
      ∀ (Y : Type) [MeasurableSpace Y] (η : Measure Y) [IsProbabilityMeasure η]
        (k : ℕ) (R : Fin k → Y ≃ᵐ Y) (f : Fin k → Y → ℂ),
      (∀ i, MeasurePreserving (R i) η η) →
      (∀ i j, Function.Commute (R i) (R j)) →
      (∀ i, Measurable (f i) ∧ ∃ C, ∀ y, ‖f i y‖ ≤ C) →
      ∀ᵐ p ∂(law b σ).prod η, Tendsto (Walks.complexMean fun n =>
        ((a (((T b g)^[n] p.1).1) * walsh E (((T b g)^[n] p.1).2)) : ℂ) *
        ∏ i, f i ((R i)^[n] p.2)) atTop (𝓝 0))
    (hb : ∀ v : State → ℝ, Integrable v (law b σ) → ∀ᵐ x ∂law b σ,
      Tendsto (Walks.mean fun n => v ((T b g)^[n] x)) atTop (𝓝 (∫ x, v x ∂law b σ))) :
    TypicalProducts (law b σ) (T b g) F := by
  intro Y _ η _ k R f hR_mp hR_comm hf
  choose Cf hCf using fun i => (hf i).2
  let M : ℝ := ∏ i : Fin k, max 1 (Cf i)
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => lt_max_of_lt_left zero_lt_one
  have hprod_bound : ∀ (y : Y) (n : ℕ), ‖∏ i, f i ((R i)^[n] y)‖ ≤ M := by
    intro y n
    rw [norm_prod]
    exact finset_prod_le_prod_real Finset.univ
      (fun i _ => norm_nonneg _)
      (fun i _ => (hCf i _).trans (le_max_right 1 (Cf i)))
  have hexp : ∀ j : ℕ, ∃ (d : ℕ) (E : Fin d → Finset ℤ) (a : Fin d → Base → ℝ),
      (∀ i, (E i).Nonempty) ∧ (∀ i, Measurable (a i) ∧ ∃ C : ℝ, ∀ x, |a i x| ≤ C) ∧
      (∫ p, |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2| ∂law b σ) < (1 : ℝ) / (j + 1) := by
    intro j
    exact h ((1 : ℝ) / (j + 1)) (by positivity)
  choose d E a hE_ne ha hint using hexp
  let err (j : ℕ) (q : State) : ℝ := |sign (F q) - ∑ i, a j i q.1 * walsh (E j i) q.2|
  have herr_ae : ∀ j : ℕ, ∀ᵐ p ∂(law b σ).prod η,
      Tendsto (Walks.mean fun n => err j ((T b g)^[n] p.1)) atTop (𝓝 (∫ q, err j q ∂law b σ)) := by
    intro j
    have hint_j : Integrable (err j) (law b σ) := integrable_walsh_error hm (E j) (ha j)
    exact Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst) (hb (err j) hint_j)
  have hsum_ae : ∀ j : ℕ, ∀ᵐ p ∂(law b σ).prod η,
      Tendsto (Walks.complexMean fun n =>
        ((∑ i : Fin (d j), a j i (((T b g)^[n] p.1).1) * walsh (E j i) (((T b g)^[n] p.1).2) : ℝ) : ℂ) *
        ∏ l, f l ((R l)^[n] p.2)) atTop (𝓝 0) := by
    intro j
    have h_each : ∀ i : Fin (d j), ∀ᵐ p ∂(law b σ).prod η,
        Tendsto (Walks.complexMean fun n =>
          ((a j i (((T b g)^[n] p.1).1) * walsh (E j i) (((T b g)^[n] p.1).2)) : ℂ) *
          ∏ l, f l ((R l)^[n] p.2)) atTop (𝓝 0) := by
      intro i
      exact ht (a j i) (ha j i).1 (ha j i).2 (E j i) (hE_ne j i) Y η k R f hR_mp hR_comm hf
    rw [← eventually_all] at h_each
    filter_upwards [h_each] with p hp_i
    have hrew : (Walks.complexMean fun n =>
        ((∑ i : Fin (d j), a j i (((T b g)^[n] p.1).1) * walsh (E j i) (((T b g)^[n] p.1).2) : ℝ) : ℂ) *
        ∏ l, f l ((R l)^[n] p.2)) =
        fun N => ∑ i : Fin (d j), Walks.complexMean (fun n =>
          ((a j i (((T b g)^[n] p.1).1) * walsh (E j i) (((T b g)^[n] p.1).2)) : ℂ) *
          ∏ l, f l ((R l)^[n] p.2)) N := by
      ext N
      rw [← complexMean_sum]
      congr with n
      push_cast
      rw [Finset.sum_mul]
    rw [hrew]
    exact tendsto_sum_zero Finset.univ (fun i _ => hp_i i)
  have hall : ∀ᵐ p ∂(law b σ).prod η, ∀ j : ℕ,
      Tendsto (Walks.mean fun n => err j ((T b g)^[n] p.1)) atTop (𝓝 (∫ q, err j q ∂law b σ)) ∧
      Tendsto (Walks.complexMean fun n =>
        ((∑ i : Fin (d j), a j i (((T b g)^[n] p.1).1) * walsh (E j i) (((T b g)^[n] p.1).2) : ℝ) : ℂ) *
        ∏ l, f l ((R l)^[n] p.2)) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro j
    exact (herr_ae j).and (hsum_ae j)
  filter_upwards [hall] with p hp_all
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * M / ε)
  have hMj : M / (j + 1 : ℝ) < ε / 2 := by
    have h1 : 2 * M / ε < (j + 1 : ℝ) := lt_trans hj (by linarith)
    have h2 : 2 * M < (j + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨herr_p, hsum_p⟩ := hp_all j
  have herr_lim_lt : (∫ q, err j q ∂law b σ) < (1 : ℝ) / (j + 1) := hint j
  have herr_ev : ∀ᶠ N in atTop, Walks.mean (fun n => err j ((T b g)^[n] p.1)) N < (1 : ℝ) / (j + 1) :=
    herr_p.eventually (gt_mem_nhds herr_lim_lt)
  have hsum_ev : ∀ᶠ N in atTop, ‖Walks.complexMean (fun n =>
      ((∑ i : Fin (d j), a j i (((T b g)^[n] p.1).1) * walsh (E j i) (((T b g)^[n] p.1).2) : ℝ) : ℂ) *
      ∏ l, f l ((R l)^[n] p.2)) N‖ < ε / 2 := by
    have := Metric.tendsto_nhds.mp hsum_p (ε / 2) (half_pos hε)
    simpa [dist_zero_right] using this
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (herr_ev.and hsum_ev)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  rw [dist_zero_right]
  let U : ℕ → ℂ := fun n => (sign (F ((T b g)^[n] p.1)) : ℂ) * ∏ l, f l ((R l)^[n] p.2)
  let W : ℕ → ℂ := fun n =>
    ((∑ i : Fin (d j), a j i (((T b g)^[n] p.1).1) * walsh (E j i) (((T b g)^[n] p.1).2) : ℝ) : ℂ) *
    ∏ l, f l ((R l)^[n] p.2)
  have hsplit : Walks.complexMean U N = Walks.complexMean (fun n => U n - W n) N + Walks.complexMean W N := by
    rw [complexMean_sub, sub_add_cancel]
  change ‖Walks.complexMean U N‖ < ε
  rw [hsplit]
  calc
    ‖Walks.complexMean (fun n => U n - W n) N + Walks.complexMean W N‖
      ≤ ‖Walks.complexMean (fun n => U n - W n) N‖ + ‖Walks.complexMean W N‖ := norm_add_le _ _
    _ ≤ Walks.mean (fun n => ‖U n - W n‖) N + ‖Walks.complexMean W N‖ := by
      gcongr
      exact norm_complexMean_le_mean_norm _ _
    _ ≤ M * Walks.mean (fun n => err j ((T b g)^[n] p.1)) N + ‖Walks.complexMean W N‖ := by
      gcongr
      rw [← mean_const_mul]
      apply mean_mono_nonneg
      intro n
      dsimp [U, W, err]
      rw [← sub_mul, norm_mul]
      have hreal : ‖(sign (F ((T b g)^[n] p.1)) : ℂ) -
          ((∑ i : Fin (d j), a j i (((T b g)^[n] p.1).1) * walsh (E j i) (((T b g)^[n] p.1).2) : ℝ) : ℂ)‖ =
          |sign (F ((T b g)^[n] p.1)) -
            ∑ i : Fin (d j), a j i (((T b g)^[n] p.1).1) * walsh (E j i) (((T b g)^[n] p.1).2)| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hreal, mul_comm]
      exact mul_le_mul_of_nonneg_right (hprod_bound p.2 n) (abs_nonneg _)
    _ < M * ((1 : ℝ) / (j + 1)) + ε / 2 := by
      gcongr
    _ < ε / 2 + ε / 2 := by
      rw [mul_one_div]
      linarith
    _ = ε := add_halves ε

end StationaryWords.Shift
