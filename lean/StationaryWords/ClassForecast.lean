-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Returns
public import StationaryWords.ClassData
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma integrable_ind_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) :
    Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).indicator hA

private lemma integral_ind_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫ b, A.indicator (fun _ => (1 : ℝ)) b ∂μ = μ.real A := by
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

private lemma tendsto_measure_real_iInter (B : Base) (D : Set B.Ω) (E : ℕ → Set B.Ω)
    (hE : ∀ m, MeasurableSet (E m)) (hm : Antitone E) (hd : D = ⋂ m, E m) :
    Tendsto (fun m => B.μ.real (E m)) atTop (𝓝 (B.μ.real D)) := by
  subst hd
  have h1 : Tendsto (fun m => B.μ (E m)) atTop (𝓝 (B.μ (⋂ m, E m))) :=
    tendsto_measure_iInter_atTop (fun m => (hE m).nullMeasurableSet) hm
      ⟨0, measure_ne_top B.μ (E 0)⟩
  have h2 : ContinuousAt ENNReal.toReal (B.μ (⋂ m, E m)) :=
    ENNReal.continuousAt_toReal (measure_ne_top B.μ _)
  exact h2.tendsto.comp h1

private lemma approx_fixed_eps (B : Base) (D : Set B.Ω) (E : ℕ → Set B.Ω)
    (hE : ∀ m, MeasurableSet (E m)) (hm : Antitone E) (hd : D = ⋂ m, E m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ b ∂B.μ, ∃ m : ℕ,
      condExp (MeasurableSpace.invariants B.S) B.μ ((E m).indicator (fun _ => (1 : ℝ))) b <
      condExp (MeasurableSpace.invariants B.S) B.μ (D.indicator (fun _ => (1 : ℝ))) b + ε := by
  have hm₀ : MeasurableSpace.invariants B.S ≤ B.meas := MeasurableSpace.invariants_le B.S
  have hD : MeasurableSet D := hd ▸ MeasurableSet.iInter hE
  let f : ℕ → B.Ω → ℝ := fun m =>
    condExp (MeasurableSpace.invariants B.S) B.μ ((E m).indicator (fun _ => (1 : ℝ)))
  let g : B.Ω → ℝ :=
    condExp (MeasurableSpace.invariants B.S) B.μ (D.indicator (fun _ => (1 : ℝ)))
  have hf_int : ∀ m, Integrable (f m) B.μ := fun _ => integrable_condExp
  have hg_int : Integrable g B.μ := integrable_condExp
  have h_le : ∀ m, g ≤ᵐ[B.μ] f m := by
    intro m
    refine condExp_mono (integrable_ind_const B.μ hD) (integrable_ind_const B.μ (hE m)) ?_
    filter_upwards with b
    apply Set.indicator_le_indicator_of_subset
    · rw [hd]; exact Set.iInter_subset E m
    · intro _; exact zero_le_one
  have h_all_le : ∀ᵐ b ∂B.μ, ∀ m, g b ≤ f m b := ae_all_iff.mpr h_le
  let A : Set B.Ω := {b | ∀ m, g b + ε ≤ f m b}
  have hA_null : B.μ A = 0 := by
    have h_tendsto : Tendsto (fun m => B.μ.real (E m) - B.μ.real D) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_measure_real_iInter B D E hE hm hd).sub_const (B.μ.real D)
    have h_real_le : ∀ δ > 0, B.μ.real A * ε ≤ δ := by
      intro δ hδ
      rcases (Metric.tendsto_atTop.mp h_tendsto δ hδ) with ⟨M, hM⟩
      specialize hM M (le_refl M)
      rw [Real.dist_eq, sub_zero] at hM
      have h_sub_nonneg : 0 ≤ B.μ.real (E M) - B.μ.real D := by
        rw [sub_nonneg]
        refine measureReal_mono ?_ (measure_ne_top B.μ (E M))
        rw [hd]
        exact Set.iInter_subset E M
      rw [abs_of_nonneg h_sub_nonneg] at hM
      have h_int_diff : ∫ b, (f M b - g b) ∂B.μ = B.μ.real (E M) - B.μ.real D := by
        rw [integral_sub (hf_int M) hg_int, integral_condExp hm₀, integral_condExp hm₀,
            integral_ind_const B.μ (hE M), integral_ind_const B.μ hD]
      have h_ind_le : A.indicator (fun _ => ε) ≤ᵐ[B.μ] fun b => f M b - g b := by
        filter_upwards [h_all_le] with b hb
        by_cases hbA : b ∈ A
        · simp only [hbA, indicator_of_mem]
          linarith [hbA M]
        · simp only [hbA, not_false_eq_true, indicator_of_notMem]
          linarith [hb M]
      have hA_meas : NullMeasurableSet A B.μ := by
        have : A = ⋂ m, {b | g b + ε ≤ f m b} := by
          ext b; simp [A]
        rw [this]
        refine NullMeasurableSet.iInter fun m => ?_
        exact nullMeasurableSet_le (hg_int.aemeasurable.add_const ε) (hf_int m).aemeasurable
      have h_int_A : ∫ b, A.indicator (fun _ => ε) b ∂B.μ = B.μ.real A * ε := by
        rw [integral_indicator₀ hA_meas, setIntegral_const, smul_eq_mul]
      have h_le_int : ∫ b, A.indicator (fun _ => ε) b ∂B.μ ≤ ∫ b, (f M b - g b) ∂B.μ :=
        integral_mono_ae ((integrable_const ε).indicator₀ hA_meas) ((hf_int M).sub hg_int) h_ind_le
      linarith
    have h_mul_le : B.μ.real A * ε ≤ 0 := le_of_forall_pos_le_add fun δ hδ => by
      simpa using h_real_le δ hδ
    have h_real_zero : B.μ.real A = 0 := by
      nlinarith [measureReal_nonneg (μ := B.μ) (s := A)]
    exact (measureReal_eq_zero_iff (measure_ne_top B.μ A)).mp h_real_zero
  have hAc : ∀ᵐ b ∂B.μ, b ∉ A := by
    rw [ae_iff]
    simpa [A] using hA_null
  filter_upwards [hAc] with b hb
  simp only [A, mem_setOf_eq, not_forall, not_le] at hb
  exact hb

theorem approximate_forecast (B : Base) (D : Set B.Ω) (E : ℕ → Set B.Ω)
    (hE : ∀ m, MeasurableSet (E m)) (hm : Antitone E) (hd : D = ⋂ m, E m) :
    ∀ᵐ b ∂B.μ, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
      condExp (MeasurableSpace.invariants B.S) B.μ ((E m).indicator (fun _ => (1 : ℝ))) b <
      condExp (MeasurableSpace.invariants B.S) B.μ (D.indicator (fun _ => (1 : ℝ))) b + ε := by
  have h_seq : ∀ᵐ b ∂B.μ, ∀ n : ℕ, ∃ m : ℕ,
      condExp (MeasurableSpace.invariants B.S) B.μ ((E m).indicator (fun _ => (1 : ℝ))) b <
      condExp (MeasurableSpace.invariants B.S) B.μ (D.indicator (fun _ => (1 : ℝ))) b +
        1 / ((n : ℝ) + 1) := by
    rw [ae_all_iff]
    intro n
    exact approx_fixed_eps B D E hE hm hd (by positivity)
  filter_upwards [h_seq] with b hb ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm'⟩ := hb n
  exact ⟨m, lt_trans hm' (add_lt_add_right hn _)⟩

end StationaryWords.Returns.Classes
