-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridSupport
public import StationaryWords.Aligned
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
variable {k m : ℕ} {R : ℝ}

private lemma together_add {A I : Type*} (s t : ℤ) (z : I → ℤ → A) :
    together s (together t z) = together (s + t) z := by
  ext i n
  simp only [together, shift]
  congr 1
  omega

private lemma integral_translated {ν : Measure (Grid k m R)} [IsFiniteMeasure ν]
    (g : Grid k m R →ᵇ ℝ) (M : ℕ) :
    ∫ z, g z ∂translated ν M =
      (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, ∫ z, g (together (n : ℤ) z) ∂ν := by
  rw [translated, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  have hint : ∀ n ∈ Finset.Icc 1 M, Integrable g (ν.map (together (n : ℤ))) := by
    intro n _
    have hmeas : Measurable (together (n : ℤ) : Grid k m R → Grid k m R) :=
      (continuous_together (n : ℤ)).measurable
    haveI : IsFiniteMeasure (ν.map (together (n : ℤ))) := by
      refine ⟨?_⟩
      rw [Measure.map_apply hmeas MeasurableSet.univ]
      exact measure_lt_top ν _
    exact g.integrable (μ := ν.map (together (n : ℤ)))
  rw [integral_finsetSum_measure (fun n hn => hint n hn)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hmeas : Measurable (together (n : ℤ) : Grid k m R → Grid k m R) :=
    (continuous_together (n : ℤ)).measurable
  exact integral_map hmeas.aemeasurable g.continuous.aestronglyMeasurable

private lemma sum_Icc_sub {α : Type*} [AddCommGroup α] (u : ℕ → α) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (u (n + 1) - u n)) = u (M + 1) - u 1 := by
  have hinj : Function.Injective (fun i : ℕ => i + 1) := fun a b h => Nat.add_right_cancel h
  have h1 : Finset.Icc 1 M = (Finset.range M).map ⟨fun i => i + 1, hinj⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [h1, Finset.sum_map]
  simpa [Function.Embedding.coeFn_mk] using Finset.sum_range_sub (fun i => u (i + 1)) M

private lemma integral_translated_diff {ν : Measure (Grid k m R)} [IsFiniteMeasure ν]
    (f : Grid k m R →ᵇ ℝ) (M : ℕ) (hM : 1 ≤ M) :
    |(∫ z, f (together 1 z) ∂translated ν M) - (∫ z, f z ∂translated ν M)| ≤
      2 * ‖f‖ * ν.real univ / M := by
  let f1 : Grid k m R →ᵇ ℝ := f.compContinuous ⟨together 1, continuous_together 1⟩
  change |(∫ z, f1 z ∂translated ν M) - (∫ z, f z ∂translated ν M)| ≤
    2 * ‖f‖ * ν.real univ / M
  rw [integral_translated f1 M, integral_translated f M, ← mul_sub, ← Finset.sum_sub_distrib]
  let u : ℕ → ℝ := fun n => ∫ z, f (together (n : ℤ) z) ∂ν
  have hterm : ∀ n : ℕ, (∫ z, f1 (together (n : ℤ) z) ∂ν) - (∫ z, f (together (n : ℤ) z) ∂ν) =
      u (n + 1) - u n := by
    intro n
    dsimp [u, f1]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change f (together 1 (together (n : ℤ) z)) = f (together ((n + 1 : ℕ) : ℤ) z)
    rw [together_add]
    push_cast
    rw [add_comm]
  simp_rw [hterm]
  rw [sum_Icc_sub u M]
  have hub : ∀ n : ℕ, |u n| ≤ ‖f‖ * ν.real univ := by
    intro n
    dsimp [u]
    calc
      |∫ z, f (together (n : ℤ) z) ∂ν|
          = ‖∫ z, f (together (n : ℤ) z) ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ν.real univ := by
          refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => ?_)
          exact f.norm_coe_le_norm (together (n : ℤ) z)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rw [abs_mul, abs_inv, abs_of_pos hMpos, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hMpos.le
  calc
    |u (M + 1) - u 1| ≤ |u (M + 1)| + |u 1| := abs_sub _ _
    _ ≤ ‖f‖ * ν.real univ + ‖f‖ * ν.real univ := add_le_add (hub (M + 1)) (hub 1)
    _ = 2 * ‖f‖ * ν.real univ := by ring

theorem grid_stationary {ν σ : Measure (Grid k m R)} [IsFiniteMeasure ν]
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (h : WeakLimit (fun j => translated ν (N j)) σ) :
    MeasurePreserving (together 1) σ σ := by
  have hmeas : Measurable (together 1 : Grid k m R → Grid k m R) :=
    (continuous_together 1).measurable
  refine ⟨hmeas, ?_⟩
  haveI : IsFiniteMeasure σ := h.1
  haveI : IsFiniteMeasure (σ.map (together 1)) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hmeas MeasurableSet.univ]
    exact measure_lt_top σ _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let fc : C(Grid k m R, ℝ) := ⟨f, f.continuous⟩
  let fc1 : C(Grid k m R, ℝ) := fc.comp ⟨together 1, continuous_together 1⟩
  have ht1 : Tendsto (fun j => ∫ z, f z ∂translated ν (N j)) atTop (𝓝 (∫ z, f z ∂σ)) :=
    real_test h fc
  have ht2 : Tendsto (fun j => ∫ z, f (together 1 z) ∂translated ν (N j)) atTop
      (𝓝 (∫ z, f (together 1 z) ∂σ)) :=
    real_test h fc1
  have hdiff : Tendsto (fun j => (∫ z, f (together 1 z) ∂translated ν (N j)) -
      (∫ z, f z ∂translated ν (N j))) atTop (𝓝 0) := by
    have hbound : Tendsto (fun j => 2 * ‖f‖ * ν.real univ / (N j : ℝ)) atTop (𝓝 0) := by
      have hN_real : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hn
      simpa using tendsto_const_nhds.div_atTop hN_real
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    rw [Real.norm_eq_abs]
    exact integral_translated_diff f (N j) hj
  have heq : ∫ z, f (together 1 z) ∂σ = ∫ z, f z ∂σ := by
    have hsub := ht2.sub ht1
    have hzero := tendsto_nhds_unique hsub hdiff
    linarith
  rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable]
  exact heq

end StationaryWords.Words.Grids
