-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridData
public import StationaryWords.Aligned
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
variable {k m : ℕ} {R : ℝ}

private theorem exists_bounded_nonneg_zero_set {Z : Type*} [TopologicalSpace Z]
    [PerfectlyNormalSpace Z] {K : Set Z} (hK : IsClosed K) :
    ∃ f : Z →ᵇ ℝ, (∀ z, 0 ≤ f z) ∧ ∀ z, f z = 0 ↔ z ∈ K := by
  obtain ⟨g, hgK, hgb⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance K hK
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g g.continuous 1 (fun z => ?_),
    fun z => (hgb z).1, fun z => ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hgb z).1]
    exact (hgb z).2
  · change g z = 0 ↔ z ∈ K
    rw [hgK]
    rfl

private theorem integrable_of_bounded {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] (f : Z →ᵇ ℝ) :
    Integrable f μ :=
  BoundedContinuousFunction.integrable μ f

private theorem integral_map_together (ν : Measure (Grid k m R)) [IsFiniteMeasure ν]
    (f : Grid k m R →ᵇ ℝ) (h0 : ∀ z, 0 ≤ f z)
    (hc : ∀ᵐ z ∂ν, Compatible z)
    (hf0 : ∀ z, f z = 0 ↔ Compatible z) (n : ℕ) :
    ∫ z, f z ∂(ν.map (together (n : ℤ))) = 0 := by
  have hm : AEMeasurable (together (n : ℤ) : Grid k m R → Grid k m R) ν :=
    (continuous_together (n : ℤ)).measurable.aemeasurable
  have hfm : AEStronglyMeasurable f (ν.map (together (n : ℤ))) :=
    f.continuous.aestronglyMeasurable
  rw [integral_map hm hfm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hc] with z hz
  exact (hf0 _).mpr (compatible_shift (n : ℤ) z hz)

private theorem integral_finset_sum_zero {Z : Type*} [MeasurableSpace Z]
    (s : Finset ℕ) (μ : ℕ → Measure Z) (f : Z → ℝ)
    (hint : ∀ n ∈ s, Integrable f (μ n))
    (hzero : ∀ n ∈ s, ∫ z, f z ∂(μ n) = 0) :
    ∫ z, f z ∂(∑ n ∈ s, μ n) = 0 := by
  rw [integral_finsetSum_measure hint]
  exact Finset.sum_eq_zero hzero

private theorem integral_translated_zero (ν : Measure (Grid k m R)) [IsFiniteMeasure ν]
    (f : Grid k m R →ᵇ ℝ) (h0 : ∀ z, 0 ≤ f z)
    (hc : ∀ᵐ z ∂ν, Compatible z)
    (hf0 : ∀ z, f z = 0 ↔ Compatible z) (N : ℕ) :
    ∫ z, f z ∂(translated ν N) = 0 := by
  unfold translated
  rw [integral_smul_measure]
  have hsum : ∫ z, f z ∂(∑ n ∈ Finset.Icc 1 N, ν.map (together (n : ℤ))) = 0 := by
    refine integral_finset_sum_zero (Finset.Icc 1 N) (fun n => ν.map (together (n : ℤ))) f ?_ ?_
    · intro n _
      haveI : IsFiniteMeasure (ν.map (together (n : ℤ))) :=
        Measure.isFiniteMeasure_map ν (together (n : ℤ))
      exact integrable_of_bounded _ f
    · intro n _
      exact integral_map_together ν f h0 hc hf0 n
  rw [hsum, smul_zero]

theorem grid_compatible {ν σ : Measure (Grid k m R)} [IsFiniteMeasure ν]
    (hc : ∀ᵐ z ∂ν, Compatible z)
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (h : WeakLimit (fun j => translated ν (N j)) σ) :
    ∀ᵐ z ∂σ, Compatible z := by
  rcases h with ⟨hσ_fin, hweak⟩
  obtain ⟨f, h0, hf0⟩ := exists_bounded_nonneg_zero_set (isClosed_compatible (k := k) (m := m) (R := R))
  let fc : C(Grid k m R, ℂ) := ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hlim := hweak fc
  have hzero_j : ∀ j, ∫ z, fc z ∂(translated ν (N j)) = 0 := by
    intro j
    have : ∫ z, fc z ∂(translated ν (N j)) = ((∫ z, f z ∂(translated ν (N j)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [this, integral_translated_zero ν f h0 hc hf0 (N j), Complex.ofReal_zero]
  simp only [hzero_j] at hlim
  have hσ_c : ∫ z, fc z ∂σ = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hσ_r : ∫ z, f z ∂σ = 0 := by
    have : ∫ z, fc z ∂σ = ((∫ z, f z ∂σ : ℝ) : ℂ) := integral_ofReal
    rw [this] at hσ_c
    exact Complex.ofReal_eq_zero.mp hσ_c
  have hae : f =ᵐ[σ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => h0 z) (integrable_of_bounded σ f)).mp hσ_r
  filter_upwards [hae] with z hz
  exact (hf0 z).mp hz

end StationaryWords.Words.Grids
