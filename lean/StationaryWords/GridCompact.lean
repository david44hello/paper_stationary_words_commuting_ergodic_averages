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

private instance compactSpace_disk : CompactSpace (Disk R) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)

private instance compactSpace_grid : CompactSpace (Grid k m R) :=
  inferInstance

private lemma translated_zero (N : ℕ) :
    translated (0 : Measure (Grid k m R)) N = 0 := by
  simp [translated]

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (Grid k m R)) (A : Set (Grid k m R)) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Measure.add_apply, ih]

private lemma translated_apply_univ {ν : Measure (Grid k m R)} {N : ℕ} (hN : 0 < N) :
    translated ν N univ = ν univ := by
  have hmeas : ∀ n : ℕ, Measurable (together (n : ℤ) : Grid k m R → Grid k m R) :=
    fun n => (continuous_together (n : ℤ)).measurable
  simp only [translated, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [finset_sum_measure_apply]
  have hmap : ∀ n ∈ Finset.Icc 1 N, (ν.map (together (n : ℤ))) univ = ν univ := by
    intro n _
    rw [Measure.map_apply (hmeas n) MeasurableSet.univ, preimage_univ]
  rw [Finset.sum_congr rfl hmap, Finset.sum_const, Nat.card_Icc]
  have hcard : N + 1 - 1 = N := Nat.add_sub_cancel N 1
  rw [hcard, nsmul_eq_mul, ← mul_assoc]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  rw [ENNReal.inv_mul_cancel hN0 hNtop, one_mul]

private lemma isProbabilityMeasure_norm_translated {ν : Measure (Grid k m R)}
    [IsFiniteMeasure ν] (hν : ν ≠ 0) {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure ((ν univ)⁻¹ • translated ν N) := by
  refine ⟨?_⟩
  simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, translated_apply_univ hN]
  have h0 : ν univ ≠ 0 := by
    intro h
    exact hν (Measure.measure_univ_eq_zero.mp h)
  have htop : ν univ ≠ ⊤ := measure_ne_top ν univ
  exact ENNReal.inv_mul_cancel h0 htop

private lemma smul_norm_translated {ν : Measure (Grid k m R)} [IsFiniteMeasure ν] (N : ℕ) :
    ν univ • ((ν univ)⁻¹ • translated ν N) = translated ν N := by
  by_cases h0 : ν = 0
  · subst h0
    simp [translated_zero]
  · rw [smul_smul]
    have h_univ_0 : ν univ ≠ 0 := fun h => h0 (Measure.measure_univ_eq_zero.mp h)
    have h_univ_top : ν univ ≠ ⊤ := measure_ne_top ν univ
    rw [ENNReal.mul_inv_cancel h_univ_0 h_univ_top, one_smul]

private lemma tendsto_prob_weak_of_compact
    (P : ℕ → ProbabilityMeasure (Grid k m R)) :
    ∃ (φ : ℕ → ℕ) (Q : ProbabilityMeasure (Grid k m R)),
      StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 Q) := by
  obtain ⟨Q, φ, hφ, hP⟩ := CompactSpace.tendsto_subseq P
  exact ⟨φ, Q, hφ, hP⟩

private lemma tendsto_integral_complex_of_tendsto_prob
    {P : ℕ → ProbabilityMeasure (Grid k m R)} {Q : ProbabilityMeasure (Grid k m R)}
    (hP : Tendsto P atTop (𝓝 Q)) (f : C(Grid k m R, ℂ)) :
    Tendsto (fun j => ∫ z, f z ∂(P j : Measure (Grid k m R))) atTop
      (𝓝 (∫ z, f z ∂(Q : Measure (Grid k m R)))) := by
  simpa using (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hP
    (BoundedContinuousFunction.mkOfCompact f)

private lemma weakLimit_of_tendsto_prob
    {P : ℕ → ProbabilityMeasure (Grid k m R)} {Q : ProbabilityMeasure (Grid k m R)}
    (hP : Tendsto P atTop (𝓝 Q)) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    WeakLimit (fun j => c • (P j : Measure (Grid k m R))) (c • (Q : Measure (Grid k m R))) := by
  haveI : IsFiniteMeasure (c • (Q : Measure (Grid k m R))) := by
    refine ⟨?_⟩
    simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hc.lt_top
  refine ⟨inferInstance, fun f => ?_⟩
  simp only [integral_smul_measure]
  exact (tendsto_integral_complex_of_tendsto_prob hP f).const_smul (c.toReal)

theorem grid_compact {ν : Measure (Grid k m R)} [IsFiniteMeasure ν]
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    ∃ (φ : ℕ → ℕ) (σ : Measure (Grid k m R)), StrictMono φ ∧
      WeakLimit (fun j => translated ν (N (φ j))) σ := by
  by_cases hν : ν = 0
  · refine ⟨id, 0, strictMono_id, ?_⟩
    refine ⟨by infer_instance, fun f => ?_⟩
    subst hν
    simp [translated_zero]
  · have h_ev : ∀ᶠ j in atTop, 1 ≤ N j := hn.eventually_ge_atTop 1
    obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp h_ev
    let P : ℕ → ProbabilityMeasure (Grid k m R) := fun j =>
      ⟨(ν univ)⁻¹ • translated ν (N (j + j₀)),
        isProbabilityMeasure_norm_translated hν (Nat.lt_of_lt_of_le Nat.zero_lt_one (hj₀ (j + j₀) (Nat.le_add_left j₀ j)))⟩
    obtain ⟨ψ, Q, hψ, hPQ⟩ := tendsto_prob_weak_of_compact P
    let φ : ℕ → ℕ := fun j => ψ j + j₀
    have hφ : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hψ hab) j₀
    refine ⟨φ, ν univ • (Q : Measure (Grid k m R)), hφ, ?_⟩
    have hwl := weakLimit_of_tendsto_prob hPQ (ν univ) (measure_ne_top ν univ)
    refine ⟨hwl.1, fun f => ?_⟩
    have heq : (fun j => ∫ z, f z ∂translated ν (N (φ j))) =
        (fun j => ∫ z, f z ∂(ν univ • ((P ∘ ψ) j : Measure (Grid k m R)))) := by
      ext j
      change ∫ z, f z ∂translated ν (N (ψ j + j₀)) =
        ∫ z, f z ∂(ν univ • ((ν univ)⁻¹ • translated ν (N (ψ j + j₀))))
      rw [smul_norm_translated]
    rw [heq]
    exact hwl.2 f

end StationaryWords.Words.Grids
