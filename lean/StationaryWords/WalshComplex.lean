-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightDistance

noncomputable section
namespace StationaryWords.Shift

open MeasureTheory Filter Topology

/-- Appending three trivial factors works also for the empty product. -/
private theorem pad_real {Y : Type} [MeasurableSpace Y] {η : Measure Y} {k : ℕ}
    {R : Fin k → Y ≃ᵐ Y} {g : Fin k → Y → ℝ}
    (hc : Walks.Commuting η R) (hg : Walks.UnitInputs η g) :
    ∃ (T : Fin (k+3) → Y ≃ᵐ Y) (h : Fin (k+3) → Y → ℝ),
      Walks.Commuting η T ∧ Walks.UnitInputs η h ∧
      ∀ (n : ℕ) (y : Y), (∏ i, h i ((T i)^[n] y)) = ∏ i, g i ((R i)^[n] y) := by
  refine ⟨Fin.append R (fun _ => MeasurableEquiv.refl Y), Fin.append g (fun _ _ => 1),
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using hc.1 j
    · intro j
      simp only [Fin.append_right]
      exact MeasurePreserving.id η
  · intro i j
    refine Fin.addCases ?_ ?_ i
    · intro a
      refine Fin.addCases ?_ ?_ j
      · intro b
        simpa using hc.2 a b
      · intro b y
        simp
    · intro a y
      simp
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using hg j
    · intro j
      simp [measurable_const]
  · intro n y
    simp [Fin.prod_univ_add]

/-- Pass a finite complex linear combination through the averages and the limit. -/
private theorem complex_mean_sum_zero {I : Type} [Fintype I] (c : I → ℂ)
    (v : I → ℕ → ℝ) (w : ℕ → ℂ) (hw : ∀ n, w n = ∑ i, c i * (v i n : ℂ))
    (hv : ∀ i, Tendsto (Walks.mean (v i)) atTop (𝓝 0)) :
    Tendsto (Walks.complexMean w) atTop (𝓝 0) := by
  have h (i : I) : Tendsto (fun N => (Walks.mean (v i) N : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (hv i)
  have ht := tendsto_finsetSum (s := Finset.univ) fun i _ => (h i).const_mul (c i)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  apply ht.congr
  intro N
  simp only [Walks.mean, Walks.complexMean, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, hw]
  rw [Finset.sum_comm (s := Finset.univ)]

/-- Extend real unit-ball tests of arity at least three to arbitrary finite
products of bounded complex inputs, keeping the same real multiplier. -/
public theorem complex_extension {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {η : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (u : X → ℕ → ℝ)
    (ht : ∀ (k : ℕ), 3 ≤ k → ∀ (R : Fin k → Y ≃ᵐ Y) (f : Fin k → Y → ℝ),
      Walks.Commuting η R → Walks.UnitInputs η f → ∀ᵐ p ∂μ.prod η,
        Tendsto (Walks.mean fun n => u p.1 n * ∏ i, f i ((R i)^[n] p.2)) atTop (𝓝 0))
    (k : ℕ) (R : Fin k → Y ≃ᵐ Y) (f : Fin k → Y → ℂ) (hc : Walks.Commuting η R)
    (hf : ∀ i, Measurable (f i) ∧ ∃ C, ∀ y, ‖f i y‖ ≤ C) :
    ∀ᵐ p ∂μ.prod η, Tendsto (Walks.complexMean fun n =>
      (u p.1 n : ℂ) * ∏ i, f i ((R i)^[n] p.2)) atTop (𝓝 0) := by
  have hb : Walks.BoundedInputs η f := by
    intro i
    obtain ⟨hi, C, hC⟩ := hf i
    exact ⟨hi, C, ae_of_all _ hC⟩
  choose c g hg he using fun i => Walks.DistanceProof.split_coordinate (hb i).1 (hb i).2
  let G := fun (s : Fin k → Bool) (i : Fin k) => g i (s i)
  have hz (s : Fin k → Bool) : ∀ᵐ p ∂μ.prod η,
      Tendsto (Walks.mean fun n => u p.1 n * ∏ i, G s i ((R i)^[n] p.2)) atTop (𝓝 0) := by
    obtain ⟨T, h, hT, hh, hprod⟩ := pad_real (g := G s) hc (fun i => hg i (s i))
    simpa only [hprod] using ht (k+3) (by omega) T h hT hh
  filter_upwards [ae_all_iff.mpr hz] with p hp
  refine complex_mean_sum_zero (fun s : Fin k → Bool => ∏ i, c i (s i))
    (fun s n => u p.1 n * ∏ i, G s i ((R i)^[n] p.2)) _ ?_ hp
  intro n
  simp_rw [he]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.prod_mul_distrib, Complex.ofReal_mul, Complex.ofReal_prod, G]
  exact mul_left_comm _ _ _

end StationaryWords.Shift
