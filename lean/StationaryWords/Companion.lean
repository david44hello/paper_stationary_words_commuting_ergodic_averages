-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.StationaryTests

@[expose] public section
noncomputable section

namespace StationaryWords.Words

open Filter MeasureTheory
open scoped Topology ENNReal

universe u

namespace Companion

open StationaryTests

variable {R : ℝ} {Y : Type u} [MeasurableSpace Y] {k : ℕ}

lemma probability (X : Model k R Y) (B : Set Y) (hb : 0 < X.μ B)
    (d : ℤ) (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (orbitLaw (X.imageLaw B) (X.μ B) d N) := by
  let _ := X.prob
  have hρ : X.imageLaw B Set.univ = X.μ B := by
    rw [Model.imageLaw, Measure.map_apply X.measurable_word MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hmap (n : ℕ) : (X.imageLaw B).map (shift (d * n)) Set.univ = X.μ B := by
    rw [Measure.map_apply (measurable_shift _) MeasurableSet.univ, Set.preimage_univ, hρ]
  constructor
  simp only [orbitLaw, smul_apply, smul_eq_mul, sum_apply, hmap, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [mul_comm (N : ℝ≥0∞), ENNReal.inv_mul_cancel (by positivity)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp))]

lemma subsequence (μ : ℕ → Measure (Word R))
    (hp : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j)) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (Word R)), StrictMono φ ∧ WeakLimit (μ ∘ φ) ν := by
  obtain ⟨j, hj⟩ := eventually_atTop.1 hp
  let p : ℕ → ProbabilityMeasure (Word R) := fun i => ⟨μ (i + j), hj _ (by omega)⟩
  obtain ⟨ν, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq p
  refine ⟨fun n => φ n + j, ν, fun a b h => Nat.add_lt_add_right (hφ h) _, inferInstance, ?_⟩
  intro f
  exact ProbabilityMeasure.tendsto_integral_of_compactSpace f ht

lemma extract (X : Model k R Y) (B : Set Y) (hB : MeasurableSet B) (hb : 0 < X.μ B)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (d : ℤ) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (Word R)), StrictMono φ ∧ IntegratedAlong X B d (N ∘ φ) ν := by
  obtain ⟨φ, ν, hm, hw⟩ := subsequence (fun j => orbitLaw (X.imageLaw B) (X.μ B) d (N j))
    ((hN.eventually (eventually_gt_atTop 0)).mono fun _ h => probability X B hb d _ h)
  exact ⟨φ, ν, hm, hB, hb, hN.comp hm.tendsto_atTop, hw⟩

lemma limit_probability (X : Model k R Y) (B : Set Y) (N : ℕ → ℕ) (d : ℤ)
    (γ : Measure (Word R)) (h : IntegratedAlong X B d N γ) : IsProbabilityMeasure γ := by
  let _ := h.2.2.2.1
  have ht := h.2.2.2.2 (1 : C(Word R, ℂ))
  have h1 : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 (∫ _ : Word R, (1 : ℂ) ∂γ)) := by
    refine ht.congr' ?_
    filter_upwards [h.2.2.1.eventually (eventually_gt_atTop 0)] with j hj
    let _ := probability X B h.2.1 d (N j) hj
    simp
  have he := tendsto_nhds_unique h1 tendsto_const_nhds
  constructor
  rw [← ENNReal.toReal_eq_one_iff]
  simpa [integral_const, measureReal_def] using congrArg Complex.re he

/-- Test integral before passing to a limit. -/
lemma integral_orbit (ρ : Measure (Word R)) [IsFiniteMeasure ρ] (b : ℝ≥0∞)
    (d : ℤ) (N : ℕ) (f : C(Word R, ℂ)) :
    (∫ z, f z ∂orbitLaw ρ b d N) =
    ((b * N)⁻¹).toReal • ∑ n ∈ Finset.Icc 1 N, ∫ z, f (shift (d * n) z) ∂ρ := by
  rw [orbitLaw, integral_smul_measure, integral_finsetSum_measure]
  · congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact integral_map (measurable_shift _).aemeasurable f.continuous.aestronglyMeasurable
  · intro n _
    exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def shifted (d : ℤ) (f : C(Word R, ℂ)) : C(Word R, ℂ) :=
  ⟨fun z => f (shift d z), f.continuous.comp (continuous_shift d)⟩

def entry (ρ : Measure (Word R)) (d : ℤ) (f : C(Word R, ℂ)) (n : ℕ) : ℂ :=
  ∫ z, f (shift (d * n) z) ∂ρ

lemma entry_succ (ρ : Measure (Word R)) (d : ℤ) (f : C(Word R, ℂ)) (n : ℕ) :
    entry ρ d (shifted d f) n = entry ρ d f (n + 1) := by
  have he (z : Word R) : shift d (shift (d * n) z) = shift (d * ↑(n + 1 : ℕ)) z := by
    funext t
    simp [shift, mul_add, add_assoc]
  simp only [entry, shifted, ContinuousMap.coe_mk, he]

/-- Telescoping retains exactly the two endpoints, for either time direction. -/
lemma endpoints (ρ : Measure (Word R)) [IsFiniteMeasure ρ] (b : ℝ≥0∞)
    (d : ℤ) (N : ℕ) (f : C(Word R, ℂ)) :
    (∫ z, shifted d f z ∂orbitLaw ρ b d N) - (∫ z, f z ∂orbitLaw ρ b d N) =
    ((b * N)⁻¹).toReal • (entry ρ d f (N + 1) - entry ρ d f 1) := by
  rw [integral_orbit, integral_orbit, ← smul_sub]
  congr 1
  change (∑ n ∈ Finset.Icc 1 N, entry ρ d (shifted d f) n) -
    (∑ n ∈ Finset.Icc 1 N, entry ρ d f n) = _
  simp_rw [entry_succ]
  rw [← Finset.sum_sub_distrib, ← sum_pos]
  exact Finset.sum_range_sub (fun n => entry ρ d f (n+1)) N

lemma endpoint_limit (ρ : Measure (Word R)) [IsFiniteMeasure ρ] (b : ℝ≥0∞)
    (d : ℤ) (f : C(Word R, ℂ)) :
    Tendsto (fun N => (∫ z, shifted d f z ∂orbitLaw ρ b d N) -
      (∫ z, f z ∂orbitLaw ρ b d N)) atTop (𝓝 0) := by
  let C := ‖f‖ * ρ.real Set.univ
  have hb (n : ℕ) : ‖entry ρ d f n‖ ≤ C :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  apply squeeze_zero_norm _ (tendsto_const_div_atTop_nhds_zero_nat (b.toReal⁻¹ * (C + C)))
  intro N
  rw [endpoints, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (hb (N + 1)) (hb 1))) ENNReal.toReal_nonneg)
  simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv,
    div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem stationary_direction (X : Model k R Y) (B : Set Y) (N : ℕ → ℕ) (d : ℤ)
    (γ : Measure (Word R)) (h : IntegratedAlong X B d N γ) : Stationary (shift d) γ := by
  let _ := X.prob
  let _ := limit_probability X B N d γ h
  have fin : IsFiniteMeasure (X.imageLaw B) := by
    unfold Model.imageLaw
    infer_instance
  have htest (f : C(Word R, ℂ)) : (∫ z, shifted d f z ∂γ) = ∫ z, f z ∂γ := by
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique ((h.2.2.2.2 (shifted d f)).sub (h.2.2.2.2 f))
      ((endpoint_limit (X.imageLaw B) (X.μ B) d f).comp h.2.2.1)
  refine ⟨inferInstance, measurable_shift _, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map (measurable_shift _).aemeasurable g.continuous.aestronglyMeasurable]
  let f : C(Word R, ℂ) := ⟨fun z => g z, Complex.continuous_ofReal.comp g.continuous⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact htest f

lemma backward_stationary (γ : Measure (Word R)) (h : Stationary (shift (-1)) γ) :
    Stationary (shift 1) γ := by
  have he : shift (A := Disk R) 1 ∘ shift (-1) = id := by
    funext z n
    change z (-1 + (1 + n)) = z n
    rw [← add_assoc, neg_add_cancel, zero_add]
  refine ⟨h.1, measurable_shift _, ?_⟩
  calc
    γ.map (shift 1) = (γ.map (shift (-1))).map (shift 1) := by rw [h.2.map_eq]
    _ = γ := by rw [Measure.map_map (measurable_shift _) (measurable_shift _), he, Measure.map_id]

end Companion

/-- Compactness for the backward averages and stationarity of both limits.
The original lengths can be restricted to a common subsequence. -/
theorem integratedLimits : claimIntegratedLimits.{u} := by
  intro Y _ k R X B hB hb
  constructor
  · obtain ⟨φ, γ, _, h⟩ := Companion.extract X B hB hb id tendsto_id 1
    exact ⟨γ, φ, h⟩
  · intro N γ h
    obtain ⟨φ, γ', hm, hw⟩ := Companion.extract X B hB hb N h.2.2.1 (-1)
    refine ⟨Companion.stationary_direction X B N 1 γ h, φ, γ', hm, ?_, hw,
      Companion.backward_stationary γ' (Companion.stationary_direction X B _ (-1) γ' hw)⟩
    exact ⟨hB, hb, h.2.2.1.comp hm.tendsto_atTop, h.2.2.2.1,
      fun f => (h.2.2.2.2 f).comp hm.tendsto_atTop⟩

theorem companionLaw : claimCompanionLaw.{u} :=
  companionLaw_of_integratedLimits integratedLimits

/-- Conditional version with precisely the classical pointwise theorem and 6.3 left. -/
theorem gridrank_of_birkhoff_and_pivots
    (birkhoff : NonergodicBirkhoff.{0}) (pivots : claimPivots.{u}) : claimGridrank.{u} :=
  gridrank_of_companion companionLaw (stationaryTests_of_birkhoff birkhoff) pivots

end StationaryWords.Words
