-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.BoundedBirkhoff
public import StationaryWords.External.Paglino.Birkhoff

noncomputable section
namespace StationaryWords.Words

open Filter MeasureTheory
open scoped Topology

namespace Empirical

variable {R : ℝ}

/-- Start at the first shift so that a Birkhoff average reads times 1 through N. -/
private theorem positive_average (z : Word R) (f : C(Word R, ℂ)) (N : ℕ) :
    birkhoffAverage ℂ (shift 1) f N (shift 1 z) = avg (testSeq f z) N := by
  rw [← birkhoffAverage_comp_apply, birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul]
  exact StationaryTests.reindex f z N

private theorem average_dist (z : Word R) (f g : C(Word R, ℂ)) (N : ℕ) :
    dist (avg (testSeq f z) N) (avg (testSeq g z) N) ≤ dist f g := by
  have he : avg (testSeq f z) N - avg (testSeq g z) N = avg (testSeq (f - g) z) N := by
    simp only [avg, testSeq, sub_apply, Finset.sum_sub_distrib, sub_div]
  rw [dist_eq_norm, dist_eq_norm, he]
  exact Rank.avg_le _ _ (norm_nonneg _) (fun t => (f - g).norm_coe_le_norm (shift t z)) N

private theorem integral_dist (ν : Measure (Word R)) [IsProbabilityMeasure ν]
    (f g : C(Word R, ℂ)) :
    dist (∫ x, f x ∂ν) (∫ x, g x ∂ν) ≤ dist f g := by
  have hi (u : C(Word R, ℂ)) : Integrable u ν :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hi f) (hi g)]
  simpa using norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun x => f x - g x) (C := ‖f - g‖)
    (Eventually.of_forall fun x => (f - g).norm_coe_le_norm x)

/-- Both functionals change by at most the uniform distance between tests. -/
private theorem generic_of_dense {D : Set C(Word R, ℂ)} (hd : Dense D)
    (ν : Measure (Word R)) [IsProbabilityMeasure ν] (z : Word R)
    (h : ∀ g : D, Tendsto (avg (testSeq g.val z)) atTop (𝓝 (∫ x, g.val x ∂ν))) :
    Generic ν z := by
  refine ⟨inferInstance, fun f => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp (hd f) _ hp
  filter_upwards [Metric.tendsto_nhds.mp (h ⟨g, hg⟩) _ hp] with N hN
  change dist (avg (testSeq g z) N) (∫ x, g x ∂ν) < ε / 3 at hN
  have h₁ := (average_dist z f g N).trans_lt hfg
  have h₂ := (integral_dist ν g f).trans_lt (by rwa [dist_comm] : dist g f < ε / 3)
  refine (dist_triangle _ (avg (testSeq g z) N) _).trans_lt ?_
  have h₃ := dist_triangle (avg (testSeq g z) N) (∫ x, g x ∂ν) (∫ x, f x ∂ν)
  linarith only [h₁, h₂, h₃, hN]

/-- A single subsequential probability limit identifies all the dense test limits. -/
private theorem limit_of_dense {D : Set C(Word R, ℂ)} (hd : Dense D) (z : Word R)
    (h : ∀ g : D, Converges (testSeq g.val z)) : HasEmpiricalLimit z := by
  let p : ℕ → ProbabilityMeasure (Word R) := fun n =>
    ⟨empiricalMeasure (shift 1) (shift 1 z) n, inferInstance⟩
  obtain ⟨ν, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq p
  refine ⟨ν, generic_of_dense hd ν z ?_⟩
  intro g
  obtain ⟨c, hc⟩ := h g
  have hw : Tendsto (fun n => avg (testSeq g.val z) (φ n + 1)) atTop
      (𝓝 (∫ x, g.val x ∂(ν : Measure (Word R)))) := by
    refine (ProbabilityMeasure.tendsto_integral_of_compactSpace g.val ht).congr'
      (Eventually.of_forall fun n => ?_)
    change (∫ x, g.val x ∂empiricalMeasure (shift 1) (shift 1 z) (φ n)) = _
    rw [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring NNReal ℂ]
    exact positive_average z g.val _
  have hc' := hc.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  rw [← tendsto_nhds_unique hc' hw]
  exact hc

/-- Paglino's real theorem applied to the two components of a continuous test. -/
private theorem complex_ergodic {γ : Measure (Word R)} [IsProbabilityMeasure γ]
    (he : Ergodic (shift 1) γ) (f : C(Word R, ℂ)) :
    ∀ᵐ z ∂γ, Tendsto (fun n => birkhoffAverage ℂ (shift 1) f n z) atTop
      (𝓝 (∫ x, f x ∂γ)) := by
  have hi : Integrable f γ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  filter_upwards [he.ae_tendsto_birkhoffAverage hi.re, he.ae_tendsto_birkhoffAverage hi.im]
    with z hr hi'
  rw [integral_re hi] at hr
  rw [integral_im hi] at hi'
  have ha := (Complex.continuous_ofReal.tendsto _).comp hr
  have hb := (Complex.continuous_ofReal.tendsto _).comp hi'
  let c := ∫ x, f x ∂γ
  have ht : Tendsto (fun n => birkhoffAverage ℂ (shift 1) f n z) atTop
      (𝓝 ((c.re : ℂ) + (c.im : ℂ) * Complex.I)) := by
    refine (ha.add (hb.mul_const Complex.I)).congr' (Eventually.of_forall fun n => ?_)
    change Complex.ofReal (birkhoffAverage ℝ (shift 1) (Complex.reCLM ∘ f) n z) +
      Complex.ofReal (birkhoffAverage ℝ (shift 1) (Complex.imCLM ∘ f) n z) * Complex.I = _
    rw [← map_birkhoffAverage ℂ ℝ Complex.reCLM, ← map_birkhoffAverage ℂ ℝ Complex.imCLM]
    exact Complex.re_add_im _
  rwa [Complex.re_add_im] at ht

end Empirical

open Empirical in
/-- The last two conclusions of Theorem 6.1, given absolute continuity of the image law. -/
public theorem empirical_of_ac {Y : Type*} [MeasurableSpace Y] {k : ℕ} {R : ℝ}
    (X : Model k R Y) (B : Set Y) (γ : Measure (Word R)) (_hB : MeasurableSet B)
    (hγ : Stationary (shift 1) γ) (hac : X.imageLaw B ≪ γ) :
    (∀ᵐ y ∂X.μ.restrict B, HasEmpiricalLimit (X.word y) ∧ Converges (X.product y)) ∧
    (Ergodic (shift 1) γ → X.genericOn B γ) := by
  let _ := hγ.1
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense C(Word R, ℂ)
  let : Countable D := hD.to_subtype
  have hword : QuasiMeasurePreserving X.word (X.μ.restrict B) γ :=
    ⟨X.measurable_word.aemeasurable, hac⟩
  have hp := hγ.2.quasiMeasurePreserving.comp hword
  constructor
  · have hall : ∀ᵐ z ∂γ, ∀ g : D, ∃ c,
        Tendsto (fun n => birkhoffAverage ℂ (shift 1) g.val n z) atTop (𝓝 c) :=
      ae_all_iff.mpr fun g => BoundedBirkhoff.complex_ae g.val γ hγ
    filter_upwards [hp.ae hall] with y hy
    have hlim : HasEmpiricalLimit (X.word y) := by
      apply limit_of_dense hd
      intro g
      obtain ⟨c, hc⟩ := hy g
      exact ⟨c, hc.congr' (Eventually.of_forall (positive_average (X.word y) g.val))⟩
    refine ⟨hlim, ?_⟩
    obtain ⟨ν, _, hν⟩ := hlim
    rw [← coord_product X y]
    exact ⟨_, hν (coord R)⟩
  · intro he
    have hall : ∀ᵐ z ∂γ, ∀ g : D,
        Tendsto (fun n => birkhoffAverage ℂ (shift 1) g.val n z) atTop
          (𝓝 (∫ x, g.val x ∂γ)) :=
      ae_all_iff.mpr fun g => complex_ergodic he g.val
    filter_upwards [hp.ae hall] with y hy
    exact generic_of_dense hd γ (X.word y) fun g =>
      (hy g).congr' (Eventually.of_forall (positive_average (X.word y) g.val))

end StationaryWords.Words
