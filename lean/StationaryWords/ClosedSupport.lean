-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

private lemma mapsTo_support {ν : Law} (hν : Stationary ν) :
    MapsTo S (K ν) (K ν) := by
  have hm : MeasurePreserving S (ν : Measure Word) (ν : Measure Word) := hν
  intro x hx
  simp only [K, Measure.mem_support_iff_forall, ← pos_iff_ne_zero] at hx ⊢
  have hopen (U : Set Word) (hU : IsOpen U) (hxU : S x ∈ U) :
      0 < (ν : Measure Word) U := by
    rw [← hm.map_eq, Measure.map_apply hm.measurable hU.measurableSet]
    first
    | exact hx (S ⁻¹' U) ((hU.preimage continuous_S).mem_nhds hxU)
    | exact hx (S ⁻¹' U) (hU.preimage continuous_S) hxU
  first
  | exact hopen
  | intro U hU
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
    exact (hopen V hV hxV).trans_le (measure_mono hVU)

private lemma empirical_integral (f : Word → Word) (x : Word) (n : ℕ)
    (g : Word → ℝ) (hg : Measurable g) :
    (∫ z, g z ∂empiricalMeasure f x n) =
      birkhoffAverage ℝ f g (n + 1) x := by
  rw [integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)]

private lemma orbit_support_compl_null {ν : Law} (hν : Stationary ν)
    {a : Word} (ha : a ∈ K ν) (n : ℕ) :
    (orbit S a n : Measure Word) (K ν)ᶜ = 0 := by
  have hS := mapsTo_support hν
  have hiter (k : ℕ) : S^[k] (S a) ∈ K ν := by
    induction k with
    | zero => exact hS ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hS ih
  have hK : IsClosed (K ν) := by
    unfold K
    apply Measure.isClosed_support
  let F : Set Word := (K ν)ᶜ
  have hF : MeasurableSet F := hK.isOpen_compl.measurableSet
  let g : Word → ℝ := F.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hF
  have hgzero (k : ℕ) : g (S^[k] (S a)) = 0 := by
    have hout : S^[k] (S a) ∉ F := by
      simpa [F] using hiter k
    exact Set.indicator_of_notMem hout _
  have hz : (∫ z, g z ∂empiricalMeasure S (S a) n) = 0 := by
    rw [empirical_integral S (S a) n g hg]
    simp [birkhoffAverage, birkhoffSum, hgzero]
  change (∫ z, F.indicator (fun _ => (1 : ℝ)) z
    ∂empiricalMeasure S (S a) n) = 0 at hz
  rw [integral_indicator hF, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def] at hz
  change empiricalMeasure S (S a) n F = 0
  by_contra hne
  exact (ENNReal.toReal_pos hne (measure_ne_top _ _)).ne' hz

open MeasureTheory.ProbabilityMeasure in
private lemma weak_limit_compl_null {μ : ℕ → Law} {ρ : Law}
    (h : Tendsto μ atTop (𝓝 ρ)) {F : Set Word} (hF : IsClosed F)
    (hμ : ∀ n, (μ n : Measure Word) Fᶜ = 0) :
    (ρ : Measure Word) Fᶜ = 0 := by
  have hle : (ρ : Measure Word) Fᶜ ≤
      liminf (fun n => (μ n : Measure Word) Fᶜ) atTop := by
    first
    | exact le_liminf_measure_open_of_tendsto h hF.isOpen_compl
    | exact le_liminf_measure_open_of_tendsto hF.isOpen_compl h
  simp only [hμ, liminf_const] at hle
  exact le_antisymm hle bot_le

theorem invariant_on_support {ν : Law} (hν : Stationary ν)
    {a : Word} (ha : a ∈ K ν) {ρ : Law} (hc : MapClusterPt ρ atTop (orbit S a)) :
    ∀ᵐ x ∂(ρ : Measure Word), x ∈ K ν := by
  have hK : IsClosed (K ν) := by
    unfold K
    apply Measure.isClosed_support
  obtain ⟨φ, _, hφ⟩ := hc.tendsto_subseq
  rw [ae_iff]
  change (ρ : Measure Word) (K ν)ᶜ = 0
  apply weak_limit_compl_null hφ hK
  intro n
  exact orbit_support_compl_null hν ha (φ n)

end StationaryWords.Shift
