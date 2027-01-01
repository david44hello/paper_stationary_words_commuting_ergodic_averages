-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

private lemma support_inter_pos {ν : Law} {x : Word} {s : Set Word}
    (hx : x ∈ K ν) (hs : s ∈ 𝓝 x) :
    0 < (ν : Measure Word) (s ∩ K ν) := by
  have hK : ∀ᵐ y ∂(ν : Measure Word), y ∈ K ν := by
    unfold K
    first
    | exact (ν : Measure Word).support_mem_ae
    | exact (ν : Measure Word).ae_mem_support
    | exact ae_iff.mpr (ν : Measure Word).measure_compl_support
  have heq : s ∩ K ν =ᵐ[(ν : Measure Word)] s := by
    filter_upwards [hK] with y hy
    change (y ∈ s ∧ y ∈ K ν) ↔ y ∈ s
    exact and_iff_left hy
  rw [measure_congr heq]
  change x ∈ (ν : Measure Word).support at hx
  rw [Measure.mem_support_iff_forall] at hx
  simpa only [pos_iff_ne_zero] using @hx s hs

private lemma square_open_inter_pos {ν : Law} {U : Set (Word × Word)}
    (hU : IsOpen U) (hne : (U ∩ (K ν ×ˢ K ν)).Nonempty) :
    0 < ((ν : Measure Word).prod ν) (U ∩ (K ν ×ˢ K ν)) := by
  obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := hne
  have hn : U ∈ 𝓝 (a, b) := hU.mem_nhds hab
  rw [nhds_prod_eq] at hn
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hn
  have hsub : (A ∩ K ν) ×ˢ (B ∩ K ν) ⊆ U ∩ (K ν ×ˢ K ν) := by
    rintro ⟨x, y⟩ ⟨⟨hx, hxK⟩, hy, hyK⟩
    exact ⟨hAB ⟨hx, hy⟩, hxK, hyK⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr
    (mul_ne_zero (support_inter_pos ha hA).ne' (support_inter_pos hb hB).ne')

private lemma visit_of_ergodic {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Ergodic f μ) {A B : Set X}
    (ha : 0 < μ A) (hb : 0 < μ B) (hB : MeasurableSet B) :
    ∃ x ∈ A, ∃ n : ℕ, f^[n] x ∈ B := by
  let g : X → ℝ := B.indicator fun _ => (1 : ℝ)
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hB
  have hpos : 0 < ∫ x, g x ∂μ := by
    unfold g
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos hb.ne' (measure_ne_top μ B)
  have hlim := hf.ae_tendsto_birkhoffAverage hg
  by_contra h
  apply ha.ne'
  refine measure_mono_null ?_ (ae_iff.mp hlim)
  intro x hx htx
  have hmiss (n : ℕ) : f^[n] x ∉ B := by
    intro hn
    exact h ⟨x, hx, n, hn⟩
  have hzero (n : ℕ) : g (f^[n] x) = 0 := by
    simp [g, Set.indicator, hmiss]
  have havg (n : ℕ) : birkhoffAverage ℝ f g n x = 0 := by
    simp [birkhoffAverage, birkhoffSum, hzero]
  have ht0 : Tendsto (fun n => birkhoffAverage ℝ f g n x) atTop (𝓝 0) := by
    simp_rw [havg]
    exact tendsto_const_nhds
  exact hpos.ne' (tendsto_nhds_unique htx ht0)

theorem transitive_of_mixing {ν : Law} (hmix : WeakMixing ν) :
    TransitiveSquare ν := by
  intro U V hU hV hUne hVne M
  have he : Ergodic square ((ν : Measure Word).prod ν) := hmix
  have hK : IsClosed (K ν) := (ν : Measure Word).isClosed_support
  have hmeas : MeasurableSet (V ∩ (K ν ×ˢ K ν)) :=
    hV.measurableSet.inter (hK.prod hK).measurableSet
  have hp := he.toMeasurePreserving.iterate M
  have hpos : 0 < ((ν : Measure Word).prod ν) (square^[M] ⁻¹' (V ∩ (K ν ×ˢ K ν))) := by
    rw [← Measure.map_apply hp.measurable hmeas, hp.map_eq]
    exact square_open_inter_pos hV hVne
  obtain ⟨x, hx, n, hn⟩ := visit_of_ergodic he (square_open_inter_pos hU hUne)
    hpos (hp.measurable hmeas)
  exact ⟨x, hx, M+n, Nat.le_add_right M n, by rw [Function.iterate_add_apply]; exact hn⟩

end StationaryWords.Shift
