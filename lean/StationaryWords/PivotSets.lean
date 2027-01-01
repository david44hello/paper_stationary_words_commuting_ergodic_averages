-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridTerms
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ}
    {X : Model k R Y} {B : Set Y} {f : C(Word R,ℂ)} {δ : ℝ}

private theorem measurable_osc (f : C(Word R,ℂ)) : Measurable (osc f) := by
  have hm (n : ℕ) : Measurable (fun z => M f z n) := by
    unfold M avg testSeq
    refine Measurable.div_const (Finset.measurable_fun_sum _ fun j _ => ?_) _
    exact f.continuous.measurable.comp (measurable_shift _)
  exact Measurable.iInf fun _ => Measurable.iSup fun n =>
    Measurable.iSup fun m => ((hm n.val).sub (hm m.val)).norm

theorem positive_compact (ho : Oscillates X B f δ) :
    ∃ C : Set (Word R), IsCompact C ∧ (∀ z ∈ C, δ < osc f z) ∧
      0 < X.μ.real (starts X B C) := by
  have := X.prob
  have : IsFiniteMeasure (X.imageLaw B) := by unfold Model.imageLaw; infer_instance
  let E := {z | δ < osc f z}
  have hm : MeasurableSet E := measurableSet_lt measurable_const (measurable_osc f)
  have hpos : 0 < X.imageLaw B E := by
    rw [Model.imageLaw,Measure.map_apply X.measurable_word hm,
      Measure.restrict_apply (X.measurable_word hm), inter_comm]
    exact ho.2
  rw [hm.measure_eq_iSup_isCompact (X.imageLaw B)] at hpos
  obtain ⟨C,hC⟩ := lt_iSup_iff.mp hpos
  obtain ⟨hsub,hC⟩ := lt_iSup_iff.mp hC
  obtain ⟨hc,hC⟩ := lt_iSup_iff.mp hC
  rw [Model.imageLaw,Measure.map_apply X.measurable_word hc.measurableSet,
    Measure.restrict_apply (X.measurable_word hc.measurableSet)] at hC
  exact ⟨C,hc,fun _ hz => hsub hz, ENNReal.toReal_pos hC.ne' (measure_ne_top _ _)⟩

private theorem compact_small {γ : Measure (Word R)} [IsProbabilityMeasure γ]
    {G : Set (Word R)} (hG : MeasurableSet G) (hg : G ∈ ae γ)
    {ε : ℝ} (he : 0 < ε) : ∃ K ⊆ G, IsCompact K ∧ γ.real Kᶜ < ε := by
  obtain ⟨K,hK,hc,hs⟩ := hG.exists_isCompact_sdiff_lt (measure_ne_top γ _)
    (ENNReal.ofReal_pos.mpr he).ne'
  have hle : Kᶜ ≤ᵐ[γ] (G \ K) := by
    filter_upwards [hg] with x hx
    exact fun h => ⟨hx,h⟩
  exact ⟨K,hK,hc,(ENNReal.toReal_lt_of_lt_ofReal (lt_of_le_of_lt (measure_mono_ae hle) hs))⟩

/-- Two compact sets, one in each conull set, give a common compact
target for all the nonpivot vertices in the simultaneous limit. -/
theorem compact_both {γ γ' : Measure (Word R)} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure γ'] {G H : Set (Word R)} (hG : MeasurableSet G)
    (hH : MeasurableSet H) (hg : G ∈ ae γ) (hh : H ∈ ae γ') (k : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K ⊆ G ∪ H, IsCompact K ∧ (k:ℝ) * (γ.real Kᶜ + γ'.real Kᶜ) < ε := by
  have hp : 0 < ε / (2*((k:ℝ)+1)) := by positivity
  obtain ⟨S,hS,hs,hs'⟩ := compact_small hG hg hp
  obtain ⟨T,hT,ht,ht'⟩ := compact_small hH hh hp
  refine ⟨S ∪ T,union_subset_union hS hT,hs.union ht,?_⟩
  have h₁ := (measureReal_mono (μ := γ)
    (compl_subset_compl.mpr (subset_union_left (s := S) (t := T)))).trans_lt hs'
  have h₂ := (measureReal_mono (μ := γ')
    (compl_subset_compl.mpr (subset_union_right (s := S) (t := T)))).trans_lt ht'
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁.le h₂.le) (Nat.cast_nonneg k)).trans_lt ?_
  field_simp
  linarith

end StationaryWords.Words.Grids
