-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Shift
public import StationaryWords.Walks
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem names_shift_ae {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hp : MeasurePreserving (T b g) (law b σ) (law b σ))
    (hb : MeasurePreserving (Tback b g) (law b σ) (law b σ))
    (hleft : ∀ᵐ p ∂law b σ, Tback b g (T b g p) = p)
    {F : State → Bool} (hm : Measurable F) :
    Measurable (name b g F) ∧
    (∀ᵐ p ∂law b σ, name b g F (T b g p) = S (name b g F p)) ∧
    MeasurePreserving S ((law b σ).map (name b g F)) ((law b σ).map (name b g F)) := by
  have hn : Measurable (name b g F) := by
    unfold name
    first
    | apply measurable_pi_lambda
    | apply Measurable.of_eval
    intro j
    by_cases hj : 0 ≤ j
    · simp only [if_pos hj]
      exact hm.comp (hp.measurable.iterate j.toNat)
    · simp only [if_neg hj]
      exact hm.comp (hb.measurable.iterate (-j).toNat)
  have hs : ∀ᵐ p ∂law b σ, name b g F (T b g p) = S (name b g F p) := by
    filter_upwards [hleft] with p h
    funext j
    rw [S_apply]
    unfold name
    by_cases hj : 0 ≤ j
    · have hj' : 0 ≤ 1 + j := by omega
      have he : (1 + j).toNat = j.toNat + 1 := by omega
      rw [if_pos hj, if_pos hj', he, Function.iterate_succ_apply]
    · have he : (-j).toNat = (-(1 + j)).toNat + 1 := by omega
      rw [if_neg hj, he, Function.iterate_succ_apply, h]
      by_cases hz : 1 + j = 0
      · simp [hz]
      · rw [if_neg (show ¬ 0 ≤ 1 + j by omega)]
  refine ⟨hn, hs, continuous_S.measurable, ?_⟩
  calc
    ((law b σ).map (name b g F)).map S
        = (law b σ).map (S ∘ name b g F) :=
          Measure.map_map continuous_S.measurable hn
    _ = (law b σ).map (name b g F ∘ T b g) := by
          apply Measure.map_congr
          filter_upwards [hs] with p h
          exact h.symm
    _ = ((law b σ).map (T b g)).map (name b g F) :=
          (Measure.map_map hn hp.measurable).symm
    _ = (law b σ).map (name b g F) := by rw [hp.map_eq]

end StationaryWords.Shift
