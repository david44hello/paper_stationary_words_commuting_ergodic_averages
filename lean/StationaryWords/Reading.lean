-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MarkOrbit
public import StationaryWords.MarkLoss
public import StationaryWords.TileInitial
public import StationaryWords.TileSamples
public import StationaryWords.OddConsequences
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical

namespace Staging

variable {σ : Measure Residues} {b : Schedule} {g : Waves}

theorem name_with_symmetry (hm : Model σ b g) {F : State → Bool} (hf : OddSign (law b σ) F) :
    ∃ ν : Law, (ν : Measure Word) = (law b σ).map (name b g F) ∧
      Ergodic S (ν : Measure Word) ∧ MeasurePreserving negateSigns (ν : Measure Word) (ν : Measure Word) := by
  obtain ⟨ν,hν,hs,_⟩ := odd_law hm hf
  have := hm.1.1
  obtain ⟨_,hp,hb,hi⟩ := Suspension.automorphism b g hm.1
  obtain ⟨hn,he,_⟩ := names_shift_ae hp hb (hi.mono fun _ h => h.1) hf.1
  have hmap : MeasurePreserving (name b g F) (law b σ) (ν : Measure Word) := ⟨hn,hν.symm⟩
  refine ⟨ν,hν,factor_ergodic (model_ergodic hm) hs hmap he,?_⟩
  have hneg : Measurable (negateSigns : Word → Word) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_of_countable (fun a : Bool => !a)).comp (measurable_pi_apply i)
  refine ⟨hneg,?_⟩
  rw [hν, Measure.map_map hneg hn]
  calc
    _ = (law b σ).map (name b g F ∘ flip) := by
      refine Measure.map_congr ?_
      filter_upwards [negate_name hm hf] with p h
      exact funext fun i => (h i).symm
    _ = _ := by rw [← Measure.map_map hn (flip_preserving b σ).measurable,
      (flip_preserving b σ).map_eq]

theorem name_factor (hm : Model σ b g) {F : State → Bool} (hf : OddSign (law b σ) F) :
    ∃ ν : Law, (ν : Measure Word) = (law b σ).map (name b g F) ∧
      Ergodic S (ν : Measure Word) ∧ SymmetricPatterns (ν : Measure Word) := by
  obtain ⟨ν,hν,he,hs⟩ := name_with_symmetry hm hf
  exact ⟨ν,hν,he,symmetricPatterns_of_preserving hs⟩

/-- Record the aligned cuts and the distinguished word. For all sufficiently
large marker indices, almost surely every marker cut is a recorded cut. -/
structure Reading (σ : Measure Residues) (b : Schedule) (g : Waves) where
  F : State → Bool
  mark : State → Bool
  m : ℕ
  tiles : TileFamily
  W : Fin m → Bool
  obs : OddSign (law b σ) F
  measurable : Measurable mark
  invariant : ∀ p, name b g mark (flip p) = name b g mark p
  future : ∀ᶠ i in atTop, ∀ᵐ p ∂law b σ, ∀ t,
    Markers.cuts b g i p t = true → name b g mark p t = true
  pos : 0 < m
  both : ∀ d, m ≤ d → d ≤ m+1 → (tiles d).Nonempty
  mem : W ∈ tiles m
  symm : TileSymmetric m tiles
  tiled : ∀ᵐ p ∂law b σ, TileCuts m tiles (name b g F p) (name b g mark p)

def first {F : State → Bool} (hf : OddSign (law b σ) F) (g : Waves) : Reading σ b g where
  F := F
  mark := fun _ => true
  m := 1
  tiles := fun _ => univ
  W := fun _ => true
  obs := hf
  measurable := measurable_const
  invariant := by intro p; funext t; simp [name]
  future := Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => by simp [name]
  pos := one_pos
  both := (initial_cuts (fun _ => true)).2.2
  mem := mem_univ _
  symm := (initial_cuts (fun _ => true)).2.1
  tiled := by
    refine Eventually.of_forall fun p => ?_
    have he : name b g (fun _ => true) p = fun _ => true := by funext t; simp [name]
    rw [he]
    exact (initial_cuts _).1

def front (k : ℕ) (c : Word) : Prop := ∃ r : ℕ, r < k ∧ c (-(r:ℤ)) = true

theorem measurable_front (k : ℕ) : MeasurableSet {c | front k c} := by
  simp only [front, ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun r => (MeasurableSet.const _).inter
    (measurableSet_eq_fun (measurable_pi_apply (-(r:ℤ))) measurable_const)

theorem measurable_spaced (M : ℕ) : MeasurableSet {c | Markers.spaced M c} := by
  simp only [Markers.spaced, Markers.gap, ofPred_forall, ofPred_exists, ofPred_and]
  measurability

theorem front_measure (hm : Model σ b g) (i k : ℕ) :
    (law b σ).real {p | front k (Markers.cuts b g i p)} ≤ (k:ℝ) / Markers.length b i := by
  obtain ⟨hprob,hp,hb,hi⟩ := Suspension.automorphism b g hm.1
  obtain ⟨hn,_,hs⟩ := names_shift_ae hp hb (hi.mono fun _ h => h.1)
    (Markers.tick_measurable (b.l i))
  let ν : Law := ⟨_, (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).mpr hprob⟩
  have hmp : MeasurePreserving (Markers.cuts b g i) (law b σ) (ν : Measure Word) := ⟨hn,rfl⟩
  have ht : ∀ᵐ c ∂(ν : Measure Word), Markers.spaced (Markers.length b i) c := by
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable (measurable_spaced (Markers.length b i))]
    exact Markers.spacing hm i
  exact (hmp.measureReal_preimage (measurable_front k).nullMeasurableSet).le.trans
    (cut_loss (ν := ν) hs (Markers.length_sq b i).1 ht k)

end Staging

end StationaryWords.Shift
