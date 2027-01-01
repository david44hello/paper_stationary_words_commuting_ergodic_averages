-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem tracking_selection {α : Type} [Fintype α] (c : State → α) (E : Set State) :
    ∃ D : Finset State, (D : Set State) ⊆ E ∧ D.card ≤ Fintype.card α ∧
      ∀ p ∈ E, ∃ q ∈ D, c p = c q := by
  classical
  let cells := Finset.univ.filter (fun a : α => ∃ p ∈ E, c p = a)
  have h : ∀ a : ↥cells, ∃ p ∈ E, c p = a.val := by
    intro a
    exact (Finset.mem_filter.mp a.property).2
  let f : ↥cells → State := fun a => (h a).choose
  refine ⟨cells.attach.image f, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ cells.attach.image f at hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact (h a).choose_spec.1
  · calc
      (cells.attach.image f).card ≤ cells.attach.card := Finset.card_image_le
      _ = cells.card := by simp only [Finset.card_attach]
      _ ≤ Fintype.card α := Finset.card_le_univ cells
  · intro p hp
    have ha : c p ∈ cells :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, rfl⟩
    let a : ↥cells := ⟨c p, ha⟩
    refine ⟨f a, Finset.mem_image_of_mem f (Finset.mem_attach cells a), ?_⟩
    exact (h a).choose_spec.2.symm

end StationaryWords.Shift
