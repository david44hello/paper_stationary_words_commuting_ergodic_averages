-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem measurable_readable (xs : List Word) (j A M : ℕ) (δ : ℝ) :
    MeasurableSet {z | readable xs j A M δ z} := by
  have hm (x : Word) (N : ℕ) : Measurable (fun z : Word => wrong z x N) := by
    let f (v : ↥(Finset.Icc 1 N) → Bool) :=
      (Finset.univ.filter fun i : ↥(Finset.Icc 1 N) => v i ≠ x i.val).card
    have h : Measurable (fun z : Word => fun i : ↥(Finset.Icc 1 N) => z i.val) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    convert (measurable_of_finite f).comp h using 1
    funext z
    simp only [Function.comp_apply, f, wrong]
    exact Finset.card_bij (fun i hi => (⟨i,(Finset.mem_filter.mp hi).1⟩ : ↥(Finset.Icc 1 N)))
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ he => congrArg Subtype.val he)
      (fun i hi => ⟨i.val, Finset.mem_filter.mpr ⟨i.property,(Finset.mem_filter.mp hi).2⟩,rfl⟩)
  have he : {z | readable xs j A M δ z} = ⋃ i : Fin xs.length,
      {z | ∀ N : ℕ, 2^j*A ≤ N → N ≤ M → (wrong z xs[i] N : ℝ) ≤ (3*δ + 1/2^j)*N} := by
    ext z
    simp only [readable,mem_ofPred,mem_iUnion]
    constructor
    · rintro ⟨x,hx,hh⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨i,hh⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,List.get_mem xs i,hi⟩
  rw [he]
  refine MeasurableSet.iUnion fun i => ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le
      ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hm xs[i] N)) measurable_const

end StationaryWords.Shift
