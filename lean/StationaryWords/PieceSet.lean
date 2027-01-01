-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FitOpen
public import StationaryWords.ListResidual
public import StationaryWords.ListShift
public import StationaryWords.Joinings
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace Lists

variable {ν : Law} {a : Word}

/-- The inverse translation is a factor of the stationary law. -/
private def previous (x : Word) : Word := fun i => x (-1+i)

private theorem previous_right (x : Word) : S (previous x) = x := by
  funext i
  simp [S_apply,previous,← add_assoc]

private theorem previous_preserving (hν : Stationary ν) :
    MeasurePreserving previous (ν : Measure Word) (ν : Measure Word) := by
  have hS : MeasurePreserving S (ν : Measure Word) (ν : Measure Word) := hν
  have hp : Measurable previous := measurable_pi_iff.mpr fun i => measurable_pi_apply (-1+i)
  have he : previous ∘ S = id := by
    funext x i
    simp [previous,S_apply,← add_assoc]
  refine ⟨hp,?_⟩
  exact (congrArg (Measure.map previous) hS.map_eq.symm).trans
    ((Measure.map_map hp hS.measurable).trans (by rw [he,Measure.map_id]))

theorem fits_shift (hν : Stationary ν) (ha : fits ν a) : fits ν (S a) := by
  obtain ⟨G,hG,hu,h⟩ := ha
  have hp := previous_preserving hν
  refine ⟨previous ⁻¹' G,hG.preimage hp.measurable,hp.quasiMeasurePreserving.ae hu,?_⟩
  intro d hd z hz
  let x := fun i => previous (z i)
  obtain ⟨φ,hφ,ht⟩ := h d hd x hz
  refine ⟨φ,hφ,?_⟩
  have hzero : Tendsto (fun n => (d+1:ℝ)/(φ n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hh := ht.add hzero
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => by unfold pieceError; positivity) ?_
  intro n
  have hx : (fun i => S (x i)) = z := funext fun i => previous_right (z i)
  simpa only [hx] using piece_shift hd a x (φ n)

def residual (ν : Law) := exceptional ν ∩ {a | fits ν a}

theorem properties (hν : Stationary ν) (hm : Minimal ν) (hw : WeakMixing ν)
    (he : a ∈ exceptional ν) (hf : fits ν a) :
    a ∈ residual ν ∧ residual ν ⊆ exceptional ν ∧ closure (residual ν) = K ν ∧
      IsGδ (residual ν) ∧ (ν : Measure Word) (residual ν) = 0 := by
  have hs : residual ν ⊆ exceptional ν := inter_subset_left
  refine ⟨⟨he,hf⟩,hs,?_,(exceptional_isGδ ν).inter (fits_isGδ ν piece_continuous),
    measure_mono_null hs (exceptional_null hw)⟩
  refine Subset.antisymm (closure_minimal (fun _ hx => (hs hx).1)
    Measure.isClosed_support) ((hm a he.1).trans (closure_mono ?_))
  rintro _ ⟨n,rfl⟩
  change S^[n] a ∈ residual ν
  induction n with
  | zero => exact ⟨he,hf⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨exceptional_shift hν ih.1,fits_shift hν ih.2⟩

end Lists

end StationaryWords.Shift
