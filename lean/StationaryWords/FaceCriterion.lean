-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FaceOsc
public import StationaryWords.FaceNull
public import StationaryWords.PivotSets
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

/-- For each reset vertex a closed set of positive mass would have to
contain an oscillating word approximated by convergent face tests.
It suffices to rule out each vertex separately before summing. -/
theorem convergence_of_faces (hfk : Recurrence.{u})
    {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ}
    (X : Model k R Y) (B : Set Y) (γ : Measure (Word R)) (hk : 1 ≤ k)
    (hi : Integrated X B γ) (f : C(Word R,ℂ)) (hf : FaceCriterion k γ f) :
    ∀ᵐ y ∂X.μ.restrict B, Converges (testSeq f (X.word y)) := by
  obtain ⟨N,hi⟩ := hi
  by_contra hbad
  obtain ⟨δ,ho⟩ := Rank.oscillation_witness X B hi.1 f hbad
  obtain ⟨C,hC,hδ,hpos⟩ := positive_compact ho
  obtain ⟨ε,he,hle,m,L,J,hm,hL,_,a,P,F,ha,hp,_,hF,hκ⟩ := hf _ (half_pos ho.1)
  obtain ⟨V,hV⟩ := acts_exists X
  obtain ⟨κ,hc,hr⟩ := realize_all hfk hk hm hV hi
  let E := obstruction C f ε L J a P F
  have hnull (i : Vertex k m) :
      Tendsto (fun H : ℕ => (drawLaw X V i (H+1)).real (E i)) atTop (𝓝 0) := by
    apply centered_null hV ha hp i (obstruction_closed hC hp.1 hF i)
    rintro z ⟨hz,happrox⟩ htests
    exact (hδ _ hz).not_ge ((osc_of_approx hL he happrox htests).trans (by linarith))
  have hzero := tendsto_finsetSum Finset.univ (fun i _ => hnull i)
  rw [Finset.sum_const_zero] at hzero
  have hle' := ge_of_tendsto hzero (Eventually.of_forall
    (obstruction_mass hV hi.1 hr hm hp hF (hκ κ hc) hC))
  exact (pow_pos hpos _).not_ge hle'

/-- Theorem 6.5, with the common conull set for each multiplier family. -/
theorem gridmultipliers (hfk : Recurrence.{u}) :
    claimGridmultipliers.{u} := by
  intro Y _ k R X B γ hk hi
  have h := convergence_of_faces hfk X B γ hk hi
  exact ⟨h,fun hc => by simpa only [coord_product] using h (coord R) hc⟩

end StationaryWords.Words.Grids
