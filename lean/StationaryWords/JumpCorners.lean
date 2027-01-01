-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CornerTransfer
public import StationaryWords.JumpAxes
public import StationaryWords.FlatBridge
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

universe u v

private theorem sampled_corners {k : ℕ} (p : Fields.Params k)
    {X : Type u} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    {T : Lattice k → X → X} {f : Fin k → X → ℝ}
    (ht : PreservingAction m T) (hf : UnitInputs m f) (hj : JumpGroup.{u,0})
    {μ : Measure (Increments (Lattice k))} [IsProbabilityMeasure μ]
    (hs : MeasurePreserving shift μ μ)
    (hc : ∀ᵐ c ∂μ, (∀ i, layer (c i) = 0) ∧ ThirdLog c) :
    ∀ᵐ x ∂μ.prod (Fields.flatLaw p (m.map (nameAt T f))),
      Fields.Cancels 1 (position x.1) x.2 := by
  have hn := measurable_nameAt ht hf
  let ν := m.map (nameAt T f)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Fields.flatLaw p ν) := Fields.flatLaw_probability p ν
  have hb : ∀ᵐ z ∂ν, ∀ i t, |z i t| ≤ 1 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro t
    have hset : MeasurableSet {z : Fields.Base k | |z i t| ≤ 1} := by
      exact measurableSet_le ((measurable_pi_apply t).comp
        (measurable_pi_apply i)).abs measurable_const
    apply (ae_map_iff hn.aemeasurable hset).mpr
    exact (ht.2.2 t).quasiMeasurePreserving.ae (hf i).2
  apply (Measure.ae_prod_iff_ae_ae measurable_corner_path).mpr
  filter_upwards [hc,average_limit hj ht hf p hs (hc.mono fun _ h => h.2)] with c h hlim
  have hzero := layer_zero_position h.1
  have hfair : ∀ᵐ z ∂ν, ∀ᵐ D ∂fair (Lattice k), Tendsto (mean (cornerTerm p (position c) z
      (fun n => sign (D (position c n))))) atTop (𝓝 0) := by
    rw [ae_map_iff hn.aemeasurable (measurable_from_name p (position c))]
    exact hlim
  refine transfer_prediction p (position c) (fun n _ => hzero n) hb ?_
  filter_upwards [hfair] with z hz
  exact axes_transfer p.hk _ hzero _ (cornerTerm_event p _ z) hz

theorem jump_corners (hj : JumpGroup.{u,0}) : JumpCorners.{u} := by
  intro k hk q hq r hr h₀ hh X _ m hm T f ht hf μ hμ hs hc
  let p : Fields.Params k := ⟨q,r,h₀,hk,hq,Finset.mem_Icc.mp hr,hh⟩
  have he : flatLaw (by omega : 0 < k) q r h₀ m T f =
      Fields.flatLaw p (m.map (nameAt T f)) := flat_bridge p ht hf
  rw [he]
  filter_upwards [sampled_corners p ht hf hj hs hc] with x hx
  exact corner_of_cancels hx

/-- Theorem 4.5. The scalar input is used for the original group and
for the zero-layer application to the lattice. -/
theorem jump_returns (hj : GoelJumps.{max v u}) (hj' : GoelJumps.{u}) :
    claimJumpReturns.{u,v} :=
  ⟨jump_group hj, jump_corners (jump_group hj')⟩

end StationaryWords.Walks.Jumps
