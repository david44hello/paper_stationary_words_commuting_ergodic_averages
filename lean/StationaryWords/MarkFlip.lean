-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Markers
public import StationaryWords.Suspension
public import StationaryWords.Odometer
public import StationaryWords.Schedule
public import StationaryWords.NameOrbit
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
namespace Markers
end Markers
open Markers
theorem negate_name {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hm : Model σ b g) {F : State → Bool} (hF : OddSign (law b σ) F) :
    ∀ᵐ p ∂law b σ, ∀ t : ℤ, name b g F (flip p) t = !(name b g F p t) := by
  obtain ⟨_, hT, hback, _⟩ := Suspension.automorphism b g hm.1
  have hiter (U : State → State)
      (hU : MeasurePreserving U (law b σ) (law b σ))
      (hc : Function.Commute U flip) (n : ℕ) :
      ∀ᵐ p ∂law b σ, F (U^[n] (flip p)) = !(F (U^[n] p)) := by
    filter_upwards [(hU.iterate n).quasiMeasurePreserving.ae hF.2] with p hp
    rw [hc.iterate_left n p]
    exact hp
  apply ae_all_iff.mpr
  intro t
  by_cases ht : 0 ≤ t
  · simp only [name, if_pos ht]
    exact hiter (T b g) hT (fun _ => rfl) t.toNat
  · simp only [name, if_neg ht]
    exact hiter (Tback b g) hback (fun _ => rfl) (-t).toNat

end StationaryWords.Shift
