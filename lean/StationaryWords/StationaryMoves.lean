-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PlaneZero
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
open ProbabilityTheory

variable {k : ℕ}

private theorem move_plane_measure (d : Fin k → ℤ) (v : Site k)
    {π : Measure Plane} (hp : CenteredMixing π) :
    MeasurePreserving (moveFields d v) (sampleLaw k π) (sampleLaw k π) := by
  have := hp.1
  have hm := hp.2.1 (form d v, 1)
  refine ⟨Measurable.of_eval fun i => hm.measurable.comp (measurable_pi_apply i),?_⟩
  have he := Measure.infinitePi_map_pi (fun _ : Fin k => π)
    (Y := fun _ => Plane) (f := fun _ => planeShift (form d v,1)) (fun _ => hm.measurable)
  rw [hm.map_eq] at he
  exact he

private theorem move_axes_measure (v : Site k) :
    MeasurePreserving (translateAxes v) (axesLaw k) (axesLaw k) := by
  let e : (Fin k × Site k) ≃ (Fin k × Site k) :=
    { toFun := fun p => (p.1, p.2 - Function.update v p.1 0)
      invFun := fun p => (p.1, p.2 + Function.update v p.1 0)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (i.1, i.2 + Function.update v i.1 0),?_⟩
  have he : translateAxes v = ⇑(e.piCongrLeft (fun _ => Bool)) := by
    funext D i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Equiv.piCongrLeft_apply_apply]
    simp [translateAxes,e]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ => fair) e

theorem evolve_measure (d : Fin k → ℤ) {π : Measure Plane} (hp : CenteredMixing π)
    {ρ : Measure (Increments k)} (hs : StationaryIncrements ρ) :
    MeasurePreserving (evolve d) (envLaw ρ π) (envLaw ρ π) := by
  have := hp.1
  have := hs.1
  have := sample_prob (k:=k) (π:=π)
  have := axes_prob (k:=k)
  let V (v : Site k) := Prod.map (moveFields d v) (translateAxes v)
  have hV (v) := (move_plane_measure d v hp).prod (move_axes_measure v)
  apply hs.2.1.skew_product (g := fun c => V (c 0))
  · have hm : Measurable (fun x : (PlaneTuple k × Axes k) × Site k => V x.2 x.1) :=
      measurable_from_prod_countable_left fun v => (hV v).measurable
    exact hm.comp (measurable_snd.prodMk ((measurable_pi_apply (0:ℤ)).comp measurable_fst))
  exact Eventually.of_forall fun c => (hV (c 0)).map_eq

/-- Theorem 3.6 for any centered mixing input planes in the construction.
The increments need only be stationary, supported on the zero layer
and sampled independently of the field. -/
theorem stationary_moves (hb : Words.Grids.IndicatorBirkhoff.{0}) :
    claimStationarymoves := by
  rintro k q h d μ _ ⟨p,π,_,_,hr,hp,rfl⟩ ρ hs
  have := hp.1
  have : NeZero p.q := ⟨by have := p.hk; have := p.hq; omega⟩
  exact cancellation_of_signal d p hr hs
    (signal_zero hb d (by have := p.hk; omega) hp hs (evolve_measure d hp hs))

end StationaryWords.Fields.Planes
