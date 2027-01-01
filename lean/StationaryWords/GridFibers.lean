-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridRealize
public import StationaryWords.FiberLevels
public import StationaryWords.FiberSquare
public import StationaryWords.FiberCollision
public import StationaryWords.FiberConvergence
public import StationaryWords.FiberTail
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

/-- Theorem 6.2. Simultaneous recurrence supplies repetitions in the
aligned grids. Birkhoff on the countable fibers supplies convergence
of actual return frequencies. The counting and limiting arguments
use the same one-axis return probabilities for both estimates. -/
theorem gridfibers (hfk : Recurrence.{u}) (hb : IndicatorBirkhoff.{u}) :
    claimGridfibers.{u} := by
  intro Y _ k m R X B γ hk hm hi hf
  obtain ⟨V,hV⟩ := acts_exists X
  obtain ⟨N,hN⟩ := hi
  obtain ⟨κ,hκ,hr⟩ := realize_all hfk hk hm hV hN
  have hmass := mass_of_collision hV hN.1 hf hκ hr hm
    (fun _ hc _ hh _ _ _ hn => collision_bound hV hc hh hn)
    (fun _ hc i _ ht => square_limit X hc i ht)
  have hconv : ∀ C, MeasurableSet C → ∀ i, Convergent X C i :=
    fun _ hc i => return_convergence X hc i hb
  have hr' : 2 ≤ m^k := hm.trans (by simpa using
    (Nat.pow_le_pow_right (by omega : 0 < m) hk))
  obtain ⟨hcover,htail⟩ := fiber_tail hmass hN.1 hr' hconv
    (measurableSet_word_mem_levels X hN.1)
  have hg := (intlaw hfk X B γ hk hm ⟨N,hN⟩ hf).2.2.2
  have hγ := Companion.stationary_direction X B N _ _ hN
  refine ⟨⟨levels X B,levels_properties X hN.1,hcover,htail⟩,?_,
    sharp_image_estimate hmass hN.1 hγ ⟨N,hN⟩ hg hconv hk hm⟩
  filter_upwards [hcover] with y hy
  obtain ⟨i,M,hM,h⟩ := hy
  exact ⟨i,density_of_mem hM h⟩

end StationaryWords.Words.Grids
