-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import Mathlib
@[expose] public section

noncomputable section
namespace StationaryWords.Shift

open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

theorem S_apply (x : Word) (j : ℤ) : S x j = x (1 + j) := rfl

theorem continuous_S : Continuous S := SymbolicDynamics.FullShift.continuous_shift 1

variable {Y : Type*} [MeasurableSpace Y]

variable [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

end StationaryWords.Shift
