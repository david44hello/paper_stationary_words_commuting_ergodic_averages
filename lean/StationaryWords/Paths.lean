-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift

open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped unitInterval
open Polynomial

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

end StationaryWords.Shift
