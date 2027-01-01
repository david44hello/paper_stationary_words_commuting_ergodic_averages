-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.Generic
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Lists
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
theorem piece_continuous {d : ℕ} (hd : 0 < d) (N : ℕ) :
    Continuous (fun x : Word × (Fin d → Word) => pieceError hd x.1 x.2 N) := by
  let mismatch : Bool × Bool → ℝ := fun p => if p.1 ≠ p.2 then 1 else 0
  have hm : Continuous mismatch := continuous_of_discreteTopology
  have hs : Continuous (fun x : Word × (Fin d → Word) =>
      ∑ n ∈ Finset.Icc 1 N, mismatch (x.1 n, x.2 (pieceIndex hd N n) n)) := by
    refine continuous_finsetSum _ fun n _ => ?_
    have hp : Continuous (fun x : Word × (Fin d → Word) =>
        (x.1 (n : ℤ), x.2 (pieceIndex hd N n) (n : ℤ))) := by
      fun_prop
    exact hm.comp hp
  simpa only [pieceError, mismatch, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one] using hs.div_const (N : ℝ)

end StationaryWords.Shift.Lists
