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
theorem piece_indices {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (i : Fin d) :
    ((Finset.Icc 1 N).filter fun n => pieceIndex hd N n = i) =
      Finset.Ioc (i.val*N/d) ((i.val+1)*N/d) := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  have hindex (hn : 1 ≤ n ∧ n ≤ N) :
      pieceIndex hd N n = i ↔ i.val*N/d < n ∧ n ≤ (i.val+1)*N/d := by
    have hpos : 0 < n*d := Nat.mul_pos hn.1 hd
    have hle : n*d ≤ d*N := by
      rw [Nat.mul_comm d N]
      exact Nat.mul_le_mul_right d hn.2
    have hlt : (n*d-1)/N < d := by
      apply (Nat.div_lt_iff_lt_mul hN).mpr
      omega
    rw [Fin.ext_iff]
    change ((n*d-1)/N) % d = i.val ↔ _
    rw [Nat.mod_eq_of_lt hlt, Nat.div_lt_iff_lt_mul hd,
      Nat.le_div_iff_mul_le hd]
    have hlo : i.val ≤ (n*d-1)/N ↔ i.val*N ≤ n*d-1 :=
      Nat.le_div_iff_mul_le hN
    have hhi : (n*d-1)/N < i.val+1 ↔ n*d-1 < (i.val+1)*N :=
      Nat.div_lt_iff_lt_mul hN
    omega
  constructor
  · rintro ⟨hn, hi⟩
    exact (hindex hn).mp hi
  · intro h
    have hmul : n*d ≤ N*d := by
      calc
        n*d ≤ (i.val+1)*N := (Nat.le_div_iff_mul_le hd).mp h.2
        _ ≤ d*N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.isLt)
        _ = N*d := Nat.mul_comm d N
    have hn : 1 ≤ n ∧ n ≤ N := by
      constructor
      · exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h.1)
      · exact Nat.le_of_mul_le_mul_right hmul hd
    exact ⟨hn, (hindex hn).mpr h⟩

end StationaryWords.Shift.Lists
