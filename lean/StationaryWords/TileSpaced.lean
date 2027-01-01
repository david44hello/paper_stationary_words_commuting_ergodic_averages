-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TileStep
public import StationaryWords.Uniform
public import StationaryWords.Correlation
public import StationaryWords.Markers
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem tileCuts_of_spaced {M : ℕ} {C : Word} (hs : Markers.spaced M C) :
    TileCuts M (fun _ => Set.univ) C C := by
  intro t
  obtain ⟨⟨n, hn, hcn⟩, hgap⟩ := hs t
  refine ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, hcn⟩, ?_⟩
  cases ht : C t with
  | false => exact Or.inl rfl
  | true =>
    right
    obtain ⟨d, hlo, hhi, hend, hint⟩ := hgap ht
    have hat : TileAt (fun _ => Set.univ) C C t d := by
      refine ⟨Set.mem_univ _, hend, ?_⟩
      funext i
      have hi := i.isLt
      change C (t + 1 + (i.val : ℤ)) = false
      have he : t + 1 + (i.val : ℤ) = t + ((i.val + 1 : ℕ) : ℤ) := by
        omega
      rw [he]
      exact hint (i.val + 1) (by omega) (by omega)
    rcases (show d = M ∨ d = M + 1 by omega) with hd | hd
    · subst d
      exact Or.inl hat
    · subst d
      exact Or.inr hat

end StationaryWords.Shift
