-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridTerms
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}

/-- A fixed difference of shift times either violates the desired
separation or incurs just the measure of the bad starts at that lag. -/
def loss (X : Model k R Y) (B : Set Y) (U : Set (Word R)) (L : ℕ) (d : ℤ) : ℝ :=
  if |d| ≤ (L:ℤ) then 1 else X.μ.real (starts X B (shift d ⁻¹' Uᶜ))

def cheap (X : Model k R Y) (B : Set Y) (U : Set (Word R)) (L : ℕ) (ε : ℝ) : Prop :=
  ∃ H : ℕ, 1 ≤ H ∧
    (∑ d ∈ Finset.Icc (-((k*H:ℕ):ℤ)) ((k*H:ℕ):ℤ), loss X B U L d) / H < ε

def Good (C U : Set (Word R)) (L : ℕ) (z : Grid k m R) (t : Vertex k m → ℤ) : Prop :=
  (∀ i, together (t i) z i ∈ C ∧ ∀ h, h ≠ i → together (t i) z h ∈ U) ∧
    ∀ i h, i ≠ h → (L:ℤ) ≤ |t i - t h|

theorem loss_nonneg (X : Model k R Y) (B : Set Y) (U : Set (Word R)) (L : ℕ) (d : ℤ) :
    0 ≤ loss X B U L d := by
  unfold loss
  split
  · exact zero_le_one
  · exact measureReal_nonneg

end StationaryWords.Words.Grids
