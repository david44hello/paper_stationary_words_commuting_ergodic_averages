-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Geometry
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

open scoped Classical

def slice (A : Sites k) (c : ℤ) := A.filter fun t => layer t = c

/-- Each occupied layer has at least k sites. At equality it consists of
one allowed corner. The finite configuration occupies at least two layers. -/
def LayerCondition (q : ℕ) (A : Sites k) : Prop :=
  (∃ t ∈ A, ∃ s ∈ A, layer t ≠ layer s) ∧
  ∀ t ∈ A, k ≤ (slice A (layer t)).card ∧
    ((slice A (layer t)).card = k → IsCorner q (slice A (layer t)))

/-- Every site in the set belongs to an allowed corner contained in the set. -/
def Whole (q : ℕ) (u : Site k) (A : Sites k) : Prop :=
  ∀ t ∈ A, ∃ n : Steps q, t ∈ corner u n.val ∧ corner u n.val ⊆ A

def LineMoments (q : ℕ) (μ : Law k) (b : Lines k) : Prop :=
  ∀ A : Sites k, A.Nonempty → (∀ t ∈ A, OnLines b t) → (∫ y, X A y ∂μ) ≠ 0 →
    ∃ u, Concurrent b u ∧ Whole q u A

end StationaryWords.Fields
