-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical

namespace Markers

/-- Half the square root of the next base period. -/
def span (l : ℕ) := Nat.sqrt (period (l+1)) / 2

def starts (l : ℕ) (x : Base) : Prop :=
  x.2 = 0 ∧ x.1 (l+1) % span l = 0

def tick (l : ℕ) (p : State) : Bool := decide (starts l p.1)

def cuts (b : Schedule) (g : Waves) (i : ℕ) (p : State) : Word :=
  name b g (tick (b.l i)) p

def duration (b : Schedule) (s : Residues) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, height b (rotate^[m] s)

/-- All but the last base site have the same roofs on each return. -/
def length (b : Schedule) (i : ℕ) : ℕ :=
  duration b (fun _ => 0) (span (b.l i)-1) + 1

def gap (m : ℕ) (c : Word) (t : ℤ) : Prop :=
  ∃ d : ℕ, m ≤ d ∧ d ≤ m+1 ∧ c (t+d) = true ∧
    ∀ n : ℕ, 0 < n → n < d → c (t+n) = false

def spaced (m : ℕ) (c : Word) : Prop :=
  ∀ t : ℤ, (∃ n ≤ m, c (t+n) = true) ∧ (c t = true → gap m c t)

end Markers

end StationaryWords.Shift
