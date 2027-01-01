-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import StationaryWords.FiberData
public import StationaryWords.Aligned
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids

open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}

def cross (X : Model k R Y) (C : Set Y) (i : Fin k) (s t : ℕ) : Set Y :=
  {y | (X.T i)^[s] y ∈ C ∧ (X.T i)^[t] y ∈ C ∧
    shift (-(s:ℤ)) (X.word ((X.T i)^[s] y)) = shift (-(t:ℤ)) (X.word ((X.T i)^[t] y))}

def square (X : Model k R Y) (C : Set Y) (i : Fin k) (H : ℕ) : ℝ :=
  (∑ s : Fin H, ∑ t : Fin H, X.μ.real (cross X C i s t)) / (H:ℝ)^2

def collision (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y) (C : Set Y)
    (a b : Vertex k m) (v : Draw k m H) : Set Y :=
  {y | V (position (draw v) a) y ∈ C ∧ V (position (draw v) b) y ∈ C ∧
    aligned X V (draw v) y a = aligned X V (draw v) y b}

end StationaryWords.Words.Grids
