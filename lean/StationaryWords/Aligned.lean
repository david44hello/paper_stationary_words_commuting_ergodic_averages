-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

universe u
variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}

def Acts (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y) : Prop :=
  (∀ t, MeasurePreserving (V t) X.μ X.μ) ∧
    V 0 = id ∧ (∀ t u, V (t+u) = V t ∘ V u) ∧
    ∀ i n, V (Pi.single i n) = power (X.T i) n

abbrev Choices (k m : ℕ) := Fin k → Fin m → ℤ

def position (t : Choices k m) (i : Vertex k m) : Fin k → ℤ := fun a => t a (i a)
def total (t : Choices k m) (i : Vertex k m) : ℤ := ∑ a, position t i a

def aligned (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y) (t : Choices k m) (y : Y) :
    Grid k m R := fun i => shift (-total t i) (X.word (V (position t i) y))

def event (V : (Fin k → ℤ) → Y → Y) (B : Set Y) (t : Choices k m) : Set Y :=
  {y | ∀ i, V (position t i) y ∈ B}

abbrev Draw (k m H : ℕ) := Fin k → Fin m → Fin H

def draw {H : ℕ} (v : Draw k m H) : Choices k m := fun i j => ((v i j).val : ℤ)

end StationaryWords.Words.Grids
