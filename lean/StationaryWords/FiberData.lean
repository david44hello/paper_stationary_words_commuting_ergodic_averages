-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ}

def hit (X : Model k R Y) (B : Set Y) (i : Fin k) (y : Y) (z : Word R) (n : ℕ) : ℝ :=
  if (X.T i)^[n] y ∈ B ∧ X.word ((X.T i)^[n] y) = shift n z then 1 else 0

def freq (X : Model k R Y) (B : Set Y) (i : Fin k) (y : Y) (z : Word R) (N : ℕ) :=
  (∑ n ∈ Finset.Icc 1 N, hit X B i y z n) / N

def levels (X : Model k R Y) (B : Set Y) (i : Fin k) (M : ℕ) (y : Y) : Set (Word R) :=
  {z | ∃ p : ℝ, 1 / (M:ℝ) ≤ p ∧ Tendsto (freq X B i y z) atTop (𝓝 p)}

def matchesAt (X : Model k R Y) (C : Set Y) (i : Fin k) (n : ℕ) : Set Y :=
  {y | y ∈ C ∧ (X.T i)^[n] y ∈ C ∧ X.word ((X.T i)^[n] y) = shift n (X.word y)}

def matchRate (X : Model k R Y) (C : Set Y) (i : Fin k) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, X.μ.real (matchesAt X C i n)) / N

def Convergent (X : Model k R Y) (C : Set Y) (i : Fin k) : Prop :=
  ∀ᵐ y ∂X.μ.restrict C, ∃ p, Tendsto (freq X C i y (X.word y)) atTop (𝓝 p)

end StationaryWords.Words.Grids
