-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
@[expose] public section

noncomputable section
namespace StationaryWords.Walks
open Set MeasureTheory Filter Topology

open scoped Classical

namespace Scenery

abbrev Sample := Increments ℤ × Name

def skew (x : Sample) : Sample :=
  (shift x.1,fun i => x.2 (i + x.1 0))

def mono (r : ℕ) (A : List ℕ) (x : Name) : ℝ :=
  sign (x r) * (A.map fun a : ℕ => sign (x a)).prod

def pairs (r : ℕ) (A : List ℕ) (j k : ℕ) : List ℕ :=
  (A.map (j+·)) ++ ((r::A).map (k+·))

def overlap (μ : WalkLaw) (r : ℕ) (A : List ℕ) : ℝ :=
  μ.real {c | ∃ a ∈ A, position c r = position c a}

def spread (μ : WalkLaw) : Prop :=
  ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∀ L : ℕ,
    ∃ t : Finset ℕ, L ≤ t.card ∧
      ∀ j ∈ t, ∀ k ∈ t, j ≠ k → ∀ r ≤ m, ∀ s ≤ m,
        μ.real {c | position c (j+r) = position c (k+s)} < δ

def small (μ : WalkLaw) : Prop :=
  ∀ u : ℕ, Tendsto (fun N : ℕ => (N:ℝ)⁻¹ *
    ∑ n ∈ Finset.range N, μ.real {c | position c n = position c u}) atTop (𝓝 0)

end Scenery

end StationaryWords.Walks
