-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical

/-- Use the r-th name on the interval with endpoints
⌊r N / d⌋ and ⌊(r+1) N / d⌋, open on the left. -/
def pieceIndex {d : ℕ} (hd : 0 < d) (N n : ℕ) : Fin d :=
  ⟨((n*d-1)/N) % d, Nat.mod_lt _ hd⟩

def PieceMatches (j A : ℕ) (δ : ℝ) (xs : List Word)
    {M : ℕ} (v : Fin M → Bool) : Prop :=
  ∀ (d : ℕ) (hd : 0 < d), d ≤ j → ∀ z : Fin d → Word, (∀ i, z i ∈ xs) →
    ∃ B : ℕ, 2^j*A ≤ B ∧ B ≤ M ∧ ∀ w : Word, (fun i : Fin M => w (1+i.val)) = v →
      (((Finset.Icc 1 B).filter fun n : ℕ => w n ≠ z (pieceIndex hd B n) n).card : ℝ)
        ≤ (2/2^j + 10*δ)*B

def wrong (x y : Word) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n : ℕ => x n ≠ y n).card

def readable (xs : List Word) (j A M : ℕ) (δ : ℝ) (z : Word) : Prop :=
  ∃ x ∈ xs, ∀ N : ℕ, 2^j*A ≤ N → N ≤ M →
    (wrong z x N : ℝ) ≤ (3*δ + 1/2^j)*N

def pieceError {d : ℕ} (hd : 0 < d) (a : Word) (z : Fin d → Word) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter fun n : ℕ => a n ≠ z (pieceIndex hd N n) n).card : ℝ) / N

def fits (ν : Law) (a : Word) : Prop :=
  ∃ G : Set Word, MeasurableSet G ∧ (∀ᵐ z ∂(ν : Measure Word), z ∈ G) ∧
    ∀ (d : ℕ) (hd : 0 < d) (z : Fin d → Word), (∀ i, z i ∈ G) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => pieceError hd a z (φ j)) atTop (𝓝 0)

namespace Lists

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

def values (θ : ProbabilityMeasure X) : C(X,ℝ) → ℝ :=
  fun f => ∫ x, f x ∂(θ : Measure X)

def uniformAverages (E : Set (ProbabilityMeasure X)) : Set (ProbabilityMeasure X) :=
  {ρ | ∃ (d : ℕ) (_ : 0 < d) (θ : Fin d → ProbabilityMeasure X), (∀ i, θ i ∈ E) ∧
    ∀ f : C(X,ℝ), values ρ f = (d:ℝ)⁻¹ * ∑ i, values (θ i) f}

variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def joinings (ν : Law) (R : Y → Y) (μ : ProbabilityMeasure Y) :=
  {θ | Joining ν R μ θ}

def ergodicJoinings (ν : Law) (R : Y → Y) (μ : ProbabilityMeasure Y) :=
  {θ | Joining ν R μ θ ∧ Ergodic (joint R) (θ : Measure (Word × Y))}

end Lists

end StationaryWords.Shift
