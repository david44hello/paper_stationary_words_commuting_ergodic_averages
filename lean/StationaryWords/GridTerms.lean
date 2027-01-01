-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridData
public import StationaryWords.Companion
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}

/-- Starting set for the compact test. -/
def starts (X : Model k R Y) (B : Set Y) (C : Set (Word R)) : Set Y :=
  X.word ⁻¹' C ∩ B

/-- One return at a prescribed nonnegative lag. -/
def returns (X : Model k R Y) (A : Set Y) (C : Set (Word R)) (d : ℕ) : ℝ :=
  X.μ.real (X.word ⁻¹' (shift d ⁻¹' C) ∩ A)

def CountBound (X : Model k R Y) (B : Set Y) (m : ℕ) : Prop :=
  ∀ C : Set (Word R), IsCompact C → ∀ H : ℕ, 1 ≤ H →
    (X.μ.real (starts X B C))^(m^k) ≤
      ((m^k*(m^k-1) : ℕ):ℝ) *
        ((∑ d ∈ Finset.Icc 0 (k*H), returns X (starts X B C) C d) / H)

def estimate (X : Model k R Y) (A : Set Y) (f : C(Word R,ℝ)) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, ∫ y in A, f (shift n (X.word y)) ∂X.μ) / N

def AveragesTo (X : Model k R Y) (A : Set Y) (N : ℕ → ℕ) (γ : Measure (Word R)) : Prop :=
  ∀ f : C(Word R,ℝ), Tendsto (fun j => estimate X A f (N j))
    atTop (𝓝 (X.μ.real A * ∫ z, f z ∂γ))

theorem starts_measurable (X : Model k R Y) {B : Set Y} {C : Set (Word R)}
    (hb : MeasurableSet B) (hc : IsCompact C) : MeasurableSet (starts X B C) :=
  (X.measurable_word hc.measurableSet).inter hb

end StationaryWords.Words.Grids
