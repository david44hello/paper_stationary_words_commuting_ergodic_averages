-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical

/-- Products of signs at a finite set of positions. -/
def walsh (E : Finset ℤ) (D : Word) : ℝ := ∏ j ∈ E, sign (D j)

def walshField (E : Finset ℤ) (D : Word) : Word :=
  fun j => decide (0 < walsh E (fun i => D (i+j)))

def WalshApprox : Prop :=
  ∀ (ρ : Measure Base) [IsProbabilityMeasure ρ] (F : State → Bool), Measurable F →
    ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (E : Fin d → Finset ℤ) (a : Fin d → Base → ℝ),
      (∀ i, Measurable (a i) ∧ ∃ C : ℝ, ∀ x, |a i x| ≤ C) ∧
      (∫ p, |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2| ∂ρ.prod (Walks.fair ℤ)) < ε

def Expanded (b : Schedule) (σ : Measure Residues) (F : State → Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (E : Fin d → Finset ℤ) (a : Fin d → Base → ℝ),
    (∀ i, (E i).Nonempty) ∧ (∀ i, Measurable (a i) ∧ ∃ C : ℝ, ∀ x, |a i x| ≤ C) ∧
    (∫ p, |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2| ∂law b σ) < ε

end StationaryWords.Shift
