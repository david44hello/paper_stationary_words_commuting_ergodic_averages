-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PolySupport
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open MeasureTheory

/-- The polynomial conclusions of Theorem 5.2. Square ergodicity controls
correlations of all centered cylinders, independently of the construction of ν. -/
theorem polynomial_cancellation {ν : Law} (hs : Stationary ν) (hw : WeakMixing ν)
    (h0 : (∫ a, sign (a 0) ∂(ν : Measure Word)) = 0) :
    (∀ a, Walks.Generic a ν → Walks.PolyCancellation a) ∧
    (∀ a, UniformGeneric a ν → UniformPoly {a}) ∧
    (UniqueInvariant ν → UniformPoly (K ν)) :=
  ⟨Poly.generic hs hw h0, Poly.uniform hs hw h0, Poly.support hs hw h0⟩

end StationaryWords.Shift
