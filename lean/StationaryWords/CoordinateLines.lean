-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.LineLaw
public import StationaryWords.LineGeometry
public import StationaryWords.Layers
public import StationaryWords.Missed
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

/-- Theorem 3.2. Only the actual sampling law is assumed. -/
theorem crosslaw : claimCrosslaw := by
  apply crosslaw_of_moments
  intro k q μ hc b A hne hon hnot
  have hl := layer_condition hc A hne hnot
  obtain ⟨p, ν, rfl, _⟩ := hc
  exact lines_rigid p.hk p.hq A b hl hon

/-- Theorem 3.3 and its two consequences about lists and polynomial paths. -/
theorem missedpaths : claimMissedpaths := missedpaths_of_crosslaw crosslaw

theorem subexponential_lists : claimSubexponentialLists := missed_lists missedpaths

theorem polynomial_tests : claimPolynomialTests := polynomialTests_of_lists subexponential_lists

end StationaryWords.Fields
