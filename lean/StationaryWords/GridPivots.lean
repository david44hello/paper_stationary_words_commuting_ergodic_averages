-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridRealize
public import StationaryWords.PivotSelect
public import StationaryWords.PivotRate
public import StationaryWords.PivotCompact
public import StationaryWords.PivotSets
public import StationaryWords.BoundedBirkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

/-- Theorem 6.3. Approximate the two conull sets from within, leaving
a fixed probability budget for the finitely many ordered pairs. The
selected grids need only approach these compact targets. -/
theorem pivots (hfk : Recurrence.{u}) : claimPivots.{u} := by
  intro Y _ k R X B γ γ' N f δ hk h h' ho m hm
  obtain ⟨V,hV⟩ := acts_exists X
  obtain ⟨κ,hc,hr⟩ := realize_all hfk hk hm hV h
  obtain ⟨C,hC,hgood,hpos⟩ := positive_compact ho
  have := Companion.limit_probability X B N 1 γ h
  have := Companion.limit_probability X B N (-1) γ' h'
  refine ⟨κ,hc,?_⟩
  intro G H hG hH hg hh A ha
  let p := X.μ.real (starts X B C) ^ (m^k)
  let r : ℝ := (pairs k m).card
  have hp : 0 < p := pow_pos hpos _
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have he : 0 < p / (r+1) := by positivity
  obtain ⟨K,hsub,hK,hsmall⟩ := compact_both hG hH hg hh k he
  apply pivot_compact hC hK hsub hgood ha
  intro U hu hs L
  refine choose_grid hV h.1 hu hr hm hC ?_ (cheap_of_both hk h h' hK hu hs L hsmall)
  change r * (p/(r+1)) < p
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

/-- Theorem 6.4, including the coordinate criterion. -/
theorem gridrank (hfk : Recurrence.{u}) : claimGridrank.{u} :=
  gridrank_from_pivots (pivots hfk)

end StationaryWords.Words.Grids
