-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ClassThreshold
public import StationaryWords.ClassShift
public import StationaryWords.ClassBound
public import StationaryWords.ClassNull
public import StationaryWords.ClassForecast
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

/-- Theorem 11.3. The agreement event for each weighted class precedes
the choice of the labels. Only the estimate on discarded classes
uses the conditional-mean formula on the base. -/
theorem positive_classes (hb : Words.Grids.IndicatorBirkhoff.{0}) (hB : BaseBirkhoff)
    (h1 : ConvergencePrinciple 1) (h2 : ConvergencePrinciple 2) :
    claimPositiveClasses := by
  intro r s hr _ ha B Y P f hf
  have hp := principle h1 h2 ha
  let A := refineBundle Y P
  let j : Fin r := ⟨0,hr⟩
  have := sigmaFinite_counting Y.X.μ A
  have ht := count_preserving A (first Y j) (Y.preserves (.inl j))
    (refinement_compatible Y P j)
  have hfin := good_finite _ ht Prod.snd measurable_snd (fun _ => rfl) (origin_finite Y.X.μ A)
  obtain ⟨hm,hd⟩ := rare_inter P
  exact family_bound hr hp hb hB Y P f hf hfin good_slide freq_upper_step
    (approximate_forecast B _ _ (measurable_rare P) hm hd) (null_bad P)

/-- Theorem 11.2. Equality of sites gives each stationary partition.
The assumption of positive upper frequency is separate for each slot. -/
theorem positive_returns (hb : Words.Grids.IndicatorBirkhoff.{0}) (hB : BaseBirkhoff)
    (h1 : ConvergencePrinciple 1) (h2 : ConvergencePrinciple 2) :
    claimPositiveReturns :=
  positive_returns_of_classes (positive_classes hb hB h1 h2) clock_partitions no_bad

end StationaryWords.Returns.Classes
