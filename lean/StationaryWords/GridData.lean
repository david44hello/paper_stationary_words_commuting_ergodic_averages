-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import StationaryWords.Aligned
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids

open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}

def gridLaw (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y) (B : Set Y)
    (t : Choices k m) : Measure (Grid k m R) :=
  (X.μ B)⁻¹ • (X.μ.restrict (event V B t)).map (aligned X V t)

def translated (ν : Measure (Grid k m R)) (N : ℕ) :=
  (N : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Icc 1 N, ν.map (together n)

/-- One coupling can contain all the aligned realizations in its
support. This formulation applies to both Theorems 6.1 and 6.3. -/
def Realizations (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y) (B : Set Y)
    (κ : Measure (Grid k m R)) : Prop :=
  ∀ t : Choices k m, ∀ᵐ y ∂X.μ.restrict (event V B t), aligned X V t y ∈ κ.support

theorem measurable_aligned {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}
    (h : Acts X V) (t : Choices k m) : Measurable (aligned X V t) :=
  Measurable.of_eval fun i => (measurable_shift _).comp
    (X.measurable_word.comp (h.1 (position t i)).measurable)

theorem measurable_event {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}
    (h : Acts X V) {B : Set Y} (hB : MeasurableSet B)
    (t : Choices k m) : MeasurableSet (event V B t) := by
  simp only [event,ofPred_forall]
  exact MeasurableSet.iInter fun i => (h.1 (position t i)).measurable hB

theorem continuous_together (d : ℤ) :
    Continuous (together d : Grid k m R → Grid k m R) :=
  continuous_pi fun i => continuous_pi fun n =>
    (continuous_apply (d+n)).comp (continuous_apply i)

theorem gridLaw_finite {X : Model k R Y} (V : (Fin k → ℤ) → Y → Y)
    {B : Set Y} (hb : 0 < X.μ B) (t : Choices k m) :
    IsFiniteMeasure (gridLaw X V B t) := by
  have := X.prob
  constructor
  rw [gridLaw,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hb.ne'))
    (measure_lt_top _ _)

end StationaryWords.Words.Grids
