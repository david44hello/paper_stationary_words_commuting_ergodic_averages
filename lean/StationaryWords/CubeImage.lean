-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridFibers
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ} {X : Model k R Y}
    {B : Set Y} {γ : Measure (Word R)}

/-- Identify an arbitrary integrated subsequential limit by testing the
genericity hypothesis on the entire starting set. -/
theorem integrated_of_generic [IsProbabilityMeasure γ] (hB : MeasurableSet B)
    (hb : 0 < X.μ B) (hg : X.genericOn B γ) : Integrated X B γ := by
  have := X.prob
  obtain ⟨σ,N,hi⟩ := (integratedLimits X B hB hb).1
  have := Companion.limit_probability X B N 1 σ hi
  have hpos : 0 < X.μ.real B := ENNReal.toReal_pos hb.ne' (measure_ne_top _ _)
  have heq (f : C(Word R, ℝ)) : (∫ z, f z ∂σ) = ∫ z, f z ∂γ :=
    mul_left_cancel₀ hpos.ne' (tendsto_nhds_unique (estimates_integrated hi f)
      (estimates_generic hi.2.2.1 hg (Subset.refl B) f))
  have he : σ = γ := le_antisymm (grid_order (fun f _ => (heq f).le))
    (grid_order (fun f _ => (heq f).ge))
  exact he ▸ (show Integrated X B σ from ⟨N,hi⟩)

/-- The two constants also hold for a null set of starting points. -/
theorem generic_bounds (hfk : Recurrence.{u}) (hbirk : IndicatorBirkhoff.{u})
    [IsProbabilityMeasure γ] (hk : 1 ≤ k) (hB : MeasurableSet B)
    (hg : X.genericOn B γ) (hf : ForcesRepeat k 2 γ) :
    let r := 2 ^ k
    (∀ C, MeasurableSet C → X.imageLaw B C ^ (r-1) ≤
      ((k * r * (r - 1) : ℕ) : ℝ≥0∞) * γ C) ∧
    (∀ C, MeasurableSet C → X.imageLaw B C ^ (r-1) ≤ (r.choose 2 : ℝ≥0∞) * γ C) ∧
    X.imageLaw B ≪ γ := by
  rcases (show 0 ≤ X.μ B from bot_le).eq_or_lt with hn|hp
  · have he : X.imageLaw B = 0 := by
      rw [Model.imageLaw, Measure.restrict_eq_zero.mpr hn.symm,Measure.map_zero]
    have hr : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hne : 2^k-1 ≠ 0 := by omega
    simp [he,zero_pow hne]
  have hi := integrated_of_generic hB hp hg
  have h := intlaw hfk X B γ hk le_rfl hi hf
  exact ⟨h.1.2 (Or.inr hg),
    (gridfibers hfk hbirk X B γ hk le_rfl hi hf).2.2.2 (Or.inr hg),h.2.1⟩

end StationaryWords.Words.Grids
