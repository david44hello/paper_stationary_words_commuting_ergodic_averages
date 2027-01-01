-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

theorem diagonal_limit {R : Y → Y} {ρ : ProbabilityMeasure (Word × Word × Y)}
    (hinv : MeasurePreserving (Prod.map S (joint R)) ρ ρ)
    (hone : (∫ p, productSign (p.1, p.2.1) ∂(ρ : Measure (Word × Word × Y))) = 1) :
    ∀ᵐ p ∂(ρ : Measure (Word × Word × Y)), p.1 = p.2.1 := by
  let μ : Measure (Word × Word × Y) := ρ
  let f : Word × Word × Y → ℝ := fun p => productSign (p.1, p.2.1)
  change (∫ p, f p ∂μ) = 1 at hone
  have hf : Integrable f μ := by
    by_contra h
    rw [integral_undef h] at hone
    exact zero_ne_one hone
  have hdiff : Integrable (fun p => (1 : ℝ) - f p) μ :=
    (integrable_const (1 : ℝ)).sub hf
  have hnonneg : 0 ≤ (fun p => (1 : ℝ) - f p) := by
    intro p
    change (0 : ℝ) ≤ 1 - sign (p.1 0) * sign (p.2.1 0)
    cases h₁ : p.1 0 <;> cases h₂ : p.2.1 0 <;> norm_num [sign]
  have hvanish : (fun p => (1 : ℝ) - f p) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg hnonneg hdiff).mp
    rw [integral_sub (integrable_const (1 : ℝ)) hf, hone]
    simp
  have hzero : ∀ᵐ p ∂μ, p.1 0 = p.2.1 0 := by
    filter_upwards [hvanish] with p hp
    change (1 : ℝ) - sign (p.1 0) * sign (p.2.1 0) = 0 at hp
    cases h₁ : p.1 0 <;> cases h₂ : p.2.1 0 <;>
      first | rfl | norm_num [h₁, h₂, sign] at hp
  let bad (j : ℤ) : Set (Word × Word × Y) := {p | ¬ p.1 j = p.2.1 j}
  have hbad (j : ℤ) : MeasurableSet (bad j) := by
    have h₁ : Continuous (fun p : Word × Word × Y => p.1 j) :=
      (continuous_apply j).comp continuous_fst
    have h₂ : Continuous (fun p : Word × Word × Y => p.2.1 j) :=
      (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    exact (isClosed_eq h₁ h₂).measurableSet.compl
  have hmap : μ.map (Prod.map S (joint R)) = μ := hinv.map_eq
  have hstep (j : ℤ) : μ (bad (j + 1)) = μ (bad j) := by
    have hpre : bad (j + 1) = (Prod.map S (joint R)) ⁻¹' bad j := by
      apply Set.ext
      intro p
      change (¬ p.1 (j + 1) = p.2.1 (j + 1)) ↔
        (¬ S p.1 j = S p.2.1 j)
      rw [S_apply, S_apply, add_comm j 1]
    rw [hpre, ← Measure.map_apply hinv.measurable (hbad j), hmap]
  have hall (j : ℤ) : ∀ᵐ p ∂μ, p.1 j = p.2.1 j := by
    rw [ae_iff]
    change μ (bad j) = 0
    induction j using Int.induction_on with
    | zero => exact ae_iff.mp hzero
    | succ n ih => exact (hstep (n : ℤ)).trans ih
    | pred n ih =>
      rw [← hstep (-(n : ℤ) - 1), sub_add_cancel]
      exact ih
  filter_upwards [ae_all_iff.mpr hall] with p hp
  exact funext hp

end StationaryWords.Shift
