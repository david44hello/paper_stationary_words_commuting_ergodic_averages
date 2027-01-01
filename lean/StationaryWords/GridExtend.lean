-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridTerms
public import StationaryWords.WordsEmpirical
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}
    {X : Model k R Y} {B : Set Y} {γ : Measure (Word R)}

theorem extend_bound (μ ν : Measure (Word R)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : ℕ} (hr : r ≠ 0) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (h : ∀ C, IsCompact C → (μ.real C)^r ≤ K.toReal * ν.real C) :
    ∀ C, MeasurableSet C → μ C ^ r ≤ K * ν C := by
  intro C hc
  rw [hc.measure_eq_iSup_isCompact μ]
  simp only [ENNReal.iSup_pow_of_ne_zero hr]
  refine iSup_le fun A => iSup_le fun ha => iSup_le fun hk =>
    le_trans ?_ (mul_le_mul_right (measure_mono ha) K)
  apply (ENNReal.toReal_le_toReal (ENNReal.pow_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top hK (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul]
  exact h A hk

theorem starts_real (X : Model k R Y) (B : Set Y)
    {C : Set (Word R)} (hc : IsCompact C) :
    (X.imageLaw B).real C = X.μ.real (starts X B C) := by
  simp only [Measure.real,Model.imageLaw,Measure.map_apply X.measurable_word hc.measurableSet,
    Measure.restrict_apply (X.measurable_word hc.measurableSet), starts]

theorem bounded_ac {μ ν : Measure (Word R)} {K : ℝ≥0∞} {r : ℕ}
    (h : ∀ C, MeasurableSet C → μ C ^ r ≤ K * ν C) : μ ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro C hc he
  have h₀ := h C hc
  rw [he,mul_zero] at h₀
  by_contra hn
  exact pow_ne_zero r hn (le_bot_iff.mp h₀)

/-- On points generic for the target law the factor for the size of
the starting set cancels, saving one power on the left. -/
theorem image_conclusions (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hB : MeasurableSet B) (hγ : Stationary (shift 1) γ)
    (hall : ∀ C, IsCompact C →
      (X.μ.real (starts X B C))^(m^k) ≤ ((k * m^k * (m^k - 1) : ℕ):ℝ) *
        X.μ.real B * γ.real C)
    (hgen : X.genericOn B γ → ∀ C, IsCompact C →
      (X.μ.real (starts X B C))^(m^k) ≤ ((k * m^k * (m^k - 1) : ℕ):ℝ) *
        X.μ.real (starts X B C) * γ.real C) :
    ImageBounds X B γ (m^k) (k * m^k * (m^k - 1)) ∧ X.imageLaw B ≪ γ ∧
    (∀ᵐ y ∂X.μ.restrict B, HasEmpiricalLimit (X.word y) ∧ Converges (X.product y)) ∧
    (Ergodic (shift 1) γ → X.genericOn B γ) := by
  have := X.prob
  have := hγ.1
  have : IsFiniteMeasure (X.imageLaw B) := by unfold Model.imageLaw; infer_instance
  let K := k * m^k * (m^k - 1)
  have hr : 2 ≤ m^k := hm.trans (by simpa using
    (Nat.pow_le_pow_right (by omega : 0 < m) hk))
  have h₁ : ∀ C, MeasurableSet C → X.imageLaw B C ^ (m^k) ≤
      (K:ℝ≥0∞) * X.μ B * γ C := by
    apply extend_bound _ _ (by omega) _ (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    intro C hc
    rw [starts_real X B hc, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact hall C hc
  have hac := bounded_ac h₁
  obtain ⟨he,hg⟩ := empirical_of_ac X B γ hB hγ hac
  refine ⟨⟨h₁,fun h => ?_⟩,hac,he,hg⟩
  apply extend_bound _ _ (by omega) (K : ℝ≥0∞) (ENNReal.natCast_ne_top K)
  intro C hc
  rw [starts_real X B hc, ENNReal.toReal_natCast]
  by_cases hz : X.μ.real (starts X B C) = 0
  · rw [hz, zero_pow (by omega : m^k-1 ≠ 0)]
    positivity
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ m^k),mul_right_comm]
  exact hgen (h.elim hg id) C hc

end StationaryWords.Words.Grids
