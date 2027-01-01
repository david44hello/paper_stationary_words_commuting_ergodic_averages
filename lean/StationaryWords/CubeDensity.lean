-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma real_rpow_prod_bound {t v : ℝ} {r K : ℕ} (hr : 3 ≤ r)
    (ht : 0 < t) (hv : 0 ≤ v)
    (h : (t * v) ^ (r - 1) ≤ (K : ℝ) * v) :
    t ^ (((r : ℝ) - 1) / ((r : ℝ) - 2)) * v ≤ max 1 (K : ℝ) := by
  by_cases hv0 : v = 0
  · subst hv0
    simp only [mul_zero]
    exact le_max_of_le_left zero_le_one
  · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have hr2_nat : 1 ≤ r - 2 := by omega
    have hr2_pos : (0 : ℝ) < (r : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      linarith
    have hr1_eq : r - 1 = (r - 2) + 1 := by omega
    have hv_pow : v ^ (r - 2) * v = v ^ (r - 1) := by
      rw [hr1_eq, pow_succ]
    have h1 : t ^ (r - 1) * v ^ (r - 2) * v ≤ (K : ℝ) * v := by
      calc t ^ (r - 1) * v ^ (r - 2) * v
          = t ^ (r - 1) * (v ^ (r - 2) * v) := by ring
        _ = t ^ (r - 1) * v ^ (r - 1) := by rw [hv_pow]
        _ = (t * v) ^ (r - 1) := (mul_pow t v (r - 1)).symm
        _ ≤ (K : ℝ) * v := h
    have h2 : t ^ (r - 1) * v ^ (r - 2) ≤ (K : ℝ) :=
      le_of_mul_le_mul_right h1 hv_pos
    let p : ℝ := ((r : ℝ) - 1) / ((r : ℝ) - 2)
    let x : ℝ := t ^ p * v
    have hx_nonneg : 0 ≤ x := mul_nonneg (Real.rpow_nonneg ht.le p) hv
    have hr2_cast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hxp : x ^ (r - 2) = t ^ (r - 1) * v ^ (r - 2) := by
      dsimp [x]
      rw [mul_pow, ← Real.rpow_mul_natCast ht.le, hr2_cast]
      have hp_mul : p * ((r : ℝ) - 2) = (r : ℝ) - 1 :=
        div_mul_cancel₀ ((r : ℝ) - 1) (ne_of_gt hr2_pos)
      rw [hp_mul, ← hr1_cast, Real.rpow_natCast]
    have hxp_le : x ^ (r - 2) ≤ (K : ℝ) := hxp ▸ h2
    have hxp_max : x ^ (r - 2) ≤ (max 1 (K : ℝ)) ^ (r - 2) := by
      calc x ^ (r - 2) ≤ (K : ℝ) := hxp_le
        _ ≤ max 1 (K : ℝ) := le_max_right 1 (K : ℝ)
        _ = (max 1 (K : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (max 1 (K : ℝ)) ^ (r - 2) :=
          pow_le_pow_right₀ (le_max_left 1 (K : ℝ)) hr2_nat
    by_contra hlt
    push_neg at hlt
    have hmax_nonneg : 0 ≤ max 1 (K : ℝ) := le_trans zero_le_one (le_max_left 1 (K : ℝ))
    have hpow_lt : (max 1 (K : ℝ)) ^ (r - 2) < x ^ (r - 2) :=
      pow_lt_pow_left₀ hlt hmax_nonneg (by omega : r - 2 ≠ 0)
    linarith

theorem weak_lp_of_bound {Z : Type*} [MeasurableSpace Z]
    (ρ ν : Measure Z) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (ha : ρ ≪ ν)
    (r K : ℕ) (hr : 3 ≤ r)
    (hb : ∀ C, MeasurableSet C → ρ C ^ (r - 1) ≤ (K : ℝ≥0∞) * ν C) :
    WeakLpDensity ρ ν (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
  refine ⟨ENNReal.ofReal (max 1 (K : ℝ)), ENNReal.ofReal_lt_top, ?_⟩
  intro t ht
  let C : Set Z := {z | ENNReal.ofReal t < ρ.rnDeriv ν z}
  have hC_meas : MeasurableSet C :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv ρ ν)
  have hρ_eq : ν.withDensity (ρ.rnDeriv ν) = ρ :=
    Measure.withDensity_rnDeriv_eq ρ ν ha
  have h_lower : ENNReal.ofReal t * ν C ≤ ρ C := by
    calc ENNReal.ofReal t * ν C
        = ∫⁻ _ in C, ENNReal.ofReal t ∂ν := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in C, ρ.rnDeriv ν z ∂ν := by
          apply setLIntegral_mono' hC_meas
          intro z hz
          exact le_of_lt hz
      _ = (ν.withDensity (ρ.rnDeriv ν)) C :=
          (withDensity_apply (ρ.rnDeriv ν) hC_meas).symm
      _ = ρ C := by rw [hρ_eq]
  have h_bound : (ENNReal.ofReal t * ν C) ^ (r - 1) ≤ (K : ℝ≥0∞) * ν C :=
    le_trans (pow_le_pow_left' h_lower (r - 1)) (hb C hC_meas)
  have hνC_ne_top : ν C ≠ ⊤ := measure_ne_top ν C
  have h_lhs_ne_top : (ENNReal.ofReal t * ν C) ^ (r - 1) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hνC_ne_top)
  have h_rhs_ne_top : (K : ℝ≥0∞) * ν C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) hνC_ne_top
  have h_toReal := (ENNReal.toReal_le_toReal h_lhs_ne_top h_rhs_ne_top).mpr h_bound
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
      ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_toReal
  have h_real := real_rpow_prod_bound hr ht ENNReal.toReal_nonneg h_toReal
  let p : ℝ := ((r : ℝ) - 1) / ((r : ℝ) - 2)
  calc ENNReal.ofReal t ^ p * ν C
      = ENNReal.ofReal (t ^ p) * ENNReal.ofReal (ν C).toReal := by
        rw [← ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_toReal hνC_ne_top]
    _ = ENNReal.ofReal (t ^ p * (ν C).toReal) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le p)]
    _ ≤ ENNReal.ofReal (max 1 (K : ℝ)) :=
        ENNReal.ofReal_le_ofReal h_real

end StationaryWords.Words.Grids
