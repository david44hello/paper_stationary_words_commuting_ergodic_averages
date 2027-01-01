-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.SelfPaths
open Set MeasureTheory Filter Topology
open scoped Classical unitInterval

/-! Greedy approximation on the d equal subintervals of the unit interval.
The next slope points towards the target at the right mesh point. -/

variable {d j : ℕ} {f : I → ℝ}

def level (f : I → ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => level f d j +
      sign (decide (level f d j ≤ f (stamp (j+1) d))) / (d:ℝ)

def slope (f : I → ℝ) (d j : ℕ) : Bool :=
  decide (level f d j ≤ f (stamp (j+1) d))

theorem level_step (f : I → ℝ) (d j : ℕ) :
    level f d (j+1) = level f d j + sign (slope f d j) / (d:ℝ) := by
  rw [level, slope]

theorem stamp_val (hj : j ≤ d) : (stamp j d : ℝ) = (j:ℝ) / d := by
  simp only [stamp, min_eq_left hj]

private theorem stamp_step (hj : j < d) :
    dist (stamp (j+1) d) (stamp j d) = 1 / (d:ℝ) := by
  change dist (stamp (j+1) d : ℝ) (stamp j d : ℝ) = _
  rw [Real.dist_eq, stamp_val hj, stamp_val hj.le, Nat.cast_succ,
    ← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]

theorem lip_bound (hf : LipschitzWith 1 f) (s t : I) :
    |f s - f t| ≤ dist s t := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul s t

theorem level_close (hzero : f 0 = 0) (hf : LipschitzWith 1 f) (d j : ℕ) (hj : j ≤ d) :
    |level f d j - f (stamp j d)| ≤ 1 / (d:ℝ) := by
  induction j with
  | zero =>
    have h : stamp 0 d = 0 := by
      ext
      simp [stamp]
    rw [level, h, hzero, sub_zero, abs_zero]
    positivity
  | succ j ih =>
    have h₁ := abs_le.mp (ih (by omega))
    have h₂ := lip_bound hf (stamp (j+1) d) (stamp j d)
    rw [stamp_step hj, abs_le] at h₂
    rw [level_step, slope, sign, abs_le]
    simp only [decide_eq_true_eq]
    split
    · constructor <;> linarith
    · rw [neg_div]
      constructor <;> linarith

/-- Left mesh endpoint at t. The index d itself is used at t = 1. -/
theorem mesh_point (hd : 0 < d) (t : I) :
    ∃ j ≤ d, (j:ℝ) / d ≤ (t:ℝ) ∧ dist t (stamp j d) ≤ 1 / (d:ℝ) := by
  let j := ⌊(t:ℝ) * d⌋₊
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ : (j:ℝ) ≤ (t:ℝ) * d := Nat.floor_le (mul_nonneg t.property.1 hd'.le)
  have h₂ : (t:ℝ) * d < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have hj : j ≤ d := by
    have h : (j:ℝ) ≤ d := h₁.trans (mul_le_of_le_one_left hd'.le t.property.2)
    exact_mod_cast h
  have hle := (div_le_iff₀ hd').mpr h₁
  refine ⟨j,hj,hle,?_⟩
  change dist (t:ℝ) (stamp j d : ℝ) ≤ _
  rw [Real.dist_eq, stamp_val hj, abs_of_nonneg (sub_nonneg.mpr hle)]
  field_simp
  linarith

end StationaryWords.Shift.SelfPaths
