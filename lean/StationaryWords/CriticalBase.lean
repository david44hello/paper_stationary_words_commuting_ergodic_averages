-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! The base of the walk from Lemma 4.1. The period is definitionally
`Walks.period 2`. Index zero is reserved for the constant initial height. -/

def period (j : ℕ) : ℕ := Walks.period 2 j

theorem odometer_period_pos (j : ℕ) : 0 < period j := by
  unfold period Walks.period
  positivity

theorem exponent_bound (j : ℕ) : 4 * j + 8 ≤ (2:ℕ) ^ (2 ^ (j+4) : ℕ) := by
  have h := Nat.lt_two_pow_self (n := j)
  have h' := Nat.lt_two_pow_self (n := 2 ^ (j+4))
  rw [pow_add, show (2:ℕ)^4 = 16 by decide] at h' ⊢
  omega

theorem period_lower_bound (j : ℕ) : 2 ^ (2 * j + 3) ≤ period j := by
  apply Nat.pow_le_pow_right (by decide)
  have := exponent_bound j
  omega

theorem period_gt_one (j : ℕ) : 1 < period j := by
  have h : 2^1 ≤ period j :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (period_lower_bound j)
  omega

theorem period_growth (j : ℕ) : period j ≤ Nat.sqrt (period (j+1)) := by
  apply Nat.le_sqrt.mpr
  rw [← sq]
  unfold period Walks.period
  rw [← pow_mul, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (show j+4 < j+1+4 by omega)))

theorem period_square (j : ℕ) : period j * period j ≤ period (j+1) :=
  Nat.le_sqrt.mp (period_growth j)

/-- A residue sequence. The predicate `coherent` fixes index 0 and imposes compatibility. -/
abbrev Residues := ℕ → ℕ

def coherent (s : Residues) : Prop :=
  s 0 = 0 ∧ ∀ j : ℕ, 1 ≤ j → s j < period j ∧ s (j+1) % period j = s j

def Odometer (σ : Measure Residues) : Prop :=
  IsProbabilityMeasure σ ∧ (∀ᵐ s ∂σ, coherent s) ∧
  ∀ j : ℕ, 1 ≤ j → ∀ t < period j, σ {s | s j = t} = (period j : ℝ≥0∞)⁻¹

def rotate (s : Residues) : Residues := fun j =>
  if j = 0 then 0 else (s j + 1) % period j

/-- At a fixed positive coordinate, rotation really is cyclic addition. -/
theorem coherent.rotate_iterate {s : Residues} (hs : coherent s)
    {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    rotate^[n] s j = (s j + n) % period j := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt (hs.2 j hj).1]
  | succ n ih =>
    rw [Function.iterate_succ_apply', rotate, ite_eq_right (by omega : j ≠ 0),
      ih, Nat.mod_add_mod, Nat.add_assoc]

def back (s : Residues) : Residues := fun j =>
  if j = 0 then 0 else (s j + period j - 1) % period j

/-- Wave heights by scale and position. `usable` counts edges on which earlier waves are still. -/
abbrev Waves := ℕ → ℕ → ℕ

def increment (g : Waves) (j t : ℕ) : ℤ :=
  (g j ((t+1) % period j) : ℤ) - g j (t % period j)

def usable (g : Waves) (j start stop : ℕ) : ℕ :=
  ((Finset.Ico start stop).filter fun t =>
    ∀ r ∈ Finset.Ico 1 j, increment g r t = 0).card

/-- On either half of the cycle use the first available edges to ramp by
one unit at a time, stopping after the full amplitude has been traversed. -/
def Ramps (g : Waves) : Prop :=
  ∀ j, 1 ≤ j → ∀ t < period j, g j t =
    if t < period j / 2 then 2 ^ (j-1) - usable g j 0 t
    else min (2 ^ (j-1)) (usable g j (period j / 2) t)

def jump (g : Waves) (s : Residues) : ℤ :=
  ∑' j : ℕ, if j = 0 then 0 else increment g j (s j)

theorem nested_periods {r j : ℕ} (hrj : r ≤ j) : period r ∣ period j := by
  apply pow_dvd_pow
  gcongr

theorem reduce_residue {s : Residues} (h : coherent s) {r j : ℕ} (hr : 1 ≤ r)
    (hrj : r ≤ j) : s j % period r = s r := by
  induction j, hrj using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (h.2 _ hr).1
  | succ j hj ih =>
    rw [← Nat.mod_mod_of_dvd (s (j+1)) (nested_periods hj), (h.2 j (hr.trans hj)).2, ih]

theorem reduce_increment (g : Waves) {s : Residues} (h : coherent s) {r j : ℕ} (hr : 1 ≤ r)
    (hrj : r ≤ j) : increment g r (s j) = increment g r (s r) := by
  unfold increment
  rw [Nat.add_mod (s j), Nat.add_mod (s r) 1, reduce_residue h hr hrj,
    Nat.mod_eq_of_lt (h.2 _ hr).1]

private def form (g : Waves) (j t : ℕ) : ℕ :=
  if t < period j / 2 then 2 ^ (j-1) - usable g j 0 t
  else min (2 ^ (j-1)) (usable g j (period j / 2) t)

private def waves (j : ℕ) : ℕ → ℕ :=
  form (fun r => if _h : r < j then waves r else fun _ => 0) j
termination_by j

private theorem ramps : Ramps waves := by
  intro j _ t _
  have hu (a : ℕ) :
      usable (fun r => if r < j then waves r else fun _ => 0) j a t = usable waves j a t := by
    unfold usable
    congr 1
    ext x
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    simp only [increment, ite_eq_left (Finset.mem_Ico.mp hr).2]
  change waves j t = form waves j t
  conv => lhs; rw [waves]
  simp only [form, dite_eq_ite, hu]

theorem exists_ramps : ∃ g, Ramps g := ⟨waves, ramps⟩

/-- The periodic approximation uses the first j ramps. -/
def totalHeight (g : Waves) (j t : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 j, (g r (t % period r) : ℤ)

def displacement (g : Waves) (s : Residues) (N : ℕ) : ℤ :=
  ∑ t ∈ Finset.range N, jump g (rotate^[t] s)

def hitRamp (g : Waves) (r M : ℕ) : Set Residues :=
  {s | ∃ t < M, increment g r (s r + t) ≠ 0}

def fullVisits (g : Waves) (j : ℕ) (z : ℤ) : ℕ :=
  ((Finset.range (period j)).filter fun t => totalHeight g j t = z).card

def regularPeriod (g : Waves) (j : ℕ) : Prop :=
  ∀ z : ℤ, (fullVisits g j z : ℝ) ≤ 2 * (period j : ℝ) / (2:ℝ)^j

theorem shift_add_mod (g : Waves) (j t : ℕ) :
    increment g j (t % period j) = increment g j t := by
  simp [increment, Nat.mod_add_mod]

theorem totalHeight_step (g : Waves) (j t : ℕ) :
    totalHeight g j (t+1) - totalHeight g j t =
    ∑ i ∈ Finset.Icc 1 j, increment g i t := by
  simp only [totalHeight, ← Finset.sum_sub_distrib, increment]

/-- On a window without higher jumps the sum telescopes in the j-th height table. -/
theorem approx_displacement {g : Waves} {s : Residues} (hs : coherent s)
    {j N : ℕ}
    (hfreeze : ∀ r > j, s ∉ hitRamp g r N) :
    displacement g s N = totalHeight g j (s j+N) - totalHeight g j (s j) := by
  have heq (t : ℕ) (ht : t ∈ Finset.range N) :
      jump g (rotate^[t] s) = totalHeight g j (s j + (t+1)) - totalHeight g j (s j + t) := by
    rw [← Nat.add_assoc, totalHeight_step, jump, tsum_eq_sum (s := Finset.Icc 1 j)]
    · refine Finset.sum_congr rfl ?_
      intro r hr
      obtain ⟨hr,hrj⟩ := Finset.mem_Icc.mp hr
      rw [ite_eq_right (by omega : r ≠ 0), hs.rotate_iterate hr t, shift_add_mod]
      have hmod : (s j + t) % period r = (s r + t) % period r := by
        rw [Nat.add_mod (s j) t, Nat.add_mod (s r) t, reduce_residue hs hr hrj,
          Nat.mod_eq_of_lt (hs.2 _ hr).1]
      rw [← shift_add_mod g r (s j + t), hmod, shift_add_mod]
    · intro r h
      by_cases hr : r = 0
      · exact ite_eq_left hr
      rw [ite_eq_right hr, hs.rotate_iterate (j := r) (by omega) t, shift_add_mod]
      by_contra hn
      exact hfreeze r (by simp only [Finset.mem_Icc] at h; omega)
        ⟨t, Finset.mem_range.mp ht, hn⟩
  unfold displacement
  rw [Finset.sum_congr rfl heq]
  simpa using Finset.sum_range_sub (fun i => totalHeight g j (s j+i)) N

theorem height_range {g : Waves} (hg : Ramps g) (j t : ℕ) :
    0 ≤ totalHeight g j t ∧ totalHeight g j t < (2:ℤ)^j := by
  induction j with
  | zero =>
    simp [totalHeight]
  | succ j ih =>
    have hp := odometer_period_pos (j+1)
    have hbound : g (j + 1) (t % period (j + 1)) ≤ (2 : ℕ)^j := by
      rw [hg (j + 1) (by omega) _ (Nat.mod_lt t hp), Nat.add_sub_cancel]
      split
      · exact Nat.sub_le _ _
      · exact min_le_left _ _
    have hboundZ : (g (j + 1) (t % period (j + 1)) : ℤ) ≤ (2 : ℤ)^j := by
      exact_mod_cast hbound
    have hstep : totalHeight g (j + 1) t = totalHeight g j t +
        (g (j + 1) (t % period (j + 1)) : ℤ) := by
      unfold totalHeight
      rw [Finset.sum_Icc_succ_top]
      omega
    rw [hstep, pow_succ]
    omega

theorem height_periodic {g : Waves} {j P : ℕ} (hP : period j ∣ P) (t : ℕ) :
    totalHeight g j (t + P) = totalHeight g j t := by
  unfold totalHeight
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hd : period r ∣ P :=
    dvd_trans (nested_periods (Finset.mem_Icc.mp hr).2) hP
  rw [Nat.add_mod t P (period r), Nat.mod_eq_zero_of_dvd hd,
    Nat.add_zero, Nat.mod_mod]

end StationaryWords.Walks.Critical
