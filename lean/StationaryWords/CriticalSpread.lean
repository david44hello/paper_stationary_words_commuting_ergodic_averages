-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalEdges
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open Finset

/-! Full-period frequencies of the smoothed waves, Lemma 4.1. -/

private lemma spread_copies (j : ℕ) :
    ∃ k : ℕ, period (j+1) = 2 * (k * period j) ∧ 8 * 2^j * 2^j ≤ k := by
  have hd : 2^(2*j + 4) * period j ∣ period (j+1) := by
    unfold period Walks.period
    rw [← pow_add]
    apply pow_dvd_pow
    have h := exponent_bound j
    calc
      _ ≤ (2:ℕ)^(2^(j+4) : ℕ) + 2^(2^(j+4) : ℕ) :=
        Nat.add_le_add_right (by omega) _
      _ = 2^(2^(j+4) + 1 : ℕ) := by
        rw [pow_succ 2 (2^(j+4) : ℕ), Nat.mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (show j+4 < j+1+4 by omega))
  obtain ⟨c, hc⟩ := hd
  have hcpos : 0 < c := by
    have hp := odometer_period_pos (j+1)
    by_contra! hz
    rw [show c = 0 by omega, Nat.mul_zero] at hc
    exact hp.ne' hc
  refine ⟨8 * 2^j * 2^j * c, ?_, Nat.le_mul_of_pos_right _ hcpos⟩
  rw [hc, pow_add, two_mul j, pow_add]
  ring

private def spreadHit (g : Waves) (j : ℕ) (z : ℤ) (t : ℕ) : ℕ :=
  if totalHeight g j t = z then 1 else 0

private lemma spread_sum (g : Waves) (j : ℕ) (z : ℤ) :
    ∑ t ∈ range (period j), spreadHit g j z t = fullVisits g j z := by
  unfold spreadHit fullVisits
  rw [sum_boole, Nat.cast_id]

private lemma spread_repeat (g : Waves) (j k : ℕ) (z : ℤ) :
    ∑ t ∈ range (k * period j), spreadHit g j z t = k * fullVisits g j z := by
  induction k with
  | zero => rw [Nat.zero_mul, range_zero, sum_empty, Nat.zero_mul]
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul k (fullVisits g j z)]
    congr 1
    rw [← spread_sum]
    refine sum_congr rfl ?_
    intro t _
    unfold spreadHit
    rw [Nat.add_comm (k * period j), height_periodic (dvd_mul_left (period j) k)]

private lemma spread_flat {g : Waves} (hg : Ramps g) (j t : ℕ)
    (ht : t < period (j+1)) (he : period j ≤ t % (period (j+1) / 2)) :
    g (j+1) t = if t < period (j+1) / 2 then 0 else 2^j := by
  have hp : 2^j * 4 ≤ period j :=
    (pow_add (2:ℕ) j 2).symm.le.trans
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans (period_lower_bound j))
  rw [hg (j+1) (by omega) t ht, Nat.add_sub_cancel]
  by_cases h : t < period (j+1) / 2
  · rw [ite_eq_left h, ite_eq_left h]
    have := Nat.mod_le t (period (j+1) / 2)
    exact Nat.sub_eq_zero_of_le (ramp_stop hg (by omega))
  · rw [ite_eq_right h, ite_eq_right h]
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h)] at he
    have := Nat.mod_le (t - period (j+1) / 2) (period (j+1) / 2)
    exact min_eq_left (ramp_stop hg (by omega))

private lemma spread_height {g : Waves} (hg : Ramps g) {j H : ℕ}
    (hP : period (j+1) = 2 * H) (t : ℕ) (ht : t < 2 * H)
    (he : period j ≤ t % H) :
    totalHeight g (j+1) t = totalHeight g j t + if t < H then 0 else (2:ℤ)^j := by
  have ht' : t < period (j+1) := by omega
  have hH : period (j+1) / 2 = H := by omega
  have hw := spread_flat hg j t ht' (by rw [hH]; exact he)
  unfold totalHeight
  rw [sum_Icc_succ_top (by omega), Nat.mod_eq_of_lt ht', hw, hH]
  split <;> simp only [Nat.cast_zero, Nat.cast_pow, Nat.cast_ofNat]

-- The previous height at paired points is identical. Outside the initial
-- windows the new heights lie on opposite sides of the threshold 2^j.
private lemma spread_pair {g : Waves} (hg : Ramps g) {j H : ℕ}
    (hP : period (j+1) = 2 * H) (hd : period j ∣ H)
    (z : ℤ) (t : ℕ) (ht : t < H) :
    spreadHit g (j+1) z t + spreadHit g (j+1) z (H+t) ≤
      spreadHit g j (if z < 2^j then z else z - 2^j) t +
        2 * (if t < period j then 1 else 0) ∧
    spreadHit g j (if z < 2^j then z else z - 2^j) t ≤
      spreadHit g (j+1) z t + spreadHit g (j+1) z (H+t) +
        2 * (if t < period j then 1 else 0) := by
  by_cases he : t < period j
  · rw [ite_eq_left he]
    have hle (s : ℕ) : spreadHit g (j+1) z s ≤ 1 := by
      unfold spreadHit
      split <;> omega
    have ht₁ := hle t
    have ht₂ := hle (H+t)
    have hlo : spreadHit g j (if z < 2^j then z else z - 2^j) t ≤ 1 := by
      unfold spreadHit
      split_ifs <;> omega
    constructor <;> omega
  have hm : (H+t) % H = t := by
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  have h₁ := spread_height hg hP t (by omega) (by rw [Nat.mod_eq_of_lt ht]; omega)
  have h₂ := spread_height hg hP (H+t) (by omega) (by rw [hm]; omega)
  rw [ite_eq_left ht, add_zero] at h₁
  rw [ite_eq_right (by omega : ¬ H+t < H), Nat.add_comm H t, height_periodic hd] at h₂
  rw [Nat.add_comm H t, ite_eq_right he]
  unfold spreadHit
  rw [h₁, h₂]
  obtain ⟨hlo, hhi⟩ := height_range hg j t
  split_ifs <;> constructor <;> omega

private lemma spread_step {g : Waves} (hg : Ramps g) {j k : ℕ}
    (hP : period (j+1) = 2 * (k * period j)) (z : ℤ) :
    fullVisits g (j+1) z ≤
      k * fullVisits g j (if z < 2^j then z else z - 2^j) + 2 * period j := by
  rw [← spread_sum, hP, two_mul, sum_range_add, ← sum_add_distrib]
  have hd : period j ∣ k * period j := dvd_mul_left _ _
  refine (sum_le_sum (s := range (k * period j))
    (fun t ht => (spread_pair hg hP hd z t (mem_range.mp ht)).1)).trans ?_
  rw [sum_add_distrib, spread_repeat, ← mul_sum, sum_boole, Nat.cast_id]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  apply le_trans _ (card_range (period j)).le
  exact card_le_card (fun t ht => mem_range.mpr (mem_filter.mp ht).2)

-- Write q = 2^j and p = period j. The scaled frequency A*q/p is at
-- most 3/2 - 1/(2*q). The next smoothing adds at most 1/(4*q).
private lemma spread_scale {q p k A B : ℕ} (hk : 8*q*q ≤ k)
    (ih : 2*(A*q*q) + p ≤ 3*(p*q)) (hb : B ≤ k*A + 2*p) :
    2*(B*(q*2)*(q*2)) + 2*(k*p) ≤ 3*(2*(k*p)*(q*2)) := by
  calc
    _ ≤ 2*((k*A + 2*p)*(q*2)*(q*2)) + 2*(k*p) := by gcongr
    _ = 4*k*(2*(A*q*q)) + 2*p*(8*q*q) + 2*(k*p) := by ring
    _ ≤ 4*k*(2*(A*q*q)) + 2*p*k + 2*(k*p) := by gcongr
    _ = 4*k*(2*(A*q*q) + p) := by ring
    _ ≤ 4*k*(3*(p*q)) := Nat.mul_le_mul_left _ ih
    _ = _ := by ring

private lemma spread_bound {g : Waves} (hg : Ramps g) (j : ℕ) (z : ℤ) :
    2 * (fullVisits g j z * 2^j * 2^j) + period j ≤ 3 * (period j * 2^j) := by
  induction j generalizing z with
  | zero =>
    have h : fullVisits g 0 z ≤ period 0 :=
      (card_filter_le _ _).trans (card_range _).le
    rw [pow_zero, mul_one, mul_one, mul_one]
    omega
  | succ j ih =>
    obtain ⟨k, hP, hk⟩ := spread_copies j
    rw [hP, pow_succ 2 j]
    exact spread_scale hk (ih _) (spread_step hg hP z)

/-- On the whole cycle of level j, every height occurs with frequency
at most 2 / 2^j. -/
theorem regular_period {g : Waves} (hg : Ramps g) (j : ℕ) : regularPeriod g j := by
  intro z
  have h : fullVisits g j z * 2^j ≤ 2 * period j := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^j)
    rw [Nat.mul_assoc 2]
    have := spread_bound hg j z
    omega
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).mpr
  exact_mod_cast h

private lemma spread_step_lower {g : Waves} (hg : Ramps g) {j k : ℕ}
    (hP : period (j+1) = 2 * (k * period j)) (z : ℤ) :
    k * fullVisits g j (if z < 2^j then z else z - 2^j) ≤
      fullVisits g (j+1) z + 2 * period j := by
  rw [← spread_repeat, ← spread_sum, hP, two_mul, sum_range_add, ← sum_add_distrib]
  have hd : period j ∣ k * period j := dvd_mul_left _ _
  refine (sum_le_sum (s := range (k * period j))
    (fun t ht => (spread_pair hg hP hd z t (mem_range.mp ht)).2)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  apply le_trans _ (card_range (period j)).le
  exact card_le_card (fun t ht => mem_range.mpr (mem_filter.mp ht).2)

-- The lower invariant is A*q/p ≥ 1/2 + 1/(2*q). The surplus pays
-- for the loss on the two transition intervals when q doubles.
private lemma spread_scale_lower {q p k A B : ℕ} (hk : 8*q*q ≤ k)
    (ih : p*q + p ≤ 2*(A*q*q)) (hb : k*A ≤ B + 2*p) :
    2*(k*p)*(q*2) + 2*(k*p) ≤ 2*(B*(q*2)*(q*2)) := by
  apply Nat.le_of_add_le_add_right (b := 2*(k*p))
  calc
    _ = 4*k*(p*q + p) := by ring
    _ ≤ 4*k*(2*(A*q*q)) := Nat.mul_le_mul_left _ ih
    _ = 8*(k*A)*q*q := by ring
    _ ≤ 8*(B + 2*p)*q*q := by gcongr
    _ = 2*(B*(q*2)*(q*2)) + 2*p*(8*q*q) := by ring
    _ ≤ 2*(B*(q*2)*(q*2)) + 2*p*k := by gcongr
    _ = _ := by ring

private lemma spread_bound_lower {g : Waves} (hg : Ramps g) (j : ℕ)
    (z : ℤ) (hz : 0 ≤ z ∧ z < (2:ℤ)^j) :
    period j * 2^j + period j ≤ 2 * (fullVisits g j z * 2^j * 2^j) := by
  induction j generalizing z with
  | zero =>
    rw [pow_zero] at hz
    have hz' : z = 0 := by omega
    have h : fullVisits g 0 z = period 0 := by
      simp [fullVisits, hz', totalHeight]
    rw [h, pow_zero, mul_one, mul_one, two_mul]
  | succ j ih =>
    obtain ⟨k, hP, hk⟩ := spread_copies j
    rw [hP, pow_succ 2 j]
    apply spread_scale_lower hk _ (spread_step_lower hg hP z)
    apply ih
    rw [pow_succ] at hz
    split <;> constructor <;> omega

/-- Every height in the range occurs on at least 1 / (2 * 2^j)
of the cycle, in particular the starting height of any point. -/
theorem lower_period {g : Waves} (hg : Ramps g) (j t : ℕ) :
    period j ≤ 2 * (fullVisits g j (totalHeight g j t) * 2^j) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^j)
  rw [Nat.mul_assoc 2]
  exact le_trans (Nat.le_add_right _ _) (spread_bound_lower hg j _ (height_range hg j t))

end StationaryWords.Walks.Critical
