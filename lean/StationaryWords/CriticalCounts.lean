-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalLongCycle
public import StationaryWords.CriticalProcess
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open Finset

/-! Visits on [1,N]. We count one period exactly for the lower bound.
For the upper bound the next level accounts for every intermediate N. -/

private theorem visits_int (c : Increments ℤ) (z : ℤ) (N : ℕ) :
    visits c z N = ((Icc 1 N).filter fun n => position c n = z).card := by
  unfold visits
  congr 1
  ext n
  simp only [mem_filter]

theorem fit_lower {g : Waves} (hg : Ramps g) {c : Increments ℤ} {j : ℕ}
    (hj : 1 ≤ j) (h : Fits g c j) :
    period j ≤ 2 * (visits c 0 (period j) * 2^j) := by
  obtain ⟨a, ⟨s, hs, rfl⟩, ha⟩ := h
  refine (lower_period hg j (s j)).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  have hs' := (hs.2 _ hj).1
  -- Read t in the current cycle if it follows the starting site,
  -- and in the next cycle otherwise. The starting site itself maps to P.
  let f (t : ℕ) := if s j < t then t - s j else t + period j - s j
  rw [visits_int]
  unfold fullVisits
  apply card_le_card_of_injOn f
  · intro t ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    have ht' := mem_range.mp ht
    have hf : f t ∈ Icc 1 (period j) := by
      rw [mem_Icc]
      unfold f
      split <;> omega
    refine mem_filter.mpr ⟨hf, ?_⟩
    rw [ha (f t) ((mem_Icc.mp hf).2.trans (period_growth j)), sub_eq_zero]
    by_cases hst : s j < t
    · rw [show s j + f t = t by simp only [f, ite_eq_left hst]; omega]
      exact he
    · rw [show s j + f t = t + period j by simp only [f, ite_eq_right hst]; omega,
        height_periodic (dvd_refl _)]
      exact he
  · intro x hx y hy hxy
    have h₁ := mem_range.mp (mem_filter.mp hx).1
    have h₂ := mem_range.mp (mem_filter.mp hy).1
    unfold f at hxy
    split_ifs at hxy <;> omega

theorem fit_upper {g : Waves} (hg : Ramps g) {c : Increments ℤ} {j N : ℕ}
    (h : Fits g c (j+1))
    (hlo : period j ≤ N) (hhi : N ≤ period (j+1)) (z : ℤ) :
    (visits c z N : ℝ) / N ≤ 64 / (2:ℝ)^j := by
  obtain ⟨a, _, ha⟩ := h
  refine le_trans ?_ (long_cycle_bound hg hlo hhi (a+1) (z + totalHeight g (j+1) a))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [visits_int]
  apply card_le_card_of_injOn (fun n : ℕ => n-1)
  · intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    rw [ha n (hn₂.trans (hhi.trans (period_growth (j+1))))] at he
    dsimp only
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [show a+1+(n-1) = a+n by omega]
    exact sub_eq_iff_eq_add.mp he
  · intro x hx y hy hxy
    dsimp only at hxy
    have h₁ := (mem_Icc.mp (mem_filter.mp hx).1).1
    have h₂ := (mem_Icc.mp (mem_filter.mp hy).1).1
    omega

end StationaryWords.Walks.Critical
