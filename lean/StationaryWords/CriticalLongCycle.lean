-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalSpread
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open Finset

private abbrev cycleTransition (g : Waves) (j t : ℕ) : Prop :=
  g (j+1) (t % period (j+1)) ≠ 0 ∧ g (j+1) (t % period (j+1)) ≠ 2^j

private lemma cycle_strips {g : Waves} (hg : Ramps g) {j : ℕ}
    {N : ℕ} (hN : N ≤ period (j+1)) (a : ℕ) :
    ((range N).filter fun m => cycleTransition g j (a+m)).card ≤
      4 * (2^j * 4) := by
  let H := period (j+1) / 2
  let W := (2:ℕ)^j * 4
  have hp := odometer_period_pos (j+1)
  have hsub : (range (period (j+1))).filter (cycleTransition g j) ⊆
      range W ∪ Ico H (H+W) := by
    intro t ht
    obtain ⟨ht, hlo, hhi⟩ := mem_filter.mp ht
    have htP := mem_range.mp ht
    rw [Nat.mod_eq_of_lt htP, hg (j+1) (by omega) t htP, Nat.add_sub_cancel] at hlo hhi
    by_cases htH : t < H
    · apply mem_union.mpr
      left
      apply mem_range.mpr
      by_contra! h
      rw [ite_eq_left htH] at hlo
      exact hlo (Nat.sub_eq_zero_of_le (ramp_stop hg (by rw [zero_add]; exact h)))
    · apply mem_union.mpr
      right
      refine mem_Ico.mpr ⟨le_of_not_gt htH, ?_⟩
      by_contra! h
      rw [ite_eq_right htH] at hhi
      exact hhi (min_eq_left (ramp_stop hg h))
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range, Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  have hper (t : ℕ) : cycleTransition g j (t + period (j+1)) ↔ cycleTransition g j t := by
    simp only [cycleTransition, Nat.add_mod_right]
  have hq : N / period (j+1) + 1 ≤ 2 := by
    have := (Nat.div_lt_iff_lt_mul hp).mpr (by omega : N < 2 * period (j+1))
    omega
  refine (cycle_count hp _ hper a N).trans ((Nat.mul_le_mul hq hc).trans ?_)
  change 2 * (W + W) ≤ 4 * W
  omega

private def cycleHits (g : Waves) (j N a : ℕ) (z : ℤ) : Finset ℕ :=
  (range N).filter fun m => totalHeight g j (a+m) = z

private lemma cycle_lower_hits {g : Waves} (hg : Ramps g) {j N : ℕ}
    (hN : period j ≤ N) (a : ℕ) (z : ℤ) :
    (cycleHits g j N a z).card * 2^j ≤ 4*N := by
  have hp := odometer_period_pos j
  have hc : (cycleHits g j N a z).card ≤ (N / period j + 1) * fullVisits g j z :=
    periodic_count (totalHeight g j) (period j) hp (height_periodic dvd_rfl) a N z
  have hs : fullVisits g j z * 2^j ≤ 2 * period j := by
    have h := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).mp (regular_period hg j z)
    exact_mod_cast h
  calc
    _ ≤ (N / period j + 1) * fullVisits g j z * 2^j := Nat.mul_le_mul_right _ hc
    _ = (N / period j + 1) * (fullVisits g j z * 2^j) := Nat.mul_assoc _ _ _
    _ ≤ (N / period j + 1) * (2 * period j) := Nat.mul_le_mul_left _ hs
    _ = 2 * (N / period j * period j + period j) := by ring
    _ ≤ _ := by
      have := Nat.div_mul_le_self N (period j)
      omega

-- Off the transition strips, a hit comes from one of just two lower
-- heights. We can count each over the entire window, even across a wrap.
private lemma cycle_cover (g : Waves) (j N a : ℕ) (z : ℤ) :
    cycleHits g (j+1) N a z ⊆
      (cycleHits g j N a z ∪ cycleHits g j N a (z - 2^j)) ∪
        (range N).filter (fun m => cycleTransition g j (a+m)) := by
  intro m hm
  obtain ⟨hm, hz⟩ := mem_filter.mp hm
  have hstep : totalHeight g (j+1) (a+m) = totalHeight g j (a+m) +
      (g (j+1) ((a+m) % period (j+1)) : ℤ) := by
    unfold totalHeight
    rw [sum_Icc_succ_top (by omega)]
  rw [hstep] at hz
  by_cases hlo : g (j+1) ((a+m) % period (j+1)) = 0
  · rw [hlo, Nat.cast_zero, add_zero] at hz
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hm, hz⟩))))
  by_cases hhi : g (j+1) ((a+m) % period (j+1)) = 2^j
  · rw [hhi, Nat.cast_pow, Nat.cast_ofNat] at hz
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr
      ⟨hm, eq_sub_of_add_eq hz⟩))))
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨hm, hlo, hhi⟩))

/-- In any window between two consecutive periods, bound the frequency
of each height of the approximation using the larger period. -/
theorem long_cycle_bound {g : Waves} (hg : Ramps g) {j N : ℕ}
    (hN : period j ≤ N) (hN' : N ≤ period (j+1)) (a : ℕ) (z : ℤ) :
    (((Finset.range N).filter fun m => totalHeight g (j+1) (a+m) = z).card : ℝ) / N ≤
      64 / (2:ℝ)^j := by
  have hw : 2^j * 4 * 2^j ≤ period j := by
    refine le_trans ?_ (period_lower_bound j)
    rw [pow_add, two_mul j, pow_add]
    nlinarith
  have hstrips : ((range N).filter fun m => cycleTransition g j (a+m)).card * 2^j ≤
      4*N := by
    refine (Nat.mul_le_mul_right _ (cycle_strips hg hN' a)).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hw.trans hN)
  have hcard := ((card_le_card (cycle_cover g j N a z)).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  have hb : (cycleHits g (j+1) N a z).card * 2^j ≤ 64*N := by
    refine (Nat.mul_le_mul_right _ hcard).trans ?_
    rw [Nat.add_mul, Nat.add_mul]
    have hlow := cycle_lower_hits hg hN a z
    have hhigh := cycle_lower_hits hg hN a (z - 2^j)
    omega
  have hp := odometer_period_pos j
  have hn : 0 < (N:ℝ) := by exact_mod_cast hp.trans_le hN
  change ((cycleHits g (j+1) N a z).card : ℝ) / N ≤ _
  apply (div_le_div_iff₀ hn (by positivity)).mpr
  exact_mod_cast hb

end StationaryWords.Walks.Critical
