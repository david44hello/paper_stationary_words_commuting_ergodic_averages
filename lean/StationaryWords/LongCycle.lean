-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PeriodicCount
public import StationaryWords.Spread
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Finset

/-! Long windows of the periodic approximation in Section 5. -/

private lemma cycle_exponent (r : ℕ) : 2*r+3 ≤ (2:ℕ)^((r+1)*2^(r+4)) := by
  have h4 : 4 ≤ (2:ℕ)^(r+4) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ r+4 by omega)
  have h := Nat.mul_le_mul_left (r+1) h4
  exact le_trans (by omega : 2*r+3 ≤ (r+1)*2^(r+4)) Nat.lt_two_pow_self.le

private lemma cycle_lower (r : ℕ) : 2^(2*r+3) ≤ period r :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (cycle_exponent r)

private lemma cycle_growth (r : ℕ) : period r * 2^(r+1) ≤ period (r+1) := by
  unfold period
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^((r+1)*2^(r+4)) + 2^((r+1)*2^(r+4)) :=
      Nat.add_le_add_left (le_trans (by omega) (cycle_exponent r)) _
    _ = 2^((r+1)*2^(r+4) + 1) := by
      rw [pow_succ 2 ((r+1)*2^(r+4)), Nat.mul_two]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have hpos : 0 < (2:ℕ)^(r+4) := by positivity
      have h := Nat.mul_le_mul_left (r+1+1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show r+4 ≤ r+1+4 by omega))
      rw [Nat.succ_mul] at h
      omega

private lemma cycle_count {P : ℕ} (hP : 0 < P) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ t, f (t+P) ↔ f t) (a N : ℕ) :
    ((range N).filter fun t => f (a+t)).card ≤
      (N / P + 1) * ((range P).filter f).card := by
  have hp (t : ℕ) : (if f (t+P) then (1:ℤ) else 0) = if f t then 1 else 0 := by
    simp only [hf]
  have he (t : ℕ) : (if f t then (1:ℤ) else 0) = 1 ↔ f t := by
    by_cases h : f t <;> simp [h]
  simpa only [he] using periodic_count (fun t => if f t then 1 else 0) P hP hp a N 1

private def cycleMoves (g : Waves) (a N r : ℕ) : Finset ℕ :=
  (range N).filter fun m => increment g r (a+m) ≠ 0

-- The additive term pays for a partial cycle, even when P_r exceeds N.
private lemma cycle_moves {g : Waves} (hg : Ramps g) (a N : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    (cycleMoves g a N r).card ≤ N / 2^(r+3) + 2^r := by
  have hp : 0 < period r := by unfold period; positivity
  have hper (t : ℕ) : increment g r (t + period r) ≠ 0 ↔ increment g r t ≠ 0 := by
    rw [← shift_add_mod g r (t + period r), Nat.add_mod_right, shift_add_mod]
  have h := cycle_count hp (fun t => increment g r t ≠ 0) hper a N
  refine (h.trans (Nat.mul_le_mul_left _ (wave_budget hg hr))).trans ?_
  rw [Nat.add_mul, Nat.one_mul]
  apply Nat.add_le_add_right
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^(r+3))).mpr
  rw [Nat.mul_assoc, ← pow_add, show r+(r+3) = 2*r+3 by omega]
  exact (Nat.mul_le_mul_left _ (cycle_lower r)).trans (Nat.div_mul_le_self _ _)

private lemma cycle_usable_step (g : Waves) (a N r : ℕ) :
    usable g r a (a+N) ≤ usable g (r+1) a (a+N) + (cycleMoves g a N r).card := by
  classical
  let G := fun k => (Ico a (a+N)).filter fun t =>
    ∀ i ∈ Ico 1 k, increment g i t = 0
  let E := cycleMoves g a N r
  have hsub : G r ⊆ G (r+1) ∪ E.image (fun m => a+m) := by
    intro t ht
    apply mem_union.mpr
    simp only [G, mem_filter] at ht ⊢
    obtain ⟨hi, hgood⟩ := ht
    by_cases he : increment g r t = 0
    · left
      refine ⟨hi, ?_⟩
      intro i h
      obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp h
      rcases eq_or_ne i r with h | h
      · exact h.symm ▸ he
      · exact hgood i (mem_Ico.mpr ⟨hi₁, by omega⟩)
    · right
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hi
      exact mem_image.mpr ⟨t-a, mem_filter.mpr ⟨mem_range.mpr (by omega),
        by rw [Nat.add_sub_of_le hlo]; exact he⟩, Nat.add_sub_of_le hlo⟩
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)

private lemma cycle_usable {g : Waves} (hg : Ramps g) (a N k : ℕ) :
    N + N / 2^(k+3) ≤ usable g (k+1) a (a+N) + N/8 + 2^(k+1) := by
  induction k with
  | zero =>
    have hu : usable g 1 a (a+N) = N := by simp [usable, Nat.card_Ico]
    rw [hu]
    exact Nat.le_add_right _ _
  | succ k ih =>
    have hs := cycle_usable_step g a N (k+1)
    have hm := cycle_moves hg a N (r := k+1) (by omega)
    have hd : 2 * (N / 2^(k+1+3)) ≤ N / 2^(k+3) := by
      rw [show k+1+3 = k+3+1 by omega, pow_succ 2 (k+3), ← Nat.div_div_eq_div_mul]
      omega
    rw [pow_succ 2 (k+1)]
    omega

-- By the end of the first P_(j-1) edges the entire amplitude is available,
-- including the loss from level j, whose period exceeds this short window.
private lemma cycle_stop {g : Waves} (hg : Ramps g) {j a t : ℕ} (hj : 2 ≤ j)
    (h : a + period (j-1) ≤ t) : 2^j ≤ usable g (j+1) a t := by
  have hs : 2^j * 4 ≤ period (j-1) := by
    calc
      _ = 2^(j+2) := (pow_add (2:ℕ) j 2).symm
      _ ≤ 2^(2*(j-1)+3) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := cycle_lower _
  have hu := cycle_usable hg a (period (j-1)) j
  rw [pow_succ 2 j] at hu
  have hu' := (Nat.le_add_right _ _).trans hu
  clear hu
  have he : 2^j ≤ usable g (j+1) a (a + period (j-1)) := by omega
  refine he.trans (card_le_card ?_)
  intro x hx
  simp only [mem_filter] at hx ⊢
  obtain ⟨hi, hgx⟩ := hx
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
  exact ⟨mem_Ico.mpr ⟨h₁, h₂.trans_le h⟩, hgx⟩

private abbrev cycleTransition (g : Waves) (j t : ℕ) : Prop :=
  g (j+1) (t % period (j+1)) ≠ 0 ∧ g (j+1) (t % period (j+1)) ≠ 2^j

private lemma cycle_strips {g : Waves} (hg : Ramps g) {j : ℕ} (hj : 2 ≤ j)
    {N : ℕ} (hN : N ≤ period (j+1)) (a : ℕ) :
    ((range N).filter fun m => cycleTransition g j (a+m)).card ≤
      4 * period (j-1) := by
  let H := period (j+1) / 2
  let W := period (j-1)
  have hp : 0 < period (j+1) := by unfold period; positivity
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
      exact hlo (Nat.sub_eq_zero_of_le (cycle_stop hg hj (by rw [zero_add]; exact h)))
    · apply mem_union.mpr
      right
      refine mem_Ico.mpr ⟨le_of_not_gt htH, ?_⟩
      by_contra! h
      rw [ite_eq_right htH] at hhi
      exact hhi (min_eq_left (cycle_stop hg hj h))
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
  have hp : 0 < period j := by unfold period; positivity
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
    (hj : 2 ≤ j) (hN : period j ≤ N) (hN' : N ≤ period (j+1)) (a : ℕ) (z : ℤ) :
    (((Finset.range N).filter fun m => totalHeight g (j+1) (a+m) = z).card : ℝ) / N ≤
      64 / (2:ℝ)^j := by
  have hw := cycle_growth (j-1)
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hw
  have hstrips : ((range N).filter fun m => cycleTransition g j (a+m)).card * 2^j ≤
      4*N := by
    refine (Nat.mul_le_mul_right _ (cycle_strips hg hj hN' a)).trans ?_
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
  have hp : 0 < period j := by unfold period; positivity
  have hn : 0 < (N:ℝ) := by exact_mod_cast hp.trans_le hN
  change ((cycleHits g (j+1) N a z).card : ℝ) / N ≤ _
  apply (div_le_div_iff₀ hn (by positivity)).mpr
  exact_mod_cast hb

end StationaryWords.Shift
