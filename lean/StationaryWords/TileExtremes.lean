-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TileStep
public import StationaryWords.Uniform
public import StationaryWords.Correlation
public import StationaryWords.Markers
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem tile_extremes {A M j : ℕ} {xs : List Word} {a y : Word}
    {δ : ℝ} (hd : 0 < δ) (hj : j ≤ A) (ha : 0 < A)
    {v : Fin M → Bool} (hv : TileMatches (j+1) A δ (withNegatives xs) v)
    (hw : wordWindow 1 M a = v)
    (ht : ∃ x ∈ xs, ∀ L B : ℕ, A ≤ L → 2*L ≤ B → B ≤ M →
      (((Finset.Icc L B).filter fun n : ℕ => y n ≠ x n).card : ℝ) ≤ 2 * δ * (B-L+1 : ℕ))
    (dist : ∀ {L B : ℕ}, 0 < L → B = 2^((j+1)+1)*L → 2*L ≤ B →
      ∀ {x : Word} {s : ℝ}, (s = 1 ∨ s = -1) →
      (((Finset.Icc L B).filter fun n : ℕ =>
        sign (a n) * sign (x n) ≠ s).card : ℝ) ≤ δ * (B-L+1 : ℕ) →
      (((Finset.Icc L B).filter fun n : ℕ => y n ≠ x n).card : ℝ) ≤ 2 * δ * (B-L+1 : ℕ) →
      |corr a y (B-1) - s| ≤ 10 * δ + 2 / 2^((j+1)+1)) :
    ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ n ≥ j, |corr a y n - s| ≤ 10 * δ + 2 / 2^(j+1) := by
  obtain ⟨x, hx, htrack⟩ := ht
  obtain ⟨L, B, L', B', hL, hB, hsep, hB', hM, heq, heq', hpos, hneg⟩ :=
    hv.pair hw hx
  have hbound : 10 * δ + 2 / 2^((j+1)+1) ≤ 10 * δ + 2 / 2^(j+1) := by
    refine add_le_add le_rfl ?_
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [pow_succ (2 : ℝ) (j+1), mul_two]
    exact le_add_of_nonneg_right (by positivity)
  intro s hs
  rcases hs with rfl | rfl
  · refine ⟨B-1, by omega, ?_⟩
    refine le_trans (dist (L := L) (B := B) (x := x) (s := 1)
      (by omega) heq hB (Or.inl rfl) ?_ (htrack L B hL hB (by omega))) hbound
    refine le_trans ?_ hpos
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    have hsign : ∀ u w : Bool, sign u * sign w ≠ 1 → u ≠ w := by
      intro u w
      cases u <;> cases w <;> norm_num [sign]
    exact hsign (a n) (x n) hne
  · refine ⟨B'-1, by omega, ?_⟩
    refine le_trans (dist (L := L') (B := B') (x := x) (s := -1)
      (by omega) heq' hB' (Or.inr rfl) ?_ (htrack L' B' (by omega) hB' hM)) hbound
    refine le_trans ?_ hneg
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    have hsign : ∀ u w : Bool, sign u * sign w ≠ -1 → u ≠ (!w) := by
      intro u w
      cases u <;> cases w <;> norm_num [sign]
    exact hsign (a n) (x n) hne

end StationaryWords.Shift
