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
theorem tile_distance {j L B : ℕ} (hL : 0 < L) (hB : B = 2^(j+1)*L)
    (hLB : 2*L ≤ B) {a x y : Word} {v : ℝ} (hv : v = 1 ∨ v = -1) {δ : ℝ} (hd : 0 < δ)
    (ha : (((Finset.Icc L B).filter fun n : ℕ =>
      sign (a n) * sign (x n) ≠ v).card : ℝ) ≤ δ * (B-L+1 : ℕ))
    (hy : (((Finset.Icc L B).filter fun n : ℕ =>
      y n ≠ x n).card : ℝ) ≤ 2 * δ * (B-L+1 : ℕ)) :
    |corr a y (B-1) - v| ≤ 10 * δ + 2 / 2^(j+1) := by
  let f : ℕ → ℝ := fun n => sign (a n) * sign (y n)
  let sa := (Finset.Icc L B).filter fun n : ℕ =>
    sign (a n) * sign (x n) ≠ v
  let sy := (Finset.Icc L B).filter fun n : ℕ => y n ≠ x n
  let bad := (Finset.Icc 1 B).filter fun n : ℕ => f n ≠ v
  change (sa.card : ℝ) ≤ δ * ((B-L+1 : ℕ) : ℝ) at ha
  change (sy.card : ℝ) ≤ 2 * δ * ((B-L+1 : ℕ) : ℝ) at hy
  have hsub : bad ⊆ (Finset.range L ∪ sa) ∪ sy := by
    intro n hn
    obtain ⟨hin, hne⟩ := Finset.mem_filter.mp hn
    have hnB := (Finset.mem_Icc.mp hin).2
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hnL : n < L
    · exact Or.inl (Or.inl (Finset.mem_range.mpr hnL))
    have hmem : n ∈ Finset.Icc L B :=
      Finset.mem_Icc.mpr ⟨le_of_not_gt hnL, hnB⟩
    by_cases hxy : y n = x n
    · left
      right
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      simpa only [f, hxy] using hne
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hxy⟩)
  have hbadN : bad.card ≤ L + sa.card + sy.card := by
    have h₁ := Finset.card_union_le (Finset.range L) sa
    rw [Finset.card_range] at h₁
    have h₂ := Finset.card_union_le (Finset.range L ∪ sa) sy
    exact (Finset.card_le_card hsub).trans
      (h₂.trans (Nat.add_le_add_right h₁ _))
  have hbad : (bad.card : ℝ) ≤ (L : ℝ) + (sa.card : ℝ) + (sy.card : ℝ) := by
    exact_mod_cast hbadN
  have hvabs : |v| = 1 := by
    rcases hv with rfl | rfl <;> norm_num
  have hterm (n : ℕ) : |f n - v| ≤ 2 := by
    have hf : |f n| = 1 := by
      simp only [f, abs_mul, sign_abs, one_mul]
    have hf' := abs_le.mp hf.le
    have hv' := abs_le.mp hvabs.le
    rw [abs_le]
    constructor <;> linarith only [hf'.1, hf'.2, hv'.1, hv'.2]
  have hrestrict :
      (∑ n ∈ bad, (f n - v)) = ∑ n ∈ Finset.Icc 1 B, (f n - v) := by
    have hinc : bad ⊆ Finset.Icc 1 B := Finset.filter_subset _ _
    refine Finset.sum_subset hinc ?_
    intro n hn hn'
    by_contra hne
    exact hn' (Finset.mem_filter.mpr ⟨hn, sub_ne_zero.mp hne⟩)
  have hconst : (∑ _n ∈ Finset.Icc 1 B, v) = (B : ℝ) * v := by
    simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have htotal :
      |(∑ n ∈ Finset.Icc 1 B, f n) - (B : ℝ) * v| ≤
        (bad.card : ℝ) * 2 := by
    rw [← hconst, ← Finset.sum_sub_distrib, ← hrestrict]
    calc
      |∑ n ∈ bad, (f n - v)| ≤ ∑ n ∈ bad, |f n - v| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ bad, (2 : ℝ) :=
        Finset.sum_le_sum (fun n _ => hterm n)
      _ = (bad.card : ℝ) * 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hsum :
      (∑ i ∈ Finset.range B,
        sign (a ((i : ℤ)+1)) * sign (y ((i : ℤ)+1))) =
        ∑ n ∈ Finset.Icc 1 B, f n := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i hi k hk he
      exact Nat.add_right_cancel he
    · intro n hn
      rw [Finset.mem_Icc] at hn
      refine ⟨n-1, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro i hi
      simp [f]
  have hBpos : 0 < B := by omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hlen : ((B-L+1 : ℕ) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (show B-L+1 ≤ B by omega)
  have hlenδ := mul_le_mul_of_nonneg_left hlen hd.le
  have hδB := mul_pos hd hBr
  have hratio : 2 / (2 : ℝ)^(j+1) * (B : ℝ) = 2 * (L : ℝ) := by
    have he : (B : ℝ) = (2 : ℝ)^(j+1) * (L : ℝ) := by
      exact_mod_cast hB
    rw [he, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hbudget :
      (bad.card : ℝ) * 2 ≤ (10 * δ + 2 / 2^(j+1)) * (B : ℝ) := by
    rw [add_mul, hratio]
    linarith only [hbad, ha, hy, hlenδ, hδB]
  have heq :
      (B : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 B, f n) - v =
        ((∑ n ∈ Finset.Icc 1 B, f n) - (B : ℝ) * v) / (B : ℝ) := by
    rw [div_eq_inv_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hBr.ne', one_mul]
  rw [corr_eq, Nat.sub_add_cancel (show 1 ≤ B by omega), hsum, heq,
    abs_div, abs_of_pos hBr, div_le_iff₀ hBr]
  exact htotal.trans hbudget

end StationaryWords.Shift
