-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Uniform
public import StationaryWords.Correlation
public import StationaryWords.External.Paglino.Birkhoff
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem stage_window_bound (a x : Word) (v : ℝ) (hv : v = 1 ∨ v = -1)
    (n L : ℕ) (hL : L ≤ n+1) (δ : ℝ) (hd : 0 ≤ δ)
    (hr : (L : ℝ) ≤ δ * (n+1 : ℕ))
    (hm : (((Finset.Ico L (n+1)).filter fun i =>
        sign (a ((i:ℤ)+1)) * sign (x ((i:ℤ)+1)) ≠ v).card : ℝ) ≤ δ * (n+1 : ℕ)) :
    |corr a x n - v| ≤ 4 * δ := by
  let f : ℕ → ℝ := fun i =>
    sign (a ((i : ℤ) + 1)) * sign (x ((i : ℤ) + 1))
  let B := (Finset.Ico L (n+1)).filter fun i => f i ≠ v
  have hB : (B.card : ℝ) ≤ δ * ((n+1 : ℕ) : ℝ) := by
    refine le_trans ?_ hm
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ ?_
    · intro i hi
      obtain ⟨hi, hne⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨?_, hne⟩
      first
      | simpa using hi
      | simpa [Bind.bind, Pure.pure] using hi
      | apply Finset.mem_biUnion.mpr
        exact ⟨i, hi, Finset.mem_singleton_self _⟩
      | apply Finset.mem_image.mpr
        exact ⟨i, hi, rfl⟩
    · intro i _ j _ hij
      change (i : ℤ) = (j : ℤ) at hij
      omega
  have hN : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hv' : |v| = 1 := by
    rcases hv with rfl | rfl <;> simp
  have hb (i : ℕ) : |f i - v| ≤ 2 := by
    have hf : |f i| = 1 := by
      simp only [f, abs_mul, sign_abs, mul_one]
    calc
      |f i - v| ≤ |f i - 0| + |0 - v| := abs_sub_le _ _ _
      _ = 2 := by
        rw [sub_zero, zero_sub, abs_neg, hf, hv']
        norm_num
  have hfront : (∑ i ∈ Finset.range L, |f i - v|) ≤ (L : ℝ) * 2 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range L, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => hb i
      _ = _ := by simp [nsmul_eq_mul]
  have hback : (∑ i ∈ Finset.Ico L (n+1), |f i - v|) ≤
      (B.card : ℝ) * 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico L (n+1), (if f i ≠ v then (2 : ℝ) else 0) := by
        refine Finset.sum_le_sum ?_
        intro i _
        by_cases hi : f i = v
        · simp [hi]
        · rw [if_pos hi]
          exact hb i
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsplit : Finset.range (n+1) =
      Finset.range L ∪ Finset.Ico L (n+1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdis : Disjoint (Finset.range L) (Finset.Ico L (n+1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact (Nat.not_le_of_gt (Finset.mem_range.mp hi)) (Finset.mem_Ico.mp hj).1
  have hsum : |∑ i ∈ Finset.range (n+1), (f i - v)| ≤
      ((n+1 : ℕ) : ℝ) * (4 * δ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), |f i - v| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = (∑ i ∈ Finset.range L, |f i - v|) +
          ∑ i ∈ Finset.Ico L (n+1), |f i - v| := by
        rw [hsplit, Finset.sum_union hdis]
      _ ≤ (L : ℝ) * 2 + (B.card : ℝ) * 2 :=
        add_le_add hfront hback
      _ ≤ _ := by linarith only [hr, hB]
  have hcenter : corr a x n - v =
      ((n+1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n+1), (f i - v) := by
    rw [corr_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  rw [hcenter, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  calc
    _ ≤ ((n+1 : ℕ) : ℝ)⁻¹ * (((n+1 : ℕ) : ℝ) * (4 * δ)) :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hN).le
    _ = 4 * δ := by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

end StationaryWords.Shift
