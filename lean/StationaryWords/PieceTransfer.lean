-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma abs_sign_sub (a b : Bool) :
    |sign a - sign b| = if a ≠ b then 2 else 0 := by
  cases a <;> cases b <;> simp [sign] <;> norm_num

private lemma wrong_z_y_le {δ : ℝ} {z y : Word}
    (he : ∀ N : ℕ, (∑ i ∈ Finset.range (N+1),
      |sign (z ((i:ℤ)+1)) - sign (y ((i:ℤ)+1))|) ≤ 2 * δ * (N+1 : ℕ)) :
    ∀ N : ℕ, 1 ≤ N → (wrong z y N : ℝ) ≤ δ * N := by
  intro N hN
  have h1 := he (N - 1)
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
  rw [hN1] at h1
  have hsum : (∑ i ∈ Finset.range N, |sign (z ((i:ℤ)+1)) - sign (y ((i:ℤ)+1))|) =
      2 * (wrong z y N : ℝ) := by
    simp_rw [abs_sign_sub]
    have hbij : (∑ i ∈ Finset.range N, (if z ((i:ℤ)+1) ≠ y ((i:ℤ)+1) then (2:ℝ) else 0)) =
        ∑ n ∈ Finset.Icc 1 N, (if z (n:ℤ) ≠ y (n:ℤ) then (2:ℝ) else 0) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc]
        omega
      · intro i₁ _ i₂ _ h
        omega
      · intro n hn
        rw [Finset.mem_Icc] at hn
        refine ⟨n - 1, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · omega
      · intro i _
        push_cast
        rfl
    rw [hbij, wrong]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum] at h1
  push_cast at h1
  linarith

private lemma wrong_y_x_le {A N : ℕ} {y x : Word} (hA : 1 ≤ A) (hAN : A ≤ N) :
    wrong y x N ≤ (A - 1) + ((Finset.Icc A N).filter fun n : ℕ => y n ≠ x n).card := by
  unfold wrong
  have hsub : ((Finset.Icc 1 N).filter fun n : ℕ => y n ≠ x n) ⊆
      Finset.Icc 1 (A - 1) ∪ ((Finset.Icc A N).filter fun n : ℕ => y n ≠ x n) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
    by_cases h : n < A
    · left; omega
    · right;exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  calc ((Finset.Icc 1 N).filter fun n : ℕ => y n ≠ x n).card
      ≤ (Finset.Icc 1 (A - 1) ∪ ((Finset.Icc A N).filter fun n : ℕ => y n ≠ x n)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (A - 1)).card +
        ((Finset.Icc A N).filter fun n : ℕ => y n ≠ x n).card :=
        Finset.card_union_le _ _
    _ = (A - 1) + ((Finset.Icc A N).filter fun n : ℕ => y n ≠ x n).card := by
        rw [Nat.card_Icc]
        omega

private lemma wrong_triangle (z y x : Word) (N : ℕ) :
    wrong z x N ≤ wrong z y N + wrong y x N := by
  unfold wrong
  have hsub : ((Finset.Icc 1 N).filter fun n : ℕ => z n ≠ x n) ⊆
      ((Finset.Icc 1 N).filter fun n : ℕ => z n ≠ y n) ∪
      ((Finset.Icc 1 N).filter fun n : ℕ => y n ≠ x n) := by
    intro n hn
    simp only [Finset.mem_union, Finset.mem_filter] at hn ⊢
    by_cases h : z n = y n
    · right
      refine ⟨hn.1, ?_⟩
      intro hyx
      exact hn.2 (h.trans hyx)
    · left
      exact ⟨hn.1, h⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem readable_transfer {j A M : ℕ} {δ : ℝ} {z y x : Word} (hj : 1 ≤ j) (ha : 0 < A)
    (hd : 0 < δ)
    (he : ∀ N : ℕ, (∑ i ∈ Finset.range (N+1),
      |sign (z ((i:ℤ)+1)) - sign (y ((i:ℤ)+1))|) ≤ 2 * δ * (N+1 : ℕ))
    (ht : ∀ N : ℕ, 2*A ≤ N → N ≤ M →
      (((Finset.Icc A N).filter fun n : ℕ => y n ≠ x n).card : ℝ) ≤ 2*δ*(N-A+1:ℕ)) :
    ∀ N : ℕ, 2^j*A ≤ N → N ≤ M → (wrong z x N : ℝ) ≤ (3*δ+1/2^j)*N := by
  intro N hN1 hN2
  have h2j : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  have h2AN : 2 * A ≤ N := by
    calc 2 * A ≤ 2 ^ j * A := Nat.mul_le_mul_right A h2j
      _ ≤ N := hN1
  have hAN : A ≤ N := by omega
  have h1N : 1 ≤ N := by omega
  have hzy : (wrong z y N : ℝ) ≤ δ * N := wrong_z_y_le he N h1N
  have hht : (((Finset.Icc A N).filter fun n : ℕ => y n ≠ x n).card : ℝ) ≤ 2 * δ * (N - A + 1 : ℕ) :=
    ht N h2AN hN2
  have hNA1 : (N - A + 1 : ℕ) ≤ N := by omega
  have hNA1_real : ((N - A + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNA1
  have hyx_nat : wrong y x N ≤ (A - 1) + ((Finset.Icc A N).filter fun n : ℕ => y n ≠ x n).card :=
    wrong_y_x_le ha hAN
  have hyx : (wrong y x N : ℝ) ≤ ((A - 1 : ℕ) : ℝ) + 2 * δ * N := by
    have h1 : (wrong y x N : ℝ) ≤ ((A - 1 : ℕ) : ℝ) + (((Finset.Icc A N).filter fun n : ℕ => y n ≠ x n).card : ℝ) := by
      exact_mod_cast hyx_nat
    have h2 : 2 * δ * ((N - A + 1 : ℕ) : ℝ) ≤ 2 * δ * N := by
      nlinarith
    linarith
  have hA_le : ((A - 1 : ℕ) : ℝ) ≤ (1 / 2 ^ j) * N := by
    have hA1 : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast Nat.sub_le A 1
    have hA2 : (2 : ℝ) ^ j * (A : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hN1
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hA3 : (A : ℝ) ≤ (1 / (2 : ℝ) ^ j) * (N : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀' h2j_pos]
      exact hA2
    exact hA1.trans hA3
  have htri : (wrong z x N : ℝ) ≤ (wrong z y N : ℝ) + (wrong y x N : ℝ) := by
    exact_mod_cast wrong_triangle z y x N
  linarith

end StationaryWords.Shift
