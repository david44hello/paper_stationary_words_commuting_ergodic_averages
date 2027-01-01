-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma sum_Icc_eq_sum_range (h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, h n = ∑ m ∈ Finset.range N, h (m + 1) := by
  refine Finset.sum_bij (fun (n : ℕ) (_ : n ∈ Finset.Icc 1 N) => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range]
    omega
  · intro a ha b hb _
    rw [Finset.mem_Icc] at ha hb
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨m + 1, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : n - 1 + 1 = n := by omega
    rw [h1]

private lemma ravg_sub_one (g : ℤ → ℝ) (N : ℕ) :
    ravg (fun n => g (n + 1)) N - ravg g N = (g ((N : ℤ) + 1) - g 1) / (N : ℝ) := by
  simp only [ravg]
  rw [← sub_div]
  congr 1
  rw [sum_Icc_eq_sum_range (fun n : ℕ => g ((n : ℤ) + 1)) N,
      sum_Icc_eq_sum_range (fun n : ℕ => g (n : ℤ)) N]
  rw [← Finset.sum_sub_distrib]
  have h : (∑ m ∈ Finset.range N, (g (((m + 1 : ℕ) : ℤ) + 1) - g ((m + 1 : ℕ) : ℤ))) =
      ∑ m ∈ Finset.range N, (g (((m + 1 : ℕ) : ℤ) + 1) - g ((m : ℤ) + 1)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_add, Nat.cast_one]
  rw [h, Finset.sum_range_sub (fun m : ℕ => g ((m : ℤ) + 1)) N]
  simp

private lemma tendsto_ravg_shift_one {g : ℤ → ℝ} {C : ℝ} (hg : ∀ n, |g n| ≤ C) :
    Tendsto (fun N => ravg (fun n => g (n + 1)) N - ravg g N) atTop (𝓝 0) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hg 0)
  have h1 : ∀ N : ℕ, |ravg (fun n => g (n + 1)) N - ravg g N| ≤ (2 * C) / (N : ℝ) := by
    intro N
    rw [ravg_sub_one]
    by_cases hN : N = 0
    · subst hN
      simp
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [abs_div, abs_of_pos hNpos]
      gcongr
      calc |g ((N : ℤ) + 1) - g 1|
        _ ≤ |g ((N : ℤ) + 1)| + |g 1| := abs_sub _ _
        _ ≤ C + C := add_le_add (hg _) (hg _)
        _ = 2 * C := by ring
  have hlim : Tendsto (fun N : ℕ => (2 * C) / (N : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero_norm h1 hlim

private lemma tendsto_ravg_shift_nat {g : ℤ → ℝ} {C : ℝ} (hg : ∀ n, |g n| ≤ C) (k : ℕ) :
    Tendsto (fun N => ravg (fun n => g (n + (k : ℤ))) N - ravg g N) atTop (𝓝 0) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_self]
    exact tendsto_const_nhds
  | succ k ih =>
    have hstep : Tendsto (fun N =>
        ravg (fun n => g (n + (k : ℤ) + 1)) N - ravg (fun n => g (n + (k : ℤ))) N) atTop (𝓝 0) := by
      have hg' : ∀ n, |g (n + (k : ℤ))| ≤ C := fun n => hg (n + (k : ℤ))
      simpa only [add_assoc, add_comm (1 : ℤ) (k : ℤ)] using
        (tendsto_ravg_shift_one (g := fun n => g (n + (k : ℤ))) hg')
    have hsum := hstep.add ih
    rw [add_zero] at hsum
    refine hsum.congr fun N => ?_
    have heq : (fun n : ℤ => g (n + ((k + 1 : ℕ) : ℤ))) = (fun n : ℤ => g (n + (k : ℤ) + 1)) := by
      ext n
      congr 1
      push_cast
      ring
    rw [heq]
    ring

theorem ravg_translate {f : ℤ → ℝ} {C : ℝ} (hf : ∀ n, |f n| ≤ C) (j : ℤ) :
    Tendsto (fun N => ravg (fun n => f (n+j)) N - ravg f N) atTop (𝓝 0) := by
  cases j with
  | ofNat k =>
    exact tendsto_ravg_shift_nat hf k
  | negSucc k =>
    let m : ℕ := k + 1
    have hj : Int.negSucc k = -(m : ℤ) := rfl
    rw [hj]
    let g : ℤ → ℝ := fun n => f (n - (m : ℤ))
    have hg : ∀ n, |g n| ≤ C := fun n => hf (n - (m : ℤ))
    have hpos := (tendsto_ravg_shift_nat hg m).neg
    rw [neg_zero] at hpos
    refine hpos.congr fun N => ?_
    have heq : (fun n : ℤ => g (n + (m : ℤ))) = f := by
      ext n
      simp [g]
    have heq2 : (fun n : ℤ => f (n + -(m : ℤ))) = g := by
      ext n
      simp [g, sub_eq_add_neg]
    rw [heq, heq2]
    ring

end StationaryWords.Words.Grids
