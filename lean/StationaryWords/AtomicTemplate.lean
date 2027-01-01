-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

private lemma template_translate (T : ℕ → ℂ) (d : ℕ)
    (h : ∀ n, T (d + n) = -T n) (k n : ℕ) :
    T (k * d + n) = (-1 : ℂ)^k * T n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, add_comm (k * d) d, add_assoc, h, ih, pow_succ]
    ring

private lemma template_sum_bound (f : ℕ → ℝ) (d b : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hzero : ∀ n < d, f n ≤ 2)
    (hpos : ∀ k : ℕ, 0 < k → k < b →
      (∑ n ∈ Finset.range d, f (k * d + n)) ≤ B) :
    (∑ n ∈ Finset.range (b * d), f n) ≤ (b : ℝ) * B + 2 * d := by
  induction b with
  | zero =>
    simp
  | succ b ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Nat.cast_succ]
    by_cases hb : b = 0
    · subst b
      simp only [zero_mul, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.cast_zero, one_mul]
      calc
        _ ≤ ∑ _n ∈ Finset.range d, (2 : ℝ) := by
          exact Finset.sum_le_sum fun n hn => hzero n (Finset.mem_range.mp hn)
        _ = 2 * (d : ℝ) := by simp [mul_comm]
        _ ≤ _ := le_add_of_nonneg_left hB
    · have hprev := ih (fun k hk hkb => hpos k hk (Nat.lt_succ_of_lt hkb))
      have hlast := hpos b (Nat.pos_of_ne_zero hb) (Nat.lt_succ_self b)
      calc
        _ ≤ ((b : ℝ) * B + 2 * d) + B := add_le_add hprev hlast
        _ = _ := by ring

private lemma template_scale (x y s : ℝ) (hx : x ≠ 0) :
    x * (2 * s * y) + 2 * y = 2 * (x⁻¹ + s) * (x * y) := by
  calc
    _ = 2 * (x⁻¹ * x) * y + x * (2 * s * y) := by
      rw [inv_mul_cancel₀ hx]
      ring
    _ = _ := by ring

theorem atomic_template_bound (m q : ℕ → ℕ) (A : ℕ → ℕ → ℂ)
    (hm : ∀ j, 0 < m j) (hmul : ∀ j, m (j+1) = q j * m j)
    (ho : ∀ j, q j % 2 = 1) (ha : ∀ t n, ‖A t n‖ = 1)
    (hstep : ∀ t k n : ℕ, 0 < k → k < q t → n < m t →
      A (t+1) (k * m t + n) = (-1 : ℂ)^k * A t n)
    (j t : ℕ) (hjt : j ≤ t) :
    (∑ n ∈ Finset.range (m t),
      ‖A t n - (-1 : ℂ)^(n / m j) * A j (n % m j)‖) ≤
      2 * (∑ i ∈ Finset.Ico j t, (q i : ℝ)⁻¹) * m t := by
  let T : ℕ → ℂ := fun n => (-1 : ℂ)^(n / m j) * A j (n % m j)
  have hTnorm : ∀ n, ‖T n‖ = 1 := by
    intro n
    simp [T, norm_pow, ha]
  suffices h : (∀ n, T (m t + n) = -T n) ∧
      (∑ n ∈ Finset.range (m t), ‖A t n - T n‖) ≤
        2 * (∑ i ∈ Finset.Ico j t, (q i : ℝ)⁻¹) * m t from h.2
  induction t, hjt using Nat.le_induction with
  | base =>
    constructor
    · intro n
      dsimp only [T]
      rw [Nat.add_comm (m j) n, Nat.add_div_right, Nat.add_mod_right, pow_succ]
      · ring
      · exact hm j
    · have hz : ∀ n ∈ Finset.range (m j), ‖A j n - T n‖ = 0 := by
        intro n hn
        have hlt := Finset.mem_range.mp hn
        simp [T, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      rw [Finset.sum_eq_zero hz]
      simp
  | succ t ht ih =>
    have hblock := template_translate T (m t) ih.1
    have hodd := ho t
    have hq : q t ≠ 0 := by omega
    have hqr : (q t : ℝ) ≠ 0 := by exact_mod_cast hq
    have hpow : (-1 : ℂ)^(q t) = -1 := by
      rw [show q t = 2 * (q t / 2) + 1 by omega, pow_succ, pow_mul]
      norm_num
    constructor
    · intro n
      rw [hmul t, hblock (q t) n, hpow, neg_one_mul]
    · have hI : Finset.Ico j (t+1) = insert t (Finset.Ico j t) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : t ∉ Finset.Ico j t := by simp
      calc
        _ ≤ (q t : ℝ) * (∑ n ∈ Finset.range (m t), ‖A t n - T n‖) +
            2 * m t := by
          rw [hmul t]
          refine template_sum_bound (fun n => ‖A (t+1) n - T n‖)
            (m t) (q t) _ ?_ ?_ ?_
          · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
          · intro n _
            calc
              _ ≤ ‖A (t+1) n‖ + ‖T n‖ := norm_sub_le _ _
              _ = 2 := by
                rw [ha, hTnorm]
                norm_num
          · intro k hk hkq
            refine Finset.sum_le_sum ?_
            intro n hn
            rw [hstep t k n hk hkq (Finset.mem_range.mp hn),
              hblock k n, ← mul_sub, norm_mul, norm_pow]
            simp
        _ ≤ (q t : ℝ) *
            (2 * (∑ i ∈ Finset.Ico j t, (q i : ℝ)⁻¹) * m t) +
            2 * m t := by
          exact add_le_add (mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg _)) le_rfl
        _ = 2 * (∑ i ∈ Finset.Ico j (t+1), (q i : ℝ)⁻¹) * m (t+1) := by
          rw [hI, Finset.sum_insert hnot, hmul t, Nat.cast_mul]
          exact template_scale _ _ _ hqr

end StationaryWords.Shift
