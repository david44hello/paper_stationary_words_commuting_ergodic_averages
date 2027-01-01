-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

private def atomicChunk (y : ℕ → ℝ) (a n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, y (a + i)

private lemma atomicChunk_add (y : ℕ → ℝ) (a n r : ℕ) :
    atomicChunk y a (n + r) = atomicChunk y a n + atomicChunk y (a + n) r := by
  simp only [atomicChunk, Finset.sum_range_add, Nat.add_assoc]

private lemma atomicChunk_bound (y : ℕ → ℝ) (D : ℝ) (hy : ∀ i, |y i| ≤ D)
    (a n : ℕ) :
    |atomicChunk y a n| ≤ (n : ℝ) * D := by
  unfold atomicChunk
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (hy (a + n)))

private lemma atomicChunk_shift (y : ℕ → ℝ) (D : ℝ) (hy : ∀ i, |y i| ≤ D)
    (a r N : ℕ) :
    |atomicChunk y (a + r) N| ≤ |atomicChunk y a N| + 2 * (r : ℝ) * D := by
  have he : atomicChunk y (a + r) N =
      atomicChunk y a N + atomicChunk y (a + N) r + -atomicChunk y a r := by
    rw [← atomicChunk_add, Nat.add_comm N r, atomicChunk_add]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  calc
    _ ≤ (|atomicChunk y a N| + (r : ℝ) * D) + (r : ℝ) * D :=
      add_le_add
        ((abs_add_le _ _).trans
          (add_le_add le_rfl (atomicChunk_bound y D hy (a + N) r)))
        (atomicChunk_bound y D hy a r)
    _ = _ := by ring

private lemma atomicChunk_aligned (y : ℕ → ℝ) (d : ℝ) (m : ℕ)
    (h : ∀ k : ℕ, |atomicChunk y (k * m) m| ≤ d * (m : ℝ))
    (k q : ℕ) :
    |atomicChunk y (k * m) (q * m)| ≤ d * ((q * m : ℕ) : ℝ) := by
  induction q with
  | zero => simp [atomicChunk]
  | succ q ih =>
    rw [Nat.succ_mul, atomicChunk_add, ← Nat.add_mul, Nat.cast_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add ih (h (k + q)))

theorem atomic_uniform_blocks (x : ℕ → ℝ) (B : ℝ) (hb : ∀ n, |x n| ≤ B)
    (c ε : ℝ) (hε : 0 < ε) (m : ℕ) (hm : 0 < m)
    (h : ∀ k : ℕ, |(∑ n ∈ Finset.range m, x (k*m+n)) - (m : ℝ)*c| ≤ (ε/2) * m) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ,
      |(N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, x (b+n)) - c| ≤ ε := by
  let y : ℕ → ℝ := fun n => x n - c
  let D : ℝ := B + |c|
  have hy : ∀ n, |y n| ≤ D := by
    intro n
    change |x n - c| ≤ B + |c|
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (hb n) le_rfl
  have hD : 0 ≤ D := (abs_nonneg (y 0)).trans (hy 0)
  have hcenter (a n : ℕ) :
      atomicChunk y a n =
        (∑ i ∈ Finset.range n, x (a + i)) - (n : ℝ) * c := by
    simp [atomicChunk, y, Finset.sum_sub_distrib, nsmul_eq_mul]
  have hblocks : ∀ k : ℕ, |atomicChunk y (k * m) m| ≤ (ε / 2) * (m : ℝ) := by
    intro k
    rw [hcenter]
    exact h k
  have hsplit (n : ℕ) : n / m * m + n % m = n := by
    rw [Nat.mul_comm (n / m) m, Nat.add_comm]
    exact Nat.mod_add_div n m
  have hsmall (n : ℕ) : ((n % m : ℕ) : ℝ) * D ≤ (m : ℝ) * D := by
    apply mul_le_mul_of_nonneg_right _ hD
    exact_mod_cast (Nat.mod_lt n hm).le
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((3 * (m : ℝ) * D) / (ε / 2))
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (1 : ℕ)] with N hN hpos
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N from hpos)
  have hcst : 3 * (m : ℝ) * D ≤ (N : ℝ) * (ε / 2) := by
    apply (div_le_iff₀ hhalf).mp
    exact hN₀.le.trans (by exact_mod_cast hN)
  have hlen : (ε / 2) * ((N / m * m : ℕ) : ℝ) ≤ (ε / 2) * (N : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hhalf.le
    exact_mod_cast Nat.div_mul_le_self N m
  intro b
  have hfull :
      |atomicChunk y (b / m * m) (N / m * m)| ≤ (ε / 2) * (N : ℝ) :=
    (atomicChunk_aligned y (ε / 2) m hblocks (b / m) (N / m)).trans hlen
  have ha :
      |atomicChunk y (b / m * m) N| ≤ (ε / 2) * (N : ℝ) + (m : ℝ) * D := by
    calc
      |atomicChunk y (b / m * m) N| =
          |atomicChunk y (b / m * m) (N / m * m + N % m)| := by
            rw [hsplit N]
      _ ≤ (ε / 2) * (N : ℝ) + (m : ℝ) * D := by
        rw [atomicChunk_add]
        exact (abs_add_le _ _).trans
          (add_le_add hfull
            ((atomicChunk_bound y D hy (b / m * m + N / m * m) (N % m)).trans
              (hsmall N)))
  have htotal : |atomicChunk y b N| ≤ (N : ℝ) * ε := by
    have hs := atomicChunk_shift y D hy (b / m * m) (b % m) N
    rw [hsplit b] at hs
    linarith only [hs, ha, hsmall b, hcst]
  have he :
      (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, x (b + n)) - c =
        (N : ℝ)⁻¹ * atomicChunk y b N := by
    rw [hcenter, mul_sub, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  calc
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left htotal (inv_pos.mpr hNpos).le
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

end StationaryWords.Shift
