-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

private theorem transfer_sum_le {f : ℕ → ℝ} {r L : ℕ} {a : ℝ}
    (hr : r ≤ L) (ha : 0 ≤ a) (hf : ∀ i < r, f i ≤ a) :
    (∑ i ∈ Finset.range r, f i) ≤ a * (L : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range r, a :=
      Finset.sum_le_sum fun i hi => hf i (Finset.mem_range.mp hi)
    _ = a * (r : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ a * (L : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hr) ha

private theorem transfer_sum_blocks (f : ℕ → ℝ) (r L : ℕ) :
    (∑ i ∈ Finset.range (r * L), f i) =
      ∑ k ∈ Finset.range r, ∑ i ∈ Finset.range L, f (k * L + i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem transfer_eventually (f : ℕ → ℝ) (L : ℕ) (hL : 0 < L)
    (R δ : ℝ) (hR : 0 ≤ R) (hδ : R < δ) (hf : ∀ n, f n ≤ 2)
    (hgroup : ∀ b : ℕ, (∑ i ∈ Finset.range L, f (b * L + i)) ≤ R * (L : ℝ)) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ Finset.range N, f i) ≤ δ * (N : ℝ) := by
  have hslack : 0 < δ - R := sub_pos.mpr hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (L : ℝ) / (δ - R))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hrem : 2 * (L : ℝ) ≤ (δ - R) * (N : ℝ) := by
    rw [mul_comm (δ - R)]
    exact (div_le_iff₀ hslack).mp (hN₀.le.trans (by exact_mod_cast hN))
  let t := N / L
  let r := N % L
  have hsplit : t * L + r = N := by
    change N / L * L + N % L = N
    rw [Nat.mul_comm (N / L) L, Nat.add_comm]
    exact Nat.mod_add_div N L
  have hr : r ≤ L := (Nat.mod_lt N hL).le
  have ht : t * L ≤ N := by omega
  have hmain : (∑ i ∈ Finset.range (t * L), f i) ≤ R * (N : ℝ) := by
    rw [transfer_sum_blocks f t L]
    calc
      _ ≤ R * (L : ℝ) * (t : ℝ) := by
        apply transfer_sum_le
        · exact le_rfl
        · positivity
        · intro b _
          exact hgroup b
      _ = R * ((t * L : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        ring
      _ ≤ R * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hR
  have htail : (∑ i ∈ Finset.range r, f (t * L + i)) ≤ 2 * (L : ℝ) := by
    apply transfer_sum_le
    · exact hr
    · norm_num
    · intro i _
      exact hf _
  have hsum := add_le_add hmain htail
  rw [← Finset.sum_range_add, hsplit] at hsum
  calc
    _ ≤ R * (N : ℝ) + 2 * (L : ℝ) := hsum
    _ ≤ R * (N : ℝ) + (δ - R) * (N : ℝ) := add_le_add le_rfl hrem
    _ = δ * (N : ℝ) := by ring

theorem atomic_transfer (w A : ℕ → ℂ) (p q m d : ℕ) (C δ : ℝ)
    (hp : p ≤ q) (hm : 0 < m) (hq : 0 < q) (hw : ∀ n, ‖w n‖ = 1)
    (hblocks : ∀ b k : ℕ, p ≤ k → k < q → ∃ s : ℂ, ‖s‖ = 1 ∧
      ∀ n < m, w (b * (q*m) + (k*m + n)) = s * A n)
    (hA : (∑ n ∈ Finset.range (m-d), ‖A n - A (d+n)‖) ≤ C * m)
    (hC : 0 ≤ C) (hδ : C + 2 * (d : ℝ) / m + 2 * (p : ℝ) / q < δ) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ Finset.range N, ‖w n - w (d+n)‖) ≤ δ * N := by
  let f : ℕ → ℝ := fun n => ‖w n - w (d + n)‖
  have hf (n : ℕ) : f n ≤ 2 := by
    change ‖w n - w (d + n)‖ ≤ 2
    calc
      _ ≤ ‖w n‖ + ‖w (d + n)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [hw]
  let B : ℝ := C * (m : ℝ) + 2 * (d : ℝ)
  have hB : 0 ≤ B := by
    unfold B
    positivity
  have hgood (b k : ℕ) (hk : p ≤ k) (hkq : k < q) :
      (∑ n ∈ Finset.range m, f (b * (q*m) + (k*m + n))) ≤ B := by
    obtain ⟨s, hs, h⟩ := hblocks b k hk hkq
    let g : ℕ → ℝ := fun n => f (b * (q*m) + (k*m + n))
    have hfirst : (∑ n ∈ Finset.range (m-d), g n) ≤ C * (m : ℝ) := by
      refine le_trans (le_of_eq ?_) hA
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hn' := Finset.mem_range.mp hn
      have hnm : n < m := by omega
      have hdn : d + n < m := by omega
      change ‖w (b * (q*m) + (k*m + n)) -
        w (d + (b * (q*m) + (k*m + n)))‖ = ‖A n - A (d+n)‖
      rw [show d + (b * (q*m) + (k*m + n)) =
            b * (q*m) + (k*m + (d+n)) by ac_rfl,
          h n hnm, h (d+n) hdn, ← mul_sub, norm_mul, hs, one_mul]
    have htail :
        (∑ n ∈ Finset.range (m - (m-d)), g (m-d+n)) ≤ 2 * (d : ℝ) := by
      apply transfer_sum_le
      · omega
      · norm_num
      · intro n _
        exact hf _
    have hsum := add_le_add hfirst htail
    rw [← Finset.sum_range_add, show m-d + (m - (m-d)) = m by omega] at hsum
    exact hsum
  let R : ℝ := C + 2 * (d : ℝ) / m + 2 * (p : ℝ) / q
  have hR : 0 ≤ R := by
    unfold R
    positivity
  have hcost :
      2 * (m : ℝ) * (p : ℝ) + B * (q : ℝ) = R * ((q*m : ℕ) : ℝ) := by
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    unfold B R
    rw [Nat.cast_mul]
    field_simp; ring
  refine transfer_eventually f (q*m) (Nat.mul_pos hq hm) R δ hR hδ hf ?_
  intro b
  rw [transfer_sum_blocks (fun i => f (b * (q*m) + i)) q m]
  let g : ℕ → ℝ := fun k =>
    ∑ n ∈ Finset.range m, f (b * (q*m) + (k*m + n))
  have hbefore :
      (∑ k ∈ Finset.range p, g k) ≤ 2 * (m : ℝ) * (p : ℝ) := by
    apply transfer_sum_le
    · exact le_rfl
    · positivity
    · intro k _
      unfold g
      apply transfer_sum_le
      · exact le_rfl
      · norm_num
      · intro n _
        exact hf _
  have hafter :
      (∑ k ∈ Finset.range (q-p), g (p+k)) ≤ B * (q : ℝ) := by
    apply transfer_sum_le
    · exact Nat.sub_le q p
    · exact hB
    · intro k hk
      exact hgood b (p+k) (by omega) (by omega)
  have hsum := add_le_add hbefore hafter
  rw [← Finset.sum_range_add, show p + (q-p) = q by omega] at hsum
  exact hsum.trans (le_of_eq hcost)

end StationaryWords.Shift
