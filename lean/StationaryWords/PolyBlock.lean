-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Poly
open Filter Finset
open scoped BigOperators ComplexConjugate

lemma avg_norm_bound (s : Finset ℕ) (v : ℕ → ℂ) :
    ‖𝔼 n ∈ s, v n‖ ≤ 𝔼 n ∈ s, ‖v n‖ := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

lemma avg_sq {s : Finset ℕ} (hs : s.Nonempty) (v : ℕ → ℝ) :
    (𝔼 n ∈ s, v n) ^ 2 ≤ 𝔼 n ∈ s, (v n) ^ 2 := by
  let a := 𝔼 n ∈ s, v n
  calc
    _ = 𝔼 n ∈ s, (2 * a * v n - a ^ 2) := by
      rw [expect_sub_distrib, ← mul_expect, expect_const hs]
      dsimp [a]
      ring
    _ ≤ _ := expect_le_expect fun n _ => by nlinarith [sq_nonneg (v n - a)]

lemma avg_norm_sq {s : Finset ℕ} (hs : s.Nonempty) (v : ℕ → ℂ) :
    ‖𝔼 n ∈ s, v n‖ ^ 2 ≤ 𝔼 n ∈ s, ‖v n‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (avg_norm_bound s v) 2).trans
    (avg_sq hs (fun n => ‖v n‖))

lemma avg_sq_expand (s : Finset ℕ) (v : ℕ → ℂ) :
    ((‖𝔼 j ∈ s, v j‖ ^ 2 : ℝ) : ℂ) =
      𝔼 j ∈ s, 𝔼 k ∈ s, v j * conj (v k) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h : conj (𝔼 j ∈ s, v j) = 𝔼 j ∈ s, conj (v j) := by
    simp [expect_eq_sum_div_card, map_sum]
  rw [h, expect_mul]
  exact expect_congr rfl fun j _ => mul_expect _ _ _

/-- The block form of van der Corput, with every ordered pair of shifts retained. -/
lemma block_sq_bound {s : Finset ℕ} (hs : s.Nonempty) (t : Finset ℕ) (v : ℕ → ℂ) :
    ‖𝔼 n ∈ s, 𝔼 j ∈ t, v (n+j)‖ ^ 2 ≤
      𝔼 j ∈ t, 𝔼 k ∈ t, ‖𝔼 n ∈ s, v (n+j) * conj (v (n+k))‖ := by
  apply (avg_norm_sq hs (fun n => 𝔼 j ∈ t, v (n+j))).trans
  have hn : 0 ≤ 𝔼 n ∈ s, ‖𝔼 j ∈ t, v (n+j)‖ ^ 2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg hn, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_expect]
  simp_rw [avg_sq_expand]
  rw [expect_comm s t]
  apply (avg_norm_bound _ _).trans
  refine expect_le_expect fun j _ => ?_
  rw [expect_comm s t]
  exact avg_norm_bound _ _

lemma sum_shift (v : ℕ → ℂ) (N j : ℕ) :
    (∑ n ∈ range N, v (n+j)) - ∑ n ∈ range N, v n =
      (∑ n ∈ range j, v (N+n)) - ∑ n ∈ range j, v n := by
  have h := sum_range_add v j N
  rw [add_comm j N, sum_range_add v N j] at h
  simp_rw [add_comm j] at h
  linear_combination -h

lemma shift_bound {v : ℕ → ℂ} {C : ℝ} (hv : ∀ n, ‖v n‖ ≤ C) (N j : ℕ) :
    ‖(𝔼 n ∈ range N, v (n+j)) - 𝔼 n ∈ range N, v n‖ ≤ (j*C+j*C) / N := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, ← sub_div, card_range,
    norm_div, Complex.norm_natCast, sum_shift]
  refine div_le_div_of_nonneg_right ((norm_sub_le ..).trans (add_le_add ?_ ?_)) (by positivity)
  · exact (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hv (N+n)).trans_eq
      (by simp))
  · exact (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hv n).trans_eq (by simp))

/-- Passing to a fixed block changes the average by a vanishing boundary term,
even if the entire sequence varies with the averaging length. -/
lemma block_error {ι : Type} {l : Filter ι} {N : ι → ℕ} (hN : Tendsto N l atTop)
    (v : ι → ℕ → ℂ) {C : ℝ} (hv : ∀ i n, ‖v i n‖ ≤ C)
    {t : Finset ℕ} (ht : t.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ‖(𝔼 n ∈ range (N i), 𝔼 j ∈ t, v i (n+j)) -
      𝔼 n ∈ range (N i), v i n‖ ≤ δ := by
  have h : ∀ᶠ i in l, ∀ j ∈ t, ((j:ℝ)*C+j*C) / N i ≤ δ := by
    refine t.eventually_all.mpr fun j _ => ?_
    exact (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp hN)).eventually (ge_mem_nhds hδ)
  filter_upwards [h] with i hi
  rw [expect_comm]
  have he : (𝔼 j ∈ t, ((𝔼 n ∈ range (N i), v i (n+j)) - 𝔼 n ∈ range (N i), v i n)) =
      (𝔼 j ∈ t, 𝔼 n ∈ range (N i), v i (n+j)) - 𝔼 n ∈ range (N i), v i n := by
    rw [expect_sub_distrib, expect_const ht]
  rw [← he]
  exact (avg_norm_bound _ _).trans (expect_le ht fun j hj =>
    (shift_bound (hv i) _ _).trans (hi j hj))

end StationaryWords.Shift.Poly
