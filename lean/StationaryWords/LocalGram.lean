-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.LocalOrigins
public import StationaryWords.Gram

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology ComplexConjugate

variable {k q : ℕ}

namespace LocalReturns
/-! The only possible off-diagonal contribution from two whole positive
corners is a repeated start. This applies to arbitrary steps, since neither
part of a mixed pair is contained in one layer. -/

theorem distinct_starts {μ : Law k} (hk : 3 ≤ k) (hq : k ≤ q)
    (hm : MomentField q μ) {u v : Site k} {n m : ℤ}
    (hn : n ≠ 0) (hm' : m ≠ 0) (huv : u ≠ v) :
    gram μ (corner u n) (corner v m) = 0 := by
  have index (s : Site k) (r : ℤ) (hr : r ≠ 0) : Index (corner s r) :=
    ⟨Finset.card_pos.mp (by rw [corner_card s hr]; omega), (corner_card s hr).le⟩
  have hb := (cornergram k q hk hq μ hm).1
  apply hb.2.2.2.2 _ _ (index u n hn) (index v m hm')
  · exact fun e => huv (corner_unique hk hn e).1
  · rintro ⟨w, a, b, _, _, he, hf⟩
    exact huv ((corner_unique hk hn he).1.trans (corner_unique hk hm' hf).1.symm)
  · rintro ⟨w, a, b, h⟩
    rcases partition_single_layer hk hq h.1 h.2.1 h.2.2.1
      (l := layer u + n) (fun _ ht => layer_of_mem_corner ht) with h' | h'
    · exact h.2.2.2.2.1 h'.1
    · exact h.2.2.2.2.2 h'.1

private theorem gram_bound {μ : Law k} [IsProbabilityMeasure μ]
    (u v : Site k) (n m : ℤ) :
    |gram μ (corner u n) (corner v m)| ≤ 1 := by
  rw [← Real.norm_eq_abs, gram]
  simpa only [Y, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => Y u n y * Y v m y)
      (C := 1) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, moving_abs_Y, moving_abs_Y, mul_one])

private theorem corner_times_injective (hk : 3 ≤ k) (u : Path k) :
    Function.Injective (fun n : ℕ => corner (u n) n) := by
  intro n m he
  by_cases hn : n = 0
  · by_cases hm : m = 0
    · exact hn.trans hm.symm
    · exact_mod_cast (corner_unique hk (by omega : (m : ℤ) ≠ 0) he.symm).2.symm
  · exact_mod_cast (corner_unique hk (by omega : (n : ℤ) ≠ 0) he).2

private theorem energy_times {μ : Law k} [IsProbabilityMeasure μ]
    (hk : 3 ≤ k) (u : Path k) (S : Finset ℕ) (a : ℕ → ℂ) :
    (∫ y, ‖∑ n ∈ S, a n * (Y (u n) n y : ℂ)‖ ^ 2 ∂μ) =
      ∑ n ∈ S, ∑ m ∈ S, (a n * star (a m)).re *
        gram μ (corner (u n) n) (corner (u m) m) := by
  let A (n : ℕ) := corner (u n) n
  have hi : Function.Injective A := corner_times_injective hk u
  let b (s : Sites k) := a (Function.invFun A s)
  have h (n : ℕ) : b (A n) = a n := congrArg a (Function.leftInverse_invFun hi n)
  have he := gram_energy (μ := μ) (S.image A) b
  simp only [Finset.sum_image hi.injOn, h] at he
  exact he

/-- The local return estimate for every subset of a block. Sum both orientations
of a repeated start and subtract the copy of the diagonal counted twice. -/
theorem block_energy {μ : Law k} (hk : 3 ≤ k) (hq : k ≤ q)
    (hm : MomentField q μ) (c : Increments k) (a : ℕ → ℂ) (ha : UnitWeights a)
    (j : ℕ) (S : Finset ℕ) (hS : S ⊆ block j) :
    (∫ y, ‖∑ n ∈ S, a n * (Y (walk c n) n y : ℂ)‖ ^ 2 ∂μ) ≤
      ∑ n ∈ S, (1 + 2 * (returns (next^[n] c) (2 ^ j) : ℝ)) := by
  have : IsProbabilityMeasure μ := hm.1.1
  let r (n m : ℕ) : ℝ := if n ≤ m ∧ walk c m = walk c n then 1 else 0
  let d (n m : ℕ) : ℝ := if n = m then 1 else 0
  have hr (n m : ℕ) : 0 ≤ r n m := by unfold r; split <;> norm_num
  have hle (n) (hn : n ∈ S) (m) (hm' : m ∈ S) :
      (a n * star (a m)).re * gram μ (corner (walk c n) n) (corner (walk c m) m) ≤
        r n m + r m n - d n m := by
    have hn₀ := block_pos (hS hn)
    have hm₀ := block_pos (hS hm')
    by_cases he : walk c n = walk c m
    · have hw : |(a n * star (a m)).re| ≤ 1 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha n hn₀)).trans (ha m hm₀)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hw).trans
        ((gram_bound _ _ _ _).trans ?_)
      by_cases hnm : n = m
      · subst m
        norm_num [r, d]
      rw [show d n m = 0 from ite_eq_right hnm, sub_zero]
      rcases le_total n m with h | h
      · rw [show r n m = 1 from ite_eq_left ⟨h, he.symm⟩]
        exact le_add_of_nonneg_right (hr _ _)
      · rw [show r m n = 1 from ite_eq_left ⟨h, he⟩]
        exact le_add_of_nonneg_left (hr _ _)
    · have hnm : n ≠ m := fun h => he (congrArg (walk c) h)
      rw [distinct_starts hk hq hm (by omega) (by omega) he, mul_zero,
        show d n m = 0 from ite_eq_right hnm, sub_zero]
      exact add_nonneg (hr _ _) (hr _ _)
  have hrow (n) (hn : n ∈ S) :
      ∑ m ∈ S, r n m ≤ 1 + (returns (next^[n] c) (2^j) : ℝ) := by
    unfold r
    rw [Finset.sum_boole]
    exact_mod_cast forward_bound c j n (hS hn)
      (S.filter fun m => n ≤ m ∧ walk c m = walk c n)
      ((Finset.filter_subset _ _).trans hS) (fun m h => (Finset.mem_filter.mp h).2)
  rw [energy_times hk]
  refine (Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (hle n hn))).trans ?_
  conv_lhs => simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun n m => r m n), ← two_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have hd : ∑ m ∈ S, d n m = 1 := by simp [d, hn]
  linarith only [hd, hrow n hn]

end LocalReturns

end StationaryWords.Fields
