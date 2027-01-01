-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Returns
public import StationaryWords.ClassData
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma norm_reading_le_one {s : ℕ} {F : Family s} (a : Assignment F disk) (n : ℤ) :
    ‖reading a n‖ ≤ 1 := by
  unfold reading
  rw [norm_prod]
  have h : ∀ t : Finset (Fin s),
      0 ≤ ∏ j ∈ t, ‖(a j (classAt (F j) n) : ℂ)‖ ∧
        ∏ j ∈ t, ‖(a j (classAt (F j) n) : ℂ)‖ ≤ 1 := by
    intro t
    refine Finset.induction_on t (by simp) ?_
    intro j t' hj ih
    rw [Finset.prod_insert hj]
    have hj1 : ‖(a j (classAt (F j) n) : ℂ)‖ ≤ 1 := (a j (classAt (F j) n)).property
    exact ⟨mul_nonneg (norm_nonneg _) ih.1, mul_le_one₀ hj1 ih.1 ih.2⟩
  exact (h Finset.univ).2

private lemma norm_averages_sub_truncated_le {s : ℕ} {F : Family s} {w : ℕ → ℂ}
    (hw : DiskValued w) (a : Assignment F disk) (m N : ℕ) :
    ‖averages w a N - truncated w a m N‖ ≤ discarded F m N := by
  by_cases hN : N = 0
  · subst hN
    simp [averages, truncated, mean, discarded, proportion]
  · unfold averages truncated mean discarded proportion
    rw [← sub_div, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    rw [← Finset.sum_sub_distrib]
    have hsum : ∑ n ∈ Finset.Icc 1 N, (w n * reading a (n : ℤ) -
        if small F m (n : ℤ) then 0 else w n * reading a (n : ℤ)) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => small F m (n : ℤ)),
          (w n * reading a (n : ℤ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hsum]
    calc ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => small F m (n : ℤ)),
            w n * reading a (n : ℤ)‖
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => small F m (n : ℤ)),
            ‖w n * reading a (n : ℤ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => small F m (n : ℤ)), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul]
          exact mul_le_one₀ (hw n) (norm_nonneg _) (norm_reading_le_one a (n : ℤ))
      _ = (((Finset.Icc 1 N).filter (fun n : ℕ => small F m (n : ℤ))).card : ℝ) := by
          simp

theorem diameter_bound {s : ℕ} {F : Family s} {w : ℕ → ℂ} (hw : DiskValued w)
    (a : Assignment F disk) (m : ℕ) (h : Converges (truncated w a m))
    {d : ℝ} (hd : Tendsto (discarded F m) atTop (𝓝 d)) :
    tailDiameter (averages w a) ≤ 2 * d := by
  rcases h with ⟨l, hl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : ∀ᶠ N in atTop, ‖truncated w a m N - l‖ < ε / 4 := by
    have hlt : (0 : ℝ) < ε / 4 := by linarith
    simpa [dist_eq_norm] using hl.eventually (Metric.ball_mem_nhds l hlt)
  have h2 : ∀ᶠ N in atTop, discarded F m N < d + ε / 4 :=
    hd.eventually (Iio_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp (h1.and h2) with ⟨L, hL⟩
  have hne : (tailValues (averages w a) L).Nonempty :=
    ⟨averages w a L, ⟨L, mem_Ici.mpr le_rfl, rfl⟩⟩
  have hdiam : Metric.diam (tailValues (averages w a) L) ≤ 2 * d + ε := by
    refine Metric.diam_le_of_forall_dist_le_of_nonempty hne fun x hx y hy => ?_
    rcases hx with ⟨n₁, hn₁, rfl⟩
    rcases hy with ⟨n₂, hn₂, rfl⟩
    have hn₁' : L ≤ n₁ := mem_Ici.mp hn₁
    have hn₂' : L ≤ n₂ := mem_Ici.mp hn₂
    have bound_pt : ∀ n ≥ L, ‖averages w a n - l‖ ≤ d + ε / 2 := fun n hn => by
      have ⟨htr, hdisc⟩ := hL n hn
      have hdiff := norm_averages_sub_truncated_le hw a m n
      calc ‖averages w a n - l‖
        _ = ‖(averages w a n - truncated w a m n) + (truncated w a m n - l)‖ := by ring_nf
        _ ≤ ‖averages w a n - truncated w a m n‖ + ‖truncated w a m n - l‖ := norm_add_le _ _
        _ ≤ discarded F m n + (ε / 4) := add_le_add hdiff (le_of_lt htr)
        _ ≤ (d + ε / 4) + (ε / 4) := add_le_add (le_of_lt hdisc) le_rfl
        _ = d + ε / 2 := by ring
    rw [dist_eq_norm]
    calc ‖averages w a n₁ - averages w a n₂‖
      _ = ‖(averages w a n₁ - l) - (averages w a n₂ - l)‖ := by ring_nf
      _ ≤ ‖averages w a n₁ - l‖ + ‖averages w a n₂ - l‖ := norm_sub_le _ _
      _ ≤ (d + ε / 2) + (d + ε / 2) := add_le_add (bound_pt n₁ hn₁') (bound_pt n₂ hn₂')
      _ = 2 * d + ε := by ring
  exact (tailDiameter_le (averages w a) L).trans hdiam

end StationaryWords.Returns.Classes
