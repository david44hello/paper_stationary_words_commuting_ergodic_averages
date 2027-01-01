-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma meanDistance_nonneg (a b : Seq) (N : ℕ) :
    0 ≤ meanDistance a b N := by
  unfold meanDistance ravg
  refine div_nonneg ?_ (Nat.cast_nonneg N)
  exact Finset.sum_nonneg fun n _ => norm_nonneg _

private lemma meanDistance_triangle (a b c : Seq) (N : ℕ) :
    meanDistance a c N ≤ meanDistance a b N + meanDistance b c N := by
  unfold meanDistance ravg
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  calc
    ‖a ↑n - c ↑n‖ = ‖(a ↑n - b ↑n) + (b ↑n - c ↑n)‖ := by congr 1; abel
    _ ≤ ‖a ↑n - b ↑n‖ + ‖b ↑n - c ↑n‖ := norm_add_le _ _

private lemma meanDistance_le_of_bounds {a b : Seq} {Ca Cb : ℝ}
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (ha : ∀ n, ‖a n‖ ≤ Ca) (hb : ∀ n, ‖b n‖ ≤ Cb) (N : ℕ) :
    meanDistance a b N ≤ Ca + Cb := by
  unfold meanDistance ravg
  by_cases hN : N = 0
  · subst hN
    simp
    linarith
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [div_le_iff₀ hNpos]
    have hsum : ∑ n ∈ Finset.Icc 1 N, ‖a ↑n - b ↑n‖ ≤ ∑ _n ∈ Finset.Icc 1 N, (Ca + Cb) := by
      refine Finset.sum_le_sum fun n _ => ?_
      exact (norm_sub_le _ _).trans (add_le_add (ha ↑n) (hb ↑n))
    have hcard : (Finset.Icc 1 N).card = N := by
      rw [Nat.card_Icc]
      omega
    have hrhs : ∑ _n ∈ Finset.Icc 1 N, (Ca + Cb) = (Ca + Cb) * N := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    exact hsum.trans hrhs.le

private lemma isBoundedUnder_le_meanDistance {a b : Seq} {Ca Cb : ℝ}
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (ha : ∀ n, ‖a n‖ ≤ Ca) (hb : ∀ n, ‖b n‖ ≤ Cb) :
    IsBoundedUnder (· ≤ ·) atTop (meanDistance a b) :=
  ⟨Ca + Cb, eventually_atTop.mpr ⟨0, fun N _ => meanDistance_le_of_bounds hCa hCb ha hb N⟩⟩

private lemma isCoboundedUnder_le_meanDistance (a b : Seq) :
    IsCoboundedUnder (· ≤ ·) atTop (meanDistance a b) :=
  isCoboundedUnder_le_of_le atTop fun N => meanDistance_nonneg a b N

private lemma isBoundedUnder_ge_meanDistance (a b : Seq) :
    IsBoundedUnder (· ≥ ·) atTop (meanDistance a b) :=
  ⟨0, eventually_atTop.mpr ⟨0, fun N _ => meanDistance_nonneg a b N⟩⟩

private lemma isCoboundedUnder_ge_meanDistance {a b : Seq} {Ca Cb : ℝ}
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (ha : ∀ n, ‖a n‖ ≤ Ca) (hb : ∀ n, ‖b n‖ ≤ Cb) :
    IsCoboundedUnder (· ≥ ·) atTop (meanDistance a b) :=
  isCoboundedUnder_ge_of_le atTop fun N => meanDistance_le_of_bounds hCa hCb ha hb N

private lemma lowerDistance_lt_of_upper_of_lower_zero {b : Seq} {a z : Signs} {C ε : ℝ}
    (hC : 0 ≤ C) (hb : ∀ n, ‖b n‖ ≤ C) (hε : 0 < ε)
    (hub : upperDistance b (signs a) < ε / 3)
    (hlaz : lowerDistance (signs a) (signs z) = 0) :
    lowerDistance b (signs z) < ε := by
  have ha : ∀ n, ‖signs a n‖ ≤ 1 := fun n => by simp [signs]
  have hz : ∀ n, ‖signs z n‖ ≤ 1 := fun n => by simp [signs]
  have h1 : ∀ᶠ N in atTop, meanDistance b (signs a) N < ε / 3 := by
    refine eventually_lt_of_limsup_lt hub ?_
    exact isBoundedUnder_le_meanDistance hC zero_le_one hb ha
  have h2 : ∃ᶠ N in atTop, meanDistance (signs a) (signs z) N < ε / 3 := by
    have hlt : lowerDistance (signs a) (signs z) < ε / 3 := by
      rw [hlaz]; linarith
    refine frequently_lt_of_liminf_lt ?_ hlt
    exact isCoboundedUnder_ge_meanDistance zero_le_one zero_le_one ha hz
  have hfreq : ∃ᶠ N in atTop, meanDistance b (signs z) N ≤ 2 * ε / 3 := by
    refine (h2.and_eventually h1).mono fun N ⟨hNaz, hNba⟩ => ?_
    have htri := meanDistance_triangle b (signs a) (signs z) N
    linarith
  have hliminf_le : lowerDistance b (signs z) ≤ 2 * ε / 3 := by
    refine liminf_le_of_frequently_le hfreq ?_
    exact isBoundedUnder_ge_meanDistance b (signs z)
  linarith

theorem lower_of_gap {ν : Measure Signs} {b : Seq} (hB : ∃ C, ∀ n, ‖b n‖ ≤ C)
    (h : gap b (matching ν) = 0) :
    ∀ ε : ℝ, 0 < ε → 0 < ν {z | lowerDistance b (signs z) < ε} := by
  intro ε hε
  rcases hB with ⟨C₀, hC₀⟩
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right C₀ 0
  have hb : ∀ n, ‖b n‖ ≤ C := fun n => (hC₀ n).trans (le_max_left C₀ 0)
  have hgap_lt : gap b (matching ν) < ENNReal.ofReal (ε / 3) := by
    rw [h]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  rw [gap, iInf_lt_iff] at hgap_lt
  rcases hgap_lt with ⟨⟨a, ha⟩, hub_enn⟩
  have hub : upperDistance b (signs a) < ε / 3 :=
    ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mp hub_enn
  have ha_pos : 0 < ν {z | lowerDistance (signs a) (signs z) = 0} := ha.2
  refine ha_pos.trans_le (measure_mono fun z hz => ?_)
  exact lowerDistance_lt_of_upper_of_lower_zero hC hb hε hub hz

end StationaryWords.Words.Grids
