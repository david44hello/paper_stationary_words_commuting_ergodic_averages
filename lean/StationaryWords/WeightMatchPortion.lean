-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchBlocks
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open Finset MeasureTheory Filter Topology

/-! Pattern counts on an arbitrary portion of one block. -/

variable {ν : Law} {l p : ℕ}

lemma period_hit {v : Word} (hv : Function.Periodic v p) (hp : 0 < p)
    (u : Fin l → Bool) (a b : ℕ) :
    |(∑ n ∈ Ico a b, hit v u n) - ((b-a:ℕ) : ℝ) * freq v p u| ≤ p := by
  let k := (b-a) / p
  let r := (b-a) % p
  have hr : r < p := Nat.mod_lt _ hp
  have hn : b-a = r + k*p := by
    rw [Nat.mul_comm k p]
    exact (Nat.mod_add_div _ _).symm
  have hsum : (∑ n ∈ range p, hit v u n) = p * freq v p u := by
    rw [← cycle_Icc (hit_periodic hv u), freq, mean, mul_div_cancel₀ _ (by positivity : (p:ℝ) ≠ 0)]
  have hfull : (∑ i ∈ range (k*p), hit v u (a+(r+i))) = k * (p * freq v p u) := by
    simp only [← Nat.add_assoc, cycle_many (hit_periodic hv u), hsum]
  have hleft : 0 ≤ ∑ i ∈ range r, hit v u (a+i) :=
    sum_nonneg fun i _ => (hit_bounds v u _).1
  have hright : ∑ i ∈ range r, hit v u (a+i) ≤ (r:ℝ) := by
    simpa using sum_le_sum (s := range r) (fun i _ => (hit_bounds v u (a+i)).2)
  have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (freq_bounds v hp u).1
  have hu := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) r) (freq_bounds v hp u).2
  have hr' : (r:ℝ) ≤ p := by exact_mod_cast hr.le
  rw [sum_Ico_eq_sum_range, hn, sum_range_add, hfull, abs_le]
  push_cast
  constructor <;> linarith

def deviation (ν : Law) (v : Word) (u : Fin l → Bool) (n : ℕ) :=
  (∑ t ∈ range n, hit v u t) - n * patternProb ν u

/-- Partial periods cost at most p in total, since a full cycle starting at
any phase has the same count. The right boundary costs at most l. -/
theorem portion {v w : Word} (hv : Function.Periodic v p) (hp : 0 < p)
    {a b : ℕ} (hab : a ≤ b) (hw : ∀ n, a ≤ n → n < b → w n = v n)
    (u : Fin l → Bool) :
    |deviation ν w u b - deviation ν w u a| ≤
      |freq v p u - patternProb ν u| * (b-a:ℕ) + p + l := by
  have h₁ := abs_le.mp (hit_agree hw u)
  have h₂ := abs_le.mp (period_hit hv hp u a b)
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self (freq v p u - patternProb ν u))
    (Nat.cast_nonneg (α := ℝ) (b-a))
  have h₄ := mul_le_mul_of_nonneg_right (neg_le_abs (freq v p u - patternProb ν u))
    (Nat.cast_nonneg (α := ℝ) (b-a))
  rw [sum_Ico_eq_sub _ hab] at h₁
  rw [Nat.cast_sub hab] at h₂ h₃ h₄ ⊢
  unfold deviation
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

/-- Changing the counting convention at the left endpoint costs one. -/
theorem deviation_freq (ν : Law) (v : Word) (u : Fin l → Bool) (n : ℕ) (hn : 0 < n) :
    |freq v n u - patternProb ν u| ≤ (|deviation ν v u n| + 1) / n := by
  have he := (sum_range_succ (hit v u) n).symm.trans (sum_range_succ' (hit v u) n)
  rw [sum_range_succ_eq_Icc] at he
  have hf : (0:ℝ) < n := by exact_mod_cast hn
  rw [freq, mean, div_sub' hf.ne', abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ hf.le
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := hit_bounds v u 0
  obtain ⟨h₃,h₄⟩ := hit_bounds v u n
  have hb := abs_le.mp (le_refl |deviation ν v u n|)
  unfold deviation at *
  constructor <;> linarith [hb.1,hb.2]

namespace Lists

variable [IsProbabilityMeasure ν] (L : Lists ν)

theorem portion_estimate (u : Fin l → Bool) {j i n : ℕ} (hne : (L.D j).Nonempty)
    (hi : i ≤ L.count j) (hl : edge j i ≤ n) (hu : n ≤ L.stop j i) :
    |deviation ν L.word u n - deviation ν L.word u (edge j i)| ≤
      2^l * (L.b j + 2*L.η j) * (n - edge j i : ℕ) + (P j:ℝ) + l := by
  have hm := L.entry_mem hne i
  refine le_trans (portion (L.periodic j _ hm) (P_pos j) hl
    (fun k hk hk' => L.word_eq hi k hk (hk'.trans_le hu)) u) ?_
  have hq := (freq_le_dist (ν := ν) (v := L.entry j i) (P_pos j) u).trans
    (mul_le_mul_of_nonneg_left (L.quality j _ hm) (by positivity))
  gcongr

theorem small_portions (u : Fin l → Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ i ≤ L.count j, ∀ n, edge j i ≤ n → n ≤ L.stop j i →
    |deviation ν L.word u n - deviation ν L.word u (edge j i)| ≤ δ * n := by
  have ht : Tendsto (fun j => (2:ℝ)^l * (L.b j + 2*L.η j)) atTop (𝓝 0) := by
    simpa using (L.b_limit.add (L.η_limit.const_mul 2)).const_mul ((2:ℝ)^l)
  have hp : Tendsto (fun j => (P j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P_top
  filter_upwards [L.nonempty, ht.eventually_lt_const (by positivity : 0 < δ/2),
    P_top.eventually (eventually_ge_atTop l), hp.eventually (eventually_ge_atTop (4/δ))]
    with j hne hq hl hlarge
  intro i hi n hlo hhi
  refine (L.portion_estimate u hne hi hlo hhi).trans ?_
  have h₁ : (2:ℝ)^l * (L.b j + 2*L.η j) * (n - edge j i : ℕ) ≤ δ/2 * n :=
    mul_le_mul hq.le (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity) (by positivity)
  have h₂ : (P j:ℝ)^2 ≤ n := by exact_mod_cast (base_le_edge j i).trans hlo
  have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hlarge)
    (Nat.cast_nonneg (α := ℝ) (P j))
  have h₄ : (l:ℝ) ≤ P j := by exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_left h₂ hδ.le]

end Lists

end StationaryWords.Walks.WeightMatch
