-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchBlocks
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open MeasureTheory Filter Topology Finset

/-! Matching on aligned blocks, and the contribution of the earlier prefix. -/

def product (w : Word) (z : Name) (n : ℕ) : ℝ := sign (w n) * sign (z n)

private lemma sign_identity (x v : Word) (n : ℕ) :
    sign (v n) * sign (x n) = 1 - 2 * errBit x v n := by
  unfold errBit sign
  cases v n <;> cases x n <;> norm_num

/-- An aligned block of length a multiple of the period has exactly
the same mismatch fraction as the initial cycle. -/
private lemma block_errors {p a b : ℕ} (hd : p ∣ b-a)
    {x v : Word} (hx : Function.Periodic x p) (hv : Function.Periodic v p)
    {η : ℝ} (hm : (mismatches x v p : ℝ) ≤ η * p) :
    (∑ n ∈ Ico a b, errBit x v n) ≤ η * (b-a:ℕ) := by
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hf := err_periodic hx hv
  rw [sum_Ico_eq_sum_range, hk, cycle_many hf, ← cycle_Icc hf, err_sum, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (k:ℝ))).trans_eq (by ring)

theorem block_match {a b p M : ℕ} (hp : 0 < p) (ha : 1 ≤ a) (hb : b ≤ M)
    (hd : p ∣ b-a) {w v : Word} {z : Name} (hv : Function.Periodic v p)
    (hw : ∀ n, a ≤ n → n < b → w n = v n)
    (hz : periodicWindow (forward z) p M) {η : ℝ}
    (hm : (mismatches (repeatWord p (forward z)) v p : ℝ) ≤ η * p) :
    (1 - 2 * η) * (b-a:ℕ) ≤ ∑ n ∈ Ico a b, product w z n := by
  let x := repeatWord p (forward z)
  have he (n : ℕ) (hn : n ∈ Ico a b) : product w z n = 1 - 2 * errBit x v n := by
    obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
    have hx : x n = forward z n := repeat_window hp hz n (ha.trans hn₁) (hn₂.le.trans hb)
    change sign (w n) * sign (forward z n) = _
    rw [hw n hn₁ hn₂, ← hx, sign_identity]
  have h := block_errors hd (repeat_periodic _ _) hv hm
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  unfold x
  linarith

private lemma earlier_prefix (w : Word) (z : Name) (a : ℕ) :
    -((a-1:ℕ) : ℝ) ≤ ∑ n ∈ Ico 1 a, product w z n := by
  have h (n : ℕ) : -1 ≤ product w z n := by
    have he : |product w z n| = 1 := by simp [product,abs_mul,abs_sign]
    exact (abs_le.mp he.le).1
  simpa [Nat.card_Ico] using sum_le_sum (s := Ico 1 a) (fun n _ => h n)

private lemma prefix_arithmetic {a b q : ℕ} (ha : 1 ≤ a) (hq : 2 ≤ q) (he : b = a*q)
    {η : ℝ} (hη : 0 ≤ η) :
    (1 - 2 * η - 2 / (q:ℝ)) * (b-1:ℕ) ≤
      -((a-1:ℕ):ℝ) + (1 - 2 * η) * (b-a:ℕ) := by
  have hab : a ≤ b := he ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hf : ((a-1:ℕ):ℝ) ≤ ((b-1:ℕ):ℝ) / q := by
    apply (le_div_iff₀ hq').mpr
    exact_mod_cast (by rw [he, Nat.sub_mul, one_mul]; omega : (a-1)*q ≤ b-1)
  have hn : ((b-1:ℕ):ℝ) = (a-1:ℕ) + ((b-a:ℕ):ℝ) := by
    exact_mod_cast (by omega : b-1 = (a-1) + (b-a))
  have hnn : 0 ≤ η * (a-1:ℕ) := by positivity
  rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc, hn]
  rw [hn] at hf
  linarith

theorem prefix_match {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    {j : ℕ} (hj : 1 ≤ j) (he : b = a * 2^j)
    {w : Word} {z : Name} {η : ℝ} (hη : 0 ≤ η)
    (h : (1 - 2 * η) * (b-a:ℕ) ≤ ∑ n ∈ Ico a b, product w z n) :
    1 - 2 * η - 2 / (2:ℝ)^j ≤ correlation w z (b-1) := by
  have hq : 2 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hp : (0:ℝ) < (↑(b-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < b-1)
  change _ ≤ (∑ n ∈ Icc 1 (b-1), product w z n) / ↑(b-1:ℕ)
  have heq : Icc 1 (b-1) = Ico 1 b := by ext; simp only [mem_Icc, mem_Ico]; omega
  rw [le_div_iff₀ hp, heq, ← sum_Ico_consecutive _ ha hab.le]
  refine le_trans ?_ (add_le_add (earlier_prefix w z a) h)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using prefix_arithmetic ha hq he hη

theorem correlation_flip (w : Word) (z : Name) (n : ℕ) :
    correlation w (flip z) n = -correlation w z n := by
  have he (i : ℕ) : sign (flip z i) = -sign (z i) := by
    unfold flip sign
    cases z i <;> simp
  simp only [correlation, mean, he, mul_neg, sum_neg_distrib, neg_div]

namespace Lists

variable {ν : Law} (L : Lists ν)

theorem matching_time {j : ℕ} (hj : 1 ≤ j) {z : Name}
    (hz : Covered (L.D j) (L.η j) j z) :
    ∃ n ≥ j, 1 - 2 * L.η j - 2 / (2:ℝ)^j ≤ correlation L.word z n := by
  obtain ⟨v,hv,hclose⟩ := hz.period
  obtain ⟨i,hi,he⟩ := L.listed hv
  have hstop : L.stop j i = edge j (i+1) := ite_eq_left hi
  have hwin : edge j (i+1) ≤ Nat.sqrt (P (j+1)) :=
    (edge_mono j (Nat.le_trans hi (L.size j))).trans (room j)
  have ha : j < edge j i :=
    (Critical.index_lt_period j).trans_le ((P_le_base j).trans (base_le_edge j i))
  have hab : edge j i < edge j (i+1) := by have := edge_double hj i; omega
  refine ⟨edge j (i+1) - 1, by omega,
    prefix_match (a := edge j i) (by omega) hab hj (edge_succ j i) (L.η_nonneg j) ?_⟩
  refine block_match (P_pos j) (by omega) hwin
    (Nat.dvd_sub (edge_mul _ _) (edge_mul _ _)) (L.periodic j v hv) ?_ hz.1 hclose
  intro n hn hn'
  exact (L.word_eq hi.le n hn (by rwa [hstop])).trans (congrFun he n)

end Lists

end StationaryWords.Walks.WeightMatch
