-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchTypical
public import StationaryWords.WeightMatchRoom
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open Finset

/-! Counting patterns on half-open intervals and changing letters on a cycle. -/

variable {l p : ℕ}

def hit (v : Word) (u : Fin l → Bool) (n : ℕ) : ℝ :=
  if block v n l = u then 1 else 0

def freq (v : Word) (p : ℕ) (u : Fin l → Bool) := mean (hit v u) p

lemma hit_bounds (v : Word) (u : Fin l → Bool) (n : ℕ) :
    0 ≤ hit v u n ∧ hit v u n ≤ 1 := by unfold hit; split <;> simp

lemma freq_bounds (v : Word) (hp : 0 < p) (u : Fin l → Bool) :
    0 ≤ freq v p u ∧ freq v p u ≤ 1 := by
  constructor
  · exact (mean_const hp 0).symm.le.trans (mean_mono (fun n _ => (hit_bounds v u n).1) p)
  · exact (mean_mono (fun n _ => (hit_bounds v u n).2) p).trans_eq (mean_const hp 1)

lemma hit_periodic {v : Word} (hv : Function.Periodic v p) (u : Fin l → Bool) :
    Function.Periodic (hit v u) p := by
  intro n
  have he : block v (n+p) l = block v n l := by
    funext i
    unfold block
    rw [add_right_comm, hv]
  simp only [hit, he]

lemma cycle_sum {f : ℕ → ℝ} (hf : Function.Periodic f p) (a : ℕ) :
    ∑ i ∈ range p, f (a+i) = ∑ i ∈ range p, f i := by
  have h := sum_range_add f a p
  rw [add_comm a p, sum_range_add] at h
  have he (i : ℕ) : f (p+i) = f i := by rw [add_comm, hf]
  simp only [he] at h
  linarith

lemma cycle_Icc {f : ℕ → ℝ} (hf : Function.Periodic f p) :
    ∑ i ∈ Icc 1 p, f i = ∑ i ∈ range p, f i := by
  rw [← sum_range_succ_eq_Icc]
  simpa only [add_comm 1] using cycle_sum hf 1

lemma cycle_many {f : ℕ → ℝ} (hf : Function.Periodic f p) (a k : ℕ) :
    ∑ i ∈ range (k*p), f (a+i) = k * ∑ i ∈ range p, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp only [← Nat.add_assoc, cycle_sum hf]

lemma hit_agree {v w : Word} {a b : ℕ} (h : ∀ n, a ≤ n → n < b → v n = w n)
    (u : Fin l → Bool) :
    |(∑ n ∈ Ico a b, hit v u n) - ∑ n ∈ Ico a b, hit w u n| ≤ l := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : ((Ico a b).filter fun n => b < n+l).card ≤ l := by
    refine (card_le_card (t := Ico (b-l) b) ?_).trans ?_
    · intro n hn
      simp only [mem_filter, mem_Ico] at hn ⊢
      omega
    · rw [Nat.card_Ico]; omega
  refine le_trans (sum_le_sum (g := fun n => if b < n+l then (1:ℝ) else 0) ?_) ?_
  · intro n hn
    split
    · obtain ⟨h₁,h₂⟩ := hit_bounds v u n
      obtain ⟨h₃,h₄⟩ := hit_bounds w u n
      rw [abs_le]
      constructor <;> linarith
    · have he : block v n l = block w n l := by
        funext i
        have := (mem_Ico.mp hn).1
        exact h _ (by omega) (by omega)
      simp [hit, he]
  · rw [sum_boole]
    exact_mod_cast hc

lemma freq_agree {v w : Word} (hp : 0 < p) (h : ∀ n, 1 ≤ n → n ≤ p → v n = w n)
    (u : Fin l → Bool) : |freq v p u - freq w p u| ≤ l / (p:ℝ) := by
  unfold freq mean
  rw [← sub_div, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : Icc 1 p = Ico 1 (p+1) := by ext; simp only [mem_Icc, mem_Ico]; omega
  rw [he]
  exact hit_agree (fun n hn hn' => h n hn (by omega)) u

def errBit (v w : Word) (n : ℕ) : ℝ := if v n ≠ w n then 1 else 0

lemma err_sum (v w : Word) (p : ℕ) :
    ∑ n ∈ Icc 1 p, errBit v w n = mismatches v w p := by
  unfold errBit mismatches
  rw [sum_boole]

lemma err_periodic {v w : Word} (hv : Function.Periodic v p) (hw : Function.Periodic w p) :
    Function.Periodic (errBit v w) p := by
  intro n
  simp only [errBit, hv n, hw n]

private lemma hit_err (v w : Word) (u : Fin l → Bool) (n : ℕ) :
    |hit v u n - hit w u n| ≤ ∑ i : Fin l, errBit v w (n+i.val) := by
  have hn (i : Fin l) : 0 ≤ errBit v w (n+i.val) := by unfold errBit; split <;> norm_num
  by_cases h : block v n l = block w n l
  · simp only [hit, h, sub_self, abs_zero]
    exact sum_nonneg fun i _ => hn i
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have he : errBit v w (n+i.val) = 1 := ite_eq_left hi
    refine le_trans ?_ (single_le_sum (f := fun k : Fin l => errBit v w (n+k.val))
      (fun k _ => hn k) (mem_univ i))
    rw [he]
    unfold hit
    split_ifs <;> norm_num

lemma freq_err {v w : Word} (hv : Function.Periodic v p) (hw : Function.Periodic w p)
    (hp : 0 < p) {η : ℝ} (hm : (mismatches v w p : ℝ) ≤ η * p)
    (u : Fin l → Bool) : |freq v p u - freq w p u| ≤ l * η := by
  unfold freq mean
  rw [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : 0 < (p:ℝ)),
    cycle_Icc (hit_periodic hv u), cycle_Icc (hit_periodic hw u), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun n _ => hit_err v w u n)).trans ?_)
  rw [sum_comm]
  have hf := err_periodic hv hw
  have he (i : Fin l) : (∑ n ∈ range p, errBit v w (n+i.val)) = (mismatches v w p : ℝ) := by
    rw [← err_sum, cycle_Icc hf]
    simpa only [add_comm i.val] using cycle_sum hf i.val
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- Repeat entries 1 through p, with the value at zero chosen to make the
whole word periodic. -/
def repeatWord (p : ℕ) (v : Word) : Word :=
  fun n => v ((n + (p-1)) % p + 1)

lemma repeat_periodic (v : Word) (p : ℕ) : Function.Periodic (repeatWord p v) p := by
  intro n
  unfold repeatWord
  rw [Nat.add_right_comm n p, Nat.add_mod_right]

lemma repeat_first (v : Word) (n : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p) :
    repeatWord p v n = v n := by
  unfold repeatWord
  rw [show n + (p-1) = n-1+p by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hn]

lemma repeat_window {v : Word} {M : ℕ} (hp : 0 < p) (hv : periodicWindow v p M)
    (n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) : repeatWord p v n = v n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ p
    · exact repeat_first v n hn h
    · have he := hv (n-p) (by omega) (by omega)
      have he' := repeat_periodic v p (n-p)
      rw [Nat.sub_add_cancel (by omega : p ≤ n)] at he he'
      exact he'.trans ((ih (n-p) (by omega) (by omega) (by omega)).trans he.symm)

end StationaryWords.Walks.WeightMatch
