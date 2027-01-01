-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.AtomicResidues
public import StationaryWords.AtomicTemplate
public import StationaryWords.AtomicTransfer
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset

variable {p q : ℕ → ℕ}

def atomicTail (q : ℕ → ℕ) (j : ℕ) : ℝ :=
  (∑' i, (q i : ℝ)⁻¹) - ∑ i ∈ range j, (q i : ℝ)⁻¹

theorem AtomicData.tail_nonneg (h : AtomicData p q) (j : ℕ) : 0 ≤ atomicTail q j :=
  sub_nonneg.mpr (h.summable.sum_le_tsum _ (by intros; positivity))

theorem AtomicData.tail_zero (h : AtomicData p q) :
    Tendsto (atomicTail q) atTop (𝓝 0) := by
  change Tendsto (fun j => atomicTail q j) atTop (𝓝 0)
  simpa only [atomicTail, sub_self] using
    (tendsto_const_nhds (x := ∑' i, (q i : ℝ)⁻¹)).sub h.summable.hasSum.tendsto_sum_nat

def atomicTemplate (p q : ℕ → ℕ) (j n : ℕ) : ℂ :=
  (-1 : ℂ)^(n / atomicLen q j) * atomicLetter p q j false (n % atomicLen q j)

theorem AtomicData.template_bound (h : AtomicData p q) (j t : ℕ) (hjt : j ≤ t) :
    (∑ n ∈ range (atomicLen q t), ‖atomicLetter p q t false n - atomicTemplate p q j n‖) ≤
      2 * atomicTail q j * atomicLen q t := by
  have ho (i : ℕ) : q i % 2 = 1 := by have := (h.step i).2.2.2; omega
  refine (atomic_template_bound (atomicLen q) q (fun s => atomicLetter p q s false)
    h.len_pos (fun _ => rfl) ho (fun _ _ => norm_atomicLetter _ _ _ _ _)
    (fun t k n hk _ hn => atomic_A_block p q t k n hk hn) j t hjt).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_Ico_eq_sub _ hjt]
  exact sub_le_sub (h.summable.sum_le_tsum _ (by intros; positivity)) le_rfl

private theorem atomic_two_errors (A T : ℕ → ℂ) (d m : ℕ) (s : ℂ)
    (hs : ‖s‖ = 1) (hp : ∀ n, s^d * T (d+n) = T n) :
    (∑ n ∈ range (m-d), ‖s^n*A n - s^(d+n)*A (d+n)‖) ≤
      2 * ∑ n ∈ range m, ‖A n - T n‖ := by
  let f (n : ℕ) := ‖A n - T n‖
  have h0 (n : ℕ) : 0 ≤ f n := norm_nonneg _
  have h1 : (∑ n ∈ range (m-d), f n) ≤ ∑ n ∈ range m, f n :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun n _ _ => h0 n)
  have h2 : (∑ n ∈ range (m-d), f (d+n)) ≤ ∑ n ∈ range m, f n := by
    rw [← sum_Ico_eq_sum_range]
    exact sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_Ico.mp hn).2)
      (fun n _ _ => h0 n)
  rw [two_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [pow_add, mul_comm (s^d), mul_assoc, ← mul_sub, norm_mul, norm_pow, hs, one_pow, one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T n) _).trans (add_le_add le_rfl ?_)
  rw [← hp n, ← mul_sub, norm_mul, norm_pow, hs, one_pow, one_mul, norm_sub_rev]

theorem AtomicStarts.modulated {a : Word} (ha : AtomicStarts p q a) (h : AtomicData p q)
    (j d : ℕ) (s : ℂ) (hs : ‖s‖ = 1)
    (hp : ∀ n, s^d * atomicTemplate p q j (d+n) = atomicTemplate p q j n)
    {δ : ℝ} (hd : 4 * atomicTail q j < δ) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ range N, ‖s^n*atomicWeight a n -
      s^(d+n)*atomicWeight a (d+n)‖) ≤ δ * N := by
  have ht : Tendsto (fun t => (atomicLen q t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.len_strict.tendsto_atTop
  have he : Tendsto (fun t => 4 * atomicTail q j + 2 * (d : ℝ) / atomicLen q t +
      2 * (p t : ℝ) / q t) atTop (𝓝 (4 * atomicTail q j)) := by
    simpa only [mul_div_assoc, mul_zero, add_zero] using
      (tendsto_const_nhds (x := 4 * atomicTail q j) |>.add
        (ht.const_div_atTop (2 * (d : ℝ)))).add (h.sparse.const_mul 2)
  obtain ⟨t, htj, htδ⟩ := ((eventually_ge_atTop j).and (he.eventually (gt_mem_nhds hd))).exists
  refine atomic_transfer (fun n => s^n * atomicWeight a n)
    (fun n => s^n * atomicLetter p q t false n) (p t) (q t) (atomicLen q t) d
    (4 * atomicTail q j) δ (h.step t).2.1.le (h.len_pos t) (h.qpos t)
    (fun n => by simp [norm_pow, hs]) ?_ ?_ (mul_nonneg (by norm_num) (h.tail_nonneg _)) htδ
  · intro b k hk hk'
    obtain ⟨u, hu, hb⟩ := ha.A_blocks h t b k hk hk'
    refine ⟨s^(b * (q t * atomicLen q t) + k * atomicLen q t) * u,
      by simp [norm_pow, hs, hu], ?_⟩
    intro n hn
    rw [hb _ hn, ← Nat.add_assoc, pow_add]
    ring
  · refine (atomic_two_errors _ _ d _ s hs hp).trans ?_
    linarith [h.template_bound j t htj]

theorem AtomicStarts.discrepancy {a : Word} (ha : AtomicStarts p q a) (h : AtomicData p q)
    (j : ℕ) {δ : ℝ} (hd : 4 * atomicTail q j < δ) :
    AtomicDiscrepancy a (2 * atomicLen q j) δ := by
  intro i
  have hp (n : ℕ) : (1 : ℂ)^(2 * atomicLen q j * i) *
      atomicTemplate p q j (2 * atomicLen q j * i + n) = atomicTemplate p q j n := by
    rw [show 2 * atomicLen q j * i = atomicLen q j * (2*i) by ring]
    simp [atomicTemplate, Nat.mul_add_div (h.len_pos j), pow_add,
      pow_mul]
  simpa only [one_pow, one_mul] using ha.modulated h j _ 1 norm_one hp hd

theorem AtomicStarts.scales {a : Word} (ha : AtomicStarts p q a) (h : AtomicData p q) :
    AtomicScales a := by
  intro δ hδ
  have ht : Tendsto (fun j => 4 * atomicTail q j) atTop (𝓝 0) := by
    simpa using h.tail_zero.const_mul 4
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  exact ⟨_, Nat.mul_pos (by decide) (h.len_pos j), ha.residues h j, ha.discrepancy h j hj⟩

theorem AtomicStarts.cancels {a : Word} (ha : AtomicStarts p q a) (h : AtomicData p q) :
    CancelsL1 a := (ha.scales h).cancels

theorem AtomicStarts.alternating {a : Word} (ha : AtomicStarts p q a) (h : AtomicData p q)
    (d : ℕ) {δ : ℝ} (hd : 4 * atomicTail q 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ range N, ‖(-1 : ℂ)^n*atomicWeight a n -
      (-1 : ℂ)^(d+n)*atomicWeight a (d+n)‖) ≤ δ * N := by
  apply ha.modulated h 0 d (-1) (by simp) _ hd
  intro n
  simp [atomicTemplate, atomicLen, atomicLetter, atomicTile, sign, ← pow_add]
  rw [← add_assoc, ← two_mul, pow_add, pow_mul]
  simp

end StationaryWords.Shift
