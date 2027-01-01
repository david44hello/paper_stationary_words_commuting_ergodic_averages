-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpCond
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]

/-- The probability of a large observation anywhere on U is bounded by
the probabilities of large representative values plus those of large
errors. The closest representative need not be unique. -/
theorem union_estimate {u : Ω → ℕ → ℝ} {U R : Finset ℕ} {a b ε : ℝ}
    (hr : ∀ m ∈ R, ξ.real {z | ε ≤ |u z m|} ≤ a)
    (he : ∀ n ∈ U, ∃ m ∈ R, ξ.real {z | ε ≤ |u z n - u z m|} ≤ b) :
    ξ.real {z | ∃ n ∈ U, 2*ε ≤ |u z n|} ≤ (R.card : ℝ) * a + (U.card : ℝ) * b := by
  choose! m hm h using he
  let A (j : ℕ) := {z | ε ≤ |u z j|}
  let B (n : ℕ) := {z | ε ≤ |u z n - u z (m n)|}
  have hsub : {z | ∃ n ∈ U, 2*ε ≤ |u z n|} ⊆ (⋃ j ∈ R, A j) ∪ (⋃ n ∈ U, B n) := by
    rintro z ⟨n,hn,hv⟩
    by_cases h₁ : ε ≤ |u z (m n)|
    · exact Or.inl (mem_biUnion (hm n hn) h₁)
    refine Or.inr (mem_biUnion hn ?_)
    change ε ≤ |u z n - u z (m n)|
    have h₂ := abs_sub_abs_le_abs_sub (u z n) (u z (m n))
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  exact add_le_add ((measureReal_biUnion_finset_le R A).trans
    (Finset.sum_le_card_nsmul _ _ _ hr)) ((measureReal_biUnion_finset_le U B).trans
    (Finset.sum_le_card_nsmul _ _ _ h))

/-- A grid has at most 4^s points, while its difference tails decrease
exponentially in s². -/
private theorem error_exp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      (4:ℝ)^s * (2 * Real.exp (-ε^2 / (2 * (1/(s:ℝ)^2)))) ≤ 2 * Real.exp (-1)^s := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2 * (Real.log 4 + 1) / ε^2))] with s hs h
  have hs' : 0 < (s:ℝ) := by positivity
  have hex : (s:ℝ) * Real.log 4 + -ε^2 / (2 * (1/(s:ℝ)^2)) ≤ (s:ℝ)*(-1) := by
    have h₁ := (div_le_iff₀ (by positivity)).mp h
    field_simp
    linarith
  rw [mul_left_comm, ← Real.exp_natCast_mul, ← Real.exp_log (by norm_num : (0:ℝ) < 4),
    ← Real.exp_natCast_mul, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by norm_num)

theorem representative_exp {s : ℕ} (hs : 0 < s) (d : ℕ) (x : ℝ)
    (h : Real.log (s:ℝ) / 2 ≤ x) :
    2 * Real.exp (-((2 * (d+4) : ℕ):ℝ) * x) ≤ 2 * (1/(s:ℝ)^(d+4)) := by
  have hs' : 0 < (s:ℝ) := by positivity
  have he : -((2 * (d+4) : ℕ):ℝ) * x ≤ -(((d+4 : ℕ):ℝ) * Real.log s) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (d+4))]
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_neg,Real.exp_natCast_mul,Real.exp_log hs'] at hh
  rw [one_div]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem grid_avoid (E : ℕ → Set Ω) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ s : ℕ in atTop,
      ξ.real (E s) ≤ (8*(s:ℝ)^(d+2)+1) * (2 * (1/(s:ℝ)^(d+4))) +
        (4:ℝ)^s * (2 * Real.exp (-ε^2 / (2 * (1/(s:ℝ)^2))))) :
    ∀ᵐ z ∂ξ, ∀ᶠ s : ℕ in atTop, z ∉ E s := by
  apply ae_avoid
  have hs₁ := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left (18:ℝ)
  have hs₂ := (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).mul_left (2:ℝ)
  apply Summable.of_norm_bounded_eventually_nat (hs₁.add hs₂)
  filter_upwards [h,error_exp hε,eventually_ge_atTop 1] with s hs he hs'
  have hp : 1 ≤ (s:ℝ) := by exact_mod_cast hs'
  have hp' := one_le_pow₀ hp (n := d+2)
  have heq : (s:ℝ)^(d+4) = (s:ℝ)^(d+2) * (s:ℝ)^2 := pow_add _ _ 2
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  refine hs.trans (add_le_add ?_ he)
  rw [heq]
  have : (0:ℝ) < s := by linarith
  field_simp
  linarith

end StationaryWords.Walks.Jumps
