-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

private lemma atomic_parameter_choice (p : ℕ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ q : ℕ, p < q ∧ q % 4 = 1 ∧
      (p : ℝ) / q ≤ a ∧ (q : ℝ)⁻¹ ≤ b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((p : ℝ) / a) (1 / b))
  let q : ℕ := 4 * (n + p) + 1
  have hpq : p < q := by
    unfold q
    omega
  have hnq : n ≤ q := by
    unfold q
    omega
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have hbound : max ((p : ℝ) / a) (1 / b) < (q : ℝ) :=
    lt_of_lt_of_le hn (by exact_mod_cast hnq)
  refine ⟨q, hpq, ?_, ?_, ?_⟩
  · unfold q
    omega
  · rw [div_le_iff₀ hq, mul_comm a (q : ℝ)]
    exact ((div_lt_iff₀ ha).mp ((le_max_left _ _).trans_lt hbound)).le
  · rw [← one_div, div_le_iff₀ hq, mul_comm b (q : ℝ)]
    exact ((div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hbound)).le

theorem atomic_parameters (ε : ℝ) (hε : 0 < ε) :
    ∃ p q : ℕ → ℕ, (∀ j, 0 < p j ∧ p j < q j ∧ p j % 4 = 1 ∧ q j % 4 = 1) ∧
      Tendsto p atTop atTop ∧
      Tendsto (fun j => (p j : ℝ) / q j) atTop (𝓝 0) ∧
      Summable (fun j => (q j : ℝ)⁻¹) ∧
      (∑' j, (q j : ℝ)⁻¹) < ε / 4 := by
  let p : ℕ → ℕ := fun j => 4 * j + 1
  have hex : ∀ j : ℕ, ∃ q : ℕ, p j < q ∧ q % 4 = 1 ∧
      (p j : ℝ) / q ≤ (1 / 2 : ℝ) ^ j ∧
      (q : ℝ)⁻¹ ≤ (ε / 16) * (1 / 2 : ℝ) ^ j := by
    intro j
    exact atomic_parameter_choice (p j) ((1 / 2 : ℝ) ^ j)
      ((ε / 16) * (1 / 2 : ℝ) ^ j) (by positivity) (by positivity)
  choose q hq using hex
  have hg : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j)
      (1 - (1 / 2 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb : HasSum (fun j : ℕ => (ε / 16) * (1 / 2 : ℝ) ^ j)
      ((ε / 16) * (1 - (1 / 2 : ℝ))⁻¹) :=
    hg.mul_left (ε / 16)
  have hs : Summable (fun j => (q j : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun j => by positivity)
      (fun j => (hq j).2.2.2) hb.summable
  refine ⟨p, q, ?_, ?_, ?_, hs, ?_⟩
  · intro j
    refine ⟨?_, (hq j).1, ?_, (hq j).2.1⟩ <;> dsimp [p] <;> omega
  · refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    dsimp [p]
    omega
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hg.summable.tendsto_atTop_zero ?_ ?_
    · intro j
      positivity
    · intro j
      exact (hq j).2.2.1
  · calc
      (∑' j, (q j : ℝ)⁻¹)
          ≤ ∑' j : ℕ, (ε / 16) * (1 / 2 : ℝ) ^ j :=
        hs.tsum_le_tsum (fun j => (hq j).2.2.2) hb.summable
      _ = (ε / 16) * (1 - (1 / 2 : ℝ))⁻¹ := hb.tsum_eq
      _ < ε / 4 := by norm_num; linarith

end StationaryWords.Shift
