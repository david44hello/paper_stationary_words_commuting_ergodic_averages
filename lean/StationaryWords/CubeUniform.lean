-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private instance instCompactSpaceDisk (R : ℝ) : CompactSpace (Disk R) :=
  isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall (0 : ℂ) R)

theorem test_uniform {R : ℝ} (f : C(Word R,ℂ)) (ε : ℝ) (he : 0 < ε) :
    ∃ (s : Finset ℤ) (K : ℝ), 0 < K ∧ ∀ x y : Word R,
      ‖f x - f y‖ ≤ ε + K * ∑ j ∈ s, ‖raw x j - raw y j‖ := by
  by_cases hR : IsEmpty (Word R)
  · refine ⟨∅, 1, zero_lt_one, fun x => isEmptyElim x⟩
  rw [not_isEmpty_iff] at hR
  letI : Nonempty (Word R) := hR
  let B : Set (Word R × Word R) := {p | ε ≤ ‖f p.1 - f p.2‖}
  have hB_closed : IsClosed B := by
    have hcont : Continuous (fun p : Word R × Word R => ‖f p.1 - f p.2‖) :=
      ((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd)).norm
    exact isClosed_le continuous_const hcont
  have hB_compact : IsCompact B := hB_closed.isCompact
  by_cases hB : B.Nonempty
  · let U : ℤ → Set (Word R × Word R) := fun j => {p | 0 < ‖raw p.1 j - raw p.2 j‖}
    have hU_open : ∀ j, IsOpen (U j) := by
      intro j
      have hc1 : Continuous (fun p : Word R × Word R => raw p.1 j) :=
        continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
      have hc2 : Continuous (fun p : Word R × Word R => raw p.2 j) :=
        continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)
      exact isOpen_lt continuous_const (hc1.sub hc2).norm
    have hB_sub : B ⊆ ⋃ j : ℤ, U j := by
      intro p hp
      have hne : p.1 ≠ p.2 := by
        intro heq
        have hp' : ε ≤ ‖f p.1 - f p.2‖ := hp
        rw [heq, sub_self, norm_zero] at hp'
        linarith
      have hex : ∃ j : ℤ, p.1 j ≠ p.2 j := by
        by_contra h
        push_neg at h
        exact hne (funext h)
      rcases hex with ⟨j, hj⟩
      refine mem_iUnion.mpr ⟨j, ?_⟩
      change 0 < ‖(p.1 j : ℂ) - (p.2 j : ℂ)‖
      rw [norm_pos_iff, sub_ne_zero]
      exact Subtype.coe_ne_coe.mpr hj
    obtain ⟨s, hs⟩ := hB_compact.elim_finite_subcover U hU_open hB_sub
    let g : Word R × Word R → ℝ := fun p => ∑ j ∈ s, ‖raw p.1 j - raw p.2 j‖
    have hg_cont : Continuous g := by
      have : ∀ t : Finset ℤ, Continuous (fun p : Word R × Word R => ∑ j ∈ t, ‖raw p.1 j - raw p.2 j‖) := by
        intro t
        induction t using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons j t hjt ih =>
          simp only [Finset.sum_cons]
          have hc1 : Continuous (fun p : Word R × Word R => raw p.1 j) :=
            continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
          have hc2 : Continuous (fun p : Word R × Word R => raw p.2 j) :=
            continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)
          exact (hc1.sub hc2).norm.add ih
      exact this s
    have hg_pos : ∀ p ∈ B, 0 < g p := by
      intro p hp
      have hmem := hs hp
      simp only [mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨j, hjs, hjp⟩
      have hnonneg : ∀ i ∈ s, 0 ≤ ‖raw p.1 i - raw p.2 i‖ := fun i _ => norm_nonneg _
      exact lt_of_lt_of_le hjp (Finset.single_le_sum hnonneg hjs)
    obtain ⟨p₀, hp₀B, hp₀_min⟩ := hB_compact.exists_isMinOn hB hg_cont.continuousOn
    let m := g p₀
    have hm_pos : 0 < m := hg_pos p₀ hp₀B
    have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Word R, ‖f z‖ ≤ M := by
      obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.norm.continuousOn
      refine ⟨‖f z₀‖, norm_nonneg _, fun z => ?_⟩
      exact isMaxOn_iff.mp hz₀ z (mem_univ z)
    rcases hM_exists with ⟨M, hM_nonneg, hM⟩
    let K : ℝ := 1 + (2 * M) / m
    have hK_pos : 0 < K := by
      have h1 : 0 ≤ (2 * M) / m := div_nonneg (mul_nonneg zero_le_two hM_nonneg) hm_pos.le
      linarith
    refine ⟨s, K, hK_pos, fun x y => ?_⟩
    have hg_xy_nonneg : 0 ≤ g (x, y) :=
      Finset.sum_nonneg fun i _ => norm_nonneg _
    by_cases hxy : (x, y) ∈ B
    · have hm_le : m ≤ g (x, y) := isMinOn_iff.mp hp₀_min (x, y) hxy
      have hbound1 : ‖f x - f y‖ ≤ 2 * M := by
        calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM x) (hM y)
          _ = 2 * M := by ring
      have hbound2 : 2 * M ≤ K * g (x, y) := by
        have h2M : (2 * M) / m ≤ K := by
          dsimp [K]
          linarith
        calc 2 * M = ((2 * M) / m) * m := by field_simp [hm_pos.ne']
          _ ≤ ((2 * M) / m) * g (x, y) :=
              mul_le_mul_of_nonneg_left hm_le (div_nonneg (mul_nonneg zero_le_two hM_nonneg) hm_pos.le)
          _ ≤ K * g (x, y) :=
              mul_le_mul_of_nonneg_right h2M hg_xy_nonneg
      linarith
    · have hlt : ‖f x - f y‖ < ε := not_le.mp hxy
      have hKg : 0 ≤ K * g (x, y) := mul_nonneg hK_pos.le hg_xy_nonneg
      linarith
  · rw [not_nonempty_iff_eq_empty] at hB
    refine ⟨∅, 1, zero_lt_one, fun x y => ?_⟩
    have hnot : (x, y) ∉ B := by simp [hB]
    have hlt : ‖f x - f y‖ < ε := not_le.mp hnot
    simp only [Finset.sum_empty, mul_zero, add_zero]
    exact hlt.le

end StationaryWords.Words.Grids
