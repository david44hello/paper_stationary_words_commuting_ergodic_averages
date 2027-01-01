-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

theorem gram_row_bound {q : ℕ} {μ : Law k} (hk : 3 ≤ k)
    (hb : GramBlocks q μ)
    (hg : ∀ n m, Allowed q n → Allowed q m → n ≠ m →
      |gamma μ n m| ≤ 1 - 1 / (2 * (k : ℝ)))
    (S : Finset (Sites k)) (hs : ∀ A ∈ S, Index A ∧ ¬ IsCorner q A)
    (A : Sites k) (ha : A ∈ S) :
    (∑ B ∈ S.erase A, |gram μ A B|) ≤ 1 - 1 / (2 * (k : ℝ)) := by
  have hmixed : ∀ B ∈ S.erase A, gram μ A B ≠ 0 →
      ∃ u n m, Mixed q u n m A B := by
    intro B hB hne
    obtain ⟨hBA, hBS⟩ := Finset.mem_erase.mp hB
    have hns : ¬ SameStart q A B := by
      rintro ⟨u, n, m, hn, _, hA, _⟩
      exact (hs A ha).2 ⟨u, n, hn, hA⟩
    by_contra h
    exact hne (hb.2.2.2.2 A B (hs A ha).1 (hs B hBS).1 hBA.symm hns h)
  by_cases h : ∃ B ∈ S.erase A, gram μ A B ≠ 0
  · obtain ⟨B, hB, hne⟩ := h
    obtain ⟨u, n, m, hmix⟩ := hmixed B hB hne
    obtain ⟨_, _, heq, _, huniq⟩ := hb.2.2.1 u n m A B hmix
    have hzero : ∀ C ∈ S.erase A, C ≠ B → |gram μ A C| = 0 := by
      intro C hC hCB
      have hz : gram μ A C = 0 := by
        by_contra hnz
        obtain ⟨v, r, s, hmix'⟩ := hmixed C hC hnz
        exact hCB (huniq v r s C hmix').1.symm
      rw [hz, abs_zero]
    rw [Finset.sum_eq_single_of_mem B hB hzero, heq]
    exact hg n m hmix.1.1 hmix.1.2.1 hmix.1.2.2.1
  · have hzero : ∀ B ∈ S.erase A, |gram μ A B| = 0 := by
      intro B hB
      have hz : gram μ A B = 0 := by
        by_contra hnz
        exact h ⟨B, hB, hnz⟩
      rw [hz, abs_zero]
    rw [Finset.sum_eq_zero hzero]
    have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < 2 * (k : ℝ))).2
    linarith

end StationaryWords.Fields
