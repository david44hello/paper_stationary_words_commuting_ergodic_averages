-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.Generic
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Lists
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma pieceIndex_le {d : ℕ} (hd : 0 < d) {N m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ N) :
    pieceIndex hd N m ≤ pieceIndex hd N n := by
  have hN : 0 < N := by omega
  have hlt : (n * d - 1) / N < d := by
    apply (Nat.div_lt_iff_lt_mul hN).2
    have hmul := Nat.mul_le_mul_right d hn
    have hpos : 0 < n * d := Nat.mul_pos (by omega) hd
    have hcomm := Nat.mul_comm N d
    omega
  have hle : (m * d - 1) / N ≤ (n * d - 1) / N := by
    apply Nat.div_le_div_right
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right d hmn) 1
  change ((m * d - 1) / N) % d ≤ ((n * d - 1) / N) % d
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hle hlt), Nat.mod_eq_of_lt hlt]
  exact hle

private lemma piece_boundaries_card {d : ℕ} (hd : 0 < d) (N : ℕ) :
    ((Finset.Icc 1 N).filter fun n : ℕ =>
      n = N ∨ pieceIndex hd N n ≠ pieceIndex hd N (n + 1)).card ≤ d := by
  let p := pieceIndex hd N
  let B := (Finset.Icc 1 N).filter fun n : ℕ => n = N ∨ p n ≠ p (n + 1)
  change B.card ≤ d
  have hsep : ∀ m ∈ B, ∀ n ∈ B, m < n → p m ≠ p n := by
    intro m hm n hn hmn heq
    obtain ⟨hmI, hb⟩ := Finset.mem_filter.mp hm
    have h1 := (Finset.mem_Icc.mp hmI).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hchange : p m ≠ p (m + 1) := hb.resolve_left (by omega)
    apply hchange
    apply le_antisymm
    · exact pieceIndex_le hd h1 (Nat.le_succ m) (by omega)
    · rw [heq]
      exact pieceIndex_le hd (by omega) (show m + 1 ≤ n by omega) h2
  have hinj : Set.InjOn p (↑B : Set ℕ) := by
    intro m hm n hn heq
    rcases lt_trichotomy m n with h | h | h
    · exact (hsep m hm n hn h heq).elim
    · exact h
    · exact (hsep n hn m hm h heq.symm).elim
  calc
    B.card = (B.image p).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin d) := Finset.card_le_univ _
    _ = d := by simp

theorem piece_shift {d : ℕ} (hd : 0 < d) (a : Word) (z : Fin d → Word) (N : ℕ) :
    pieceError hd (S a) (fun i => S (z i)) N ≤ pieceError hd a z N + (d+1:ℝ)/N := by
  let p := pieceIndex hd N
  let B := (Finset.Icc 1 N).filter fun n : ℕ => n = N ∨ p n ≠ p (n + 1)
  let A := (Finset.Icc 1 N).filter fun n : ℕ => a n ≠ z (p n) n
  let T := (Finset.Icc 1 N).filter fun n : ℕ => S a n ≠ S (z (p n)) n
  have hb : B.card ≤ d := piece_boundaries_card hd N
  have hsub : T ⊆ B ∪ A.image (fun n => n - 1) := by
    intro n hn
    obtain ⟨hi, hne⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    by_cases h : n = N ∨ p n ≠ p (n + 1)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, h⟩)
    right
    have hlt : n < N :=
      lt_of_le_of_ne (Finset.mem_Icc.mp hi).2 (fun he => h (Or.inl he))
    have he : p n = p (n + 1) := by
      by_contra hne'
      exact h (Or.inr hne')
    refine Finset.mem_image.mpr ⟨n + 1, ?_, by omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hcast : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by omega
    change a ((n + 1 : ℕ) : ℤ) ≠ z (p (n + 1)) ((n + 1 : ℕ) : ℤ)
    rw [hcast, ← he]
    simpa only [S_apply] using hne
  have hcard : T.card ≤ A.card + (d + 1) := by
    calc
      T.card ≤ (B ∪ A.image (fun n => n - 1)).card :=
        Finset.card_le_card hsub
      _ ≤ B.card + (A.image (fun n => n - 1)).card :=
        Finset.card_union_le _ _
      _ ≤ d + A.card := Nat.add_le_add hb Finset.card_image_le
      _ ≤ A.card + (d + 1) := by omega
  change (T.card : ℝ) / N ≤ (A.card : ℝ) / N + (d + 1 : ℝ) / N
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hcard

end StationaryWords.Shift.Lists
