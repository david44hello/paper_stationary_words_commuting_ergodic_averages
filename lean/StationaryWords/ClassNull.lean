-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Returns
public import StationaryWords.ClassData
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma proportion_nonneg (p : ℕ → Prop) (N : ℕ) : 0 ≤ proportion p N := by
  unfold proportion
  positivity

private lemma proportion_le_one (p : ℕ → Prop) (N : ℕ) : proportion p N ≤ 1 := by
  unfold proportion
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hcard : ((Finset.Icc 1 N).filter p).card ≤ N := by
      calc ((Finset.Icc 1 N).filter p).card
        _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        _ = N := by simp
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [div_le_one hNpos]
    exact_mod_cast hcard

private lemma upperFreq_nonneg (p : ℕ → Prop) : 0 ≤ upperFreq p := by
  unfold upperFreq
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (proportion p) :=
    isBoundedUnder_of ⟨1, proportion_le_one p⟩
  exact le_limsup_of_frequently_le (Frequently.of_forall (proportion_nonneg p)) hbdd

private lemma classFreq_nonneg {R : Setoid ℤ} (c : Quotient R) : 0 ≤ classFreq R c :=
  upperFreq_nonneg _

theorem null_bad {s : ℕ} {B : Base} (P : Partitions s B) (h : B.μ (badEvent P) = 0) :
    ∀ᵐ b ∂B.μ, badProbability P b = 0 := by
  unfold badProbability
  have hae : ((badEvent P).indicator (fun _ : B.Ω => (1 : ℝ))) =ᵐ[B.μ] (0 : B.Ω → ℝ) :=
    indicator_meas_zero h
  filter_upwards [condExp_congr_ae hae] with b hb
  simpa [condExp_zero] using hb

theorem rare_inter {s : ℕ} {B : Base} (P : Partitions s B) :
    Antitone (rare P) ∧ badEvent P = ⋂ m, rare P m := by
  refine ⟨?_, ?_⟩
  · intro m n hmn b hb
    rcases hb with ⟨j, hj⟩
    refine ⟨j, lt_of_lt_of_le hj ?_⟩
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le hm (by exact_mod_cast Nat.add_le_add_right hmn 1)
  · ext b
    simp only [badEvent, rare, small, marked, mem_setOf_eq, mem_iInter]
    constructor
    · rintro ⟨j, hj⟩ m
      refine ⟨j, ?_⟩
      rw [hj]
      positivity
    · intro h
      by_contra hnot
      push_neg at hnot
      have hpos : ∀ j : Fin s, 0 < classFreq (P.part b j) (classAt (P.part b j) 0) := by
        intro j
        exact lt_of_le_of_ne (classFreq_nonneg _) (Ne.symm (hnot j))
      have htend : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hev : ∀ j : Fin s, ∀ᶠ m : ℕ in atTop,
          (1 : ℝ) / ((m : ℝ) + 1) < classFreq (P.part b j) (classAt (P.part b j) 0) :=
        fun j => htend.eventually (gt_mem_nhds (hpos j))
      have hall : ∀ᶠ m : ℕ in atTop, ∀ j : Fin s,
          (1 : ℝ) / ((m : ℝ) + 1) < classFreq (P.part b j) (classAt (P.part b j) 0) :=
        eventually_all.mpr hev
      rcases hall.exists with ⟨m, hm⟩
      rcases h m with ⟨j, hj⟩
      exact (not_lt_of_ge (le_of_lt (hm j))) hj

end StationaryWords.Returns.Classes
