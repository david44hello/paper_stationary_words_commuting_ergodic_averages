-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Returns
public import StationaryWords.ClassVisit
public import StationaryWords.CubeShift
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
  by_cases hN : N = 0
  · subst hN; simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [div_le_one hNpos]
    have h1 : ((Finset.Icc 1 N).filter p).card ≤ (Finset.Icc 1 N).card :=
      Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 N).card = N := by simp
    exact_mod_cast h1.trans_eq h2

private lemma freq_isBoundedUnder_ge (z : Label) :
    IsBoundedUnder (· ≥ ·) atTop (freq z) :=
  ⟨0, eventually_atTop.mpr ⟨0, fun N _ => proportion_nonneg _ N⟩⟩

private lemma freq_isBoundedUnder_le (z : Label) :
    IsBoundedUnder (· ≤ ·) atTop (freq z) :=
  ⟨1, eventually_atTop.mpr ⟨0, fun N _ => proportion_le_one _ N⟩⟩

private lemma freq_isCoboundedUnder_ge (z : Label) :
    IsCoboundedUnder (· ≥ ·) atTop (freq z) :=
  (freq_isBoundedUnder_le z).isCobounded_ge

private lemma freq_isCoboundedUnder_le (z : Label) :
    IsCoboundedUnder (· ≤ ·) atTop (freq z) :=
  (freq_isBoundedUnder_ge z).isCobounded_le

theorem freq_step (z : Label) :
    Tendsto (fun N => freq (slide z) N - freq z N) atTop (𝓝 0) := by
  let f (n : ℤ) : ℝ := if z n then 1 else 0
  have hf (n) : |f n| ≤ 1 := by unfold f; split <;> simp
  simp_rw [freq_sum]
  exact Words.Grids.ravg_translate hf 1

private lemma liminf_le_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hu_bdd : IsBoundedUnder (· ≥ ·) atTop u)
    (hv_cobdd : IsCoboundedUnder (· ≥ ·) atTop v)
    (h : Tendsto (fun N => u N - v N) atTop (𝓝 0)) :
    liminf u atTop ≤ liminf v atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_ev : ∀ᶠ N in atTop, u N ≤ v N + (ε / 2) := by
    have h1 : ∀ᶠ N in atTop, u N - v N < ε / 2 :=
      (tendsto_order.mp h).2 (ε / 2) (half_pos hε)
    filter_upwards [h1] with N hN
    linarith
  have hfreq : ∃ᶠ N in atTop, v N < liminf v atTop + ε / 2 :=
    frequently_lt_of_liminf_lt hv_cobdd (by linarith)
  have hfreq2 : ∃ᶠ N in atTop, u N ≤ liminf v atTop + ε :=
    (hfreq.and_eventually h_ev).mono fun N ⟨h1, h2⟩ => by linarith
  exact liminf_le_of_frequently_le hfreq2 hu_bdd

private lemma limsup_le_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u)
    (hv_bdd : IsBoundedUnder (· ≤ ·) atTop v)
    (h : Tendsto (fun N => u N - v N) atTop (𝓝 0)) :
    limsup u atTop ≤ limsup v atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_ev : ∀ᶠ N in atTop, u N ≤ v N + (ε / 2) := by
    have h1 : ∀ᶠ N in atTop, u N - v N < ε / 2 :=
      (tendsto_order.mp h).2 (ε / 2) (half_pos hε)
    filter_upwards [h1] with N hN
    linarith
  have hev_v : ∀ᶠ N in atTop, v N < limsup v atTop + ε / 2 :=
    eventually_lt_of_limsup_lt (by linarith) hv_bdd
  have hev_u : ∀ᶠ N in atTop, u N ≤ limsup v atTop + ε := by
    filter_upwards [h_ev, hev_v] with N h1 h2
    linarith
  exact limsup_le_of_le hu_cobdd hev_u

private lemma liminf_freq_slide (z : Label) :
    liminf (freq (slide z)) atTop = liminf (freq z) atTop := by
  apply le_antisymm
  · exact liminf_le_of_tendsto_sub_zero
      (freq_isBoundedUnder_ge _) (freq_isCoboundedUnder_ge _)
      (freq_step z)
  · have hneg : Tendsto (fun N => freq z N - freq (slide z) N) atTop (𝓝 0) := by
      simpa using (freq_step z).neg
    exact liminf_le_of_tendsto_sub_zero
      (freq_isBoundedUnder_ge _) (freq_isCoboundedUnder_ge _)
      hneg

theorem good_slide (m : ℕ) (z : Label) : slide z ∈ good m ↔ z ∈ good m := by
  simp only [good, mem_setOf_eq, liminf_freq_slide]

theorem freq_upper_step (z : Label) :
    limsup (freq (slide z)) atTop = limsup (freq z) atTop := by
  apply le_antisymm
  · exact limsup_le_of_tendsto_sub_zero
      (freq_isCoboundedUnder_le _) (freq_isBoundedUnder_le _)
      (freq_step z)
  · have hneg : Tendsto (fun N => freq z N - freq (slide z) N) atTop (𝓝 0) := by
      simpa using (freq_step z).neg
    exact limsup_le_of_tendsto_sub_zero
      (freq_isCoboundedUnder_le _) (freq_isBoundedUnder_le _)
      hneg

end StationaryWords.Returns.Classes
