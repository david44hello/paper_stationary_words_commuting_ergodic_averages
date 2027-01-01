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

private lemma sum_proportion_classVisits_le_one (R : Setoid ℤ)
    (S : Finset (Quotient R)) (N : ℕ) (hN : 0 < N) :
    ∑ c ∈ S, proportion (classVisits R c) N ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold proportion
  rw [← Finset.sum_div, div_le_one hN_pos]
  norm_cast
  have h_disj : (S : Set (Quotient R)).PairwiseDisjoint
      (fun c => (Finset.Icc 1 N).filter (classVisits R c)) := by
    intro c₁ _ c₂ _ hne
    change Disjoint ((Finset.Icc 1 N).filter (classVisits R c₁))
      ((Finset.Icc 1 N).filter (classVisits R c₂))
    rw [Finset.disjoint_filter]
    intro n _ h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [← Finset.card_biUnion h_disj]
  have h_sub : S.biUnion (fun c => (Finset.Icc 1 N).filter (classVisits R c)) ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨c, _, hn'⟩
    exact (Finset.mem_filter.mp hn').1
  calc (S.biUnion (fun c => (Finset.Icc 1 N).filter (classVisits R c))).card
      ≤ (Finset.Icc 1 N).card := Finset.card_le_card h_sub
    _ = N := by simp

private lemma tendsto_sum_finset {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (S : Finset ι) (f : ι → ℕ → α) (l : ι → α)
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun N => ∑ i ∈ S, f i N) atTop (𝓝 (∑ i ∈ S, l i)) := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    have ha' : Tendsto (f a) atTop (𝓝 (l a)) := hf a (Finset.mem_cons_self a s)
    have hs' : Tendsto (fun N => ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, l i)) :=
      ih (fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))
    exact ha'.add hs'

private lemma sum_classFreq_le_one (R : Setoid ℤ)
    (hR : ∀ c : Quotient R, HasFrequency (classVisits R c) (classFreq R c))
    (S : Finset (Quotient R)) :
    ∑ c ∈ S, classFreq R c ≤ 1 := by
  have h_tendsto : Tendsto (fun N => ∑ c ∈ S, proportion (classVisits R c) N)
      atTop (𝓝 (∑ c ∈ S, classFreq R c)) :=
    tendsto_sum_finset S _ _ (fun c _ => hR c)
  have h_le : ∀ᶠ N in atTop, ∑ c ∈ S, proportion (classVisits R c) N ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact sum_proportion_classVisits_le_one R S N hN
  exact le_of_tendsto h_tendsto h_le

private lemma finite_large_classes (R : Setoid ℤ)
    (hR : ∀ c : Quotient R, HasFrequency (classVisits R c) (classFreq R c))
    (m : ℕ) :
    Set.Finite {c : Quotient R | 1 / ((m : ℝ) + 1) ≤ classFreq R c} := by
  by_contra h_inf
  have h_inf' : {c : Quotient R | 1 / ((m : ℝ) + 1) ≤ classFreq R c}.Infinite := h_inf
  obtain ⟨S, hS_sub, hS_card⟩ := h_inf'.exists_subset_card_eq (m + 2)
  have h_sum_le := sum_classFreq_le_one R hR S
  have h_sum_ge : ((S.card : ℝ) * (1 / ((m : ℝ) + 1))) ≤ ∑ c ∈ S, classFreq R c := by
    calc (S.card : ℝ) * (1 / ((m : ℝ) + 1))
        = ∑ _c ∈ S, (1 / ((m : ℝ) + 1)) := by simp
      _ ≤ ∑ c ∈ S, classFreq R c := Finset.sum_le_sum (fun c hc => hS_sub hc)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h_gt : 1 < (S.card : ℝ) * (1 / ((m : ℝ) + 1)) := by
    rw [hS_card]
    push_cast
    rw [mul_one_div, one_lt_div hm_pos]
    linarith
  linarith

private abbrev LargeTuple {s : ℕ} (F : Family s) (m : ℕ) :=
  (j : Fin s) → {c : Quotient (F j) // 1 / ((m : ℝ) + 1) ≤ classFreq (F j) c}

private def tupleReading {s : ℕ} {F : Family s} (a : Assignment F disk) {m : ℕ}
    (u : LargeTuple F m) : ℂ :=
  ∏ j : Fin s, (a j (u j).val : ℂ)

private def tupleMean {s : ℕ} (F : Family s) (w : ℕ → ℂ) {m : ℕ}
    (u : LargeTuple F m) : ℕ → ℂ :=
  mean fun n => if ∀ j, classAt (F j) n = (u j).val then w n else 0

private lemma same_iff_classAt_eq {s : ℕ} (F : Family s) (t n : ℤ) :
    same F t n ↔ ∀ j, classAt (F j) n = classAt (F j) t := by
  unfold same classAt
  constructor
  · intro h j
    exact Quotient.sound ((F j).symm (h j))
  · intro h j
    exact (F j).symm (Quotient.exact (h j))

private lemma tupleMean_converges {s : ℕ} (F : Family s) (w : ℕ → ℂ)
    (h : ∀ t, Converges (weightedClass F w t)) {m : ℕ} (u : LargeTuple F m) :
    Converges (tupleMean F w u) := by
  by_cases hex : ∃ t : ℤ, ∀ j, classAt (F j) t = (u j).val
  · rcases hex with ⟨t, ht⟩
    have heq : tupleMean F w u = weightedClass F w t := by
      ext N
      unfold tupleMean weightedClass mean
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      dsimp only
      have hiff : (∀ j, classAt (F j) n = (u j).val) ↔ same F t n := by
        rw [same_iff_classAt_eq]
        constructor
        · intro hn j; rw [hn j, ht j]
        · intro hn j; rw [hn j, ht j]
      by_cases hc : same F t n
      · rw [if_pos hc, if_pos (hiff.mpr hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (hiff.mp h'))]
    rw [heq]
    exact h t
  · refine ⟨0, ?_⟩
    have heq : tupleMean F w u = fun _ => 0 := by
      ext N
      unfold tupleMean mean
      have hsum : (∑ n ∈ Finset.Icc 1 N,
          if ∀ j, classAt (F j) n = (u j).val then w n else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro n _
        rw [if_neg]
        intro hn
        exact hex ⟨n, hn⟩
      rw [hsum, zero_div]
    rw [heq]
    exact tendsto_const_nhds

private lemma not_small_iff {s : ℕ} (F : Family s) (m : ℕ) (n : ℤ) :
    ¬ small F m n ↔ ∀ j, 1 / ((m : ℝ) + 1) ≤ classFreq (F j) (classAt (F j) n) := by
  unfold small
  push_neg
  rfl

private lemma truncated_eq_sum {s : ℕ} (F : Family s) (m : ℕ)
    [∀ j, Fintype {c : Quotient (F j) // 1 / ((m : ℝ) + 1) ≤ classFreq (F j) c}]
    (w : ℕ → ℂ) (a : Assignment F disk) (N : ℕ) :
    truncated w a m N =
      ∑ u : LargeTuple F m, tupleReading a u * tupleMean F w u N := by
  unfold truncated tupleMean mean
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hs : small F m n
  · rw [if_pos hs]
    symm
    apply Finset.sum_eq_zero
    intro u _
    have hnot : ¬ (∀ j, classAt (F j) n = (u j).val) := by
      intro hall
      have hns : ¬ small F m n := by
        rw [not_small_iff]
        intro j
        rw [hall j]
        exact (u j).property
      exact hns hs
    rw [if_neg hnot, mul_zero]
  · rw [if_neg hs]
    have hns := (not_small_iff F m n).mp hs
    let u₀ : LargeTuple F m := fun j => ⟨classAt (F j) n, hns j⟩
    rw [Finset.sum_eq_single u₀]
    · have hall : ∀ j, classAt (F j) n = (u₀ j).val := fun _ => rfl
      rw [if_pos hall]
      unfold tupleReading reading
      rw [mul_comm]
    · intro u _ hne
      have hnot : ¬ (∀ j, classAt (F j) n = (u j).val) := by
        intro hall
        apply hne
        funext j
        apply Subtype.ext
        exact (hall j).symm
      rw [if_neg hnot, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ u₀) hmem

private lemma converges_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ S, Converges (f i)) :
    Converges (fun N => ∑ i ∈ S, f i N) := by
  choose l hl using fun (i : S) => hf i.1 i.2
  refine ⟨∑ i : S, l i, ?_⟩
  have h1 : Tendsto (fun N => ∑ i : S, f i.1 N) atTop (𝓝 (∑ i : S, l i)) :=
    tendsto_sum_finset Finset.univ (fun i => f i.1) l (fun i _ => hl i)
  convert h1 using 1
  ext N
  exact (Finset.sum_attach S (fun i => f i N)).symm

private lemma converges_const_mul (c : ℂ) {z : ℕ → ℂ} (hz : Converges z) :
    Converges (fun N => c * z N) := by
  rcases hz with ⟨l, hl⟩
  exact ⟨c * l, hl.const_mul c⟩

theorem truncation_converges {s : ℕ} (F : Family s)
    (hf : HasClassFrequencies F) (w : ℕ → ℂ) (h : ∀ t, Converges (weightedClass F w t))
    (a : Assignment F disk) (m : ℕ) : Converges (truncated w a m) := by
  haveI : ∀ j, Fintype {c : Quotient (F j) // 1 / ((m : ℝ) + 1) ≤ classFreq (F j) c} :=
    fun j => (finite_large_classes (F j) (hf j) m).fintype
  have heq : truncated w a m =
      fun N => ∑ u : LargeTuple F m, tupleReading a u * tupleMean F w u N := by
    ext N
    exact truncated_eq_sum F m w a N
  rw [heq]
  apply converges_finset_sum Finset.univ
  intro u _
  exact converges_const_mul (tupleReading a u) (tupleMean_converges F w h u)

end StationaryWords.Returns.Classes
