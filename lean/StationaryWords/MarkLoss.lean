-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Markers
public import StationaryWords.Suspension
public import StationaryWords.Odometer
public import StationaryWords.Schedule
public import StationaryWords.NameOrbit
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
namespace Markers

private def cutSite (t : ℤ) : Set Word := {c | c t = true}

private theorem measurableSet_cutSite (t : ℤ) :
    MeasurableSet (cutSite t) := by
  have hm : Measurable (fun c : Word => c t) := measurable_pi_apply t
  exact hm (measurableSet_singleton true)

private theorem cutSite_real {ν : Law} (h : Stationary ν) (t : ℤ) :
    (ν : Measure Word).real (cutSite t) =
      (ν : Measure Word).real (cutSite 0) := by
  have hp : MeasurePreserving S (ν : Measure Word) (ν : Measure Word) := h
  have step (j : ℤ) :
      (ν : Measure Word).real (cutSite (1 + j)) =
        (ν : Measure Word).real (cutSite j) := by
    have he : cutSite (1 + j) = S ⁻¹' cutSite j := by
      ext c
      change c (1 + j) = true ↔ S c j = true
      rw [S_apply]
    have hm : (ν : Measure Word) (cutSite (1 + j)) =
        (ν : Measure Word) (cutSite j) := by
      rw [he, ← Measure.map_apply hp.measurable (measurableSet_cutSite j),
        hp.map_eq]
    exact congrArg ENNReal.toReal hm
  have fwd (j : ℤ) (n : ℕ) :
      (ν : Measure Word).real (cutSite ((n : ℤ) + j)) =
        (ν : Measure Word).real (cutSite j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n.succ : ℤ) + j = 1 + ((n : ℤ) + j) by omega,
        step, ih]
  have ht := fwd t (-t).toNat
  rw [show ((-t).toNat : ℤ) + t = (t.toNat : ℤ) + 0 by omega] at ht
  exact ht.symm.trans (fwd 0 t.toNat)

private theorem cut_indicator_integral (ν : Law) {A : Set Word}
    (hA : MeasurableSet A) :
    (∫ c, A.indicator (fun _ => (1 : ℝ)) c ∂(ν : Measure Word)) =
      (ν : Measure Word).real A := by
  rw [integral_indicator hA, setIntegral_const]
  simp

private def cutCount (n : ℕ) (c : Word) : ℝ :=
  ∑ r ∈ Finset.range n,
    (cutSite (-(r : ℤ))).indicator (fun _ => (1 : ℝ)) c

private theorem cutCount_integral {ν : Law} (h : Stationary ν) (n : ℕ) :
    Integrable (cutCount n) (ν : Measure Word) ∧
    (∫ c, cutCount n c ∂(ν : Measure Word)) =
      (n : ℝ) * (ν : Measure Word).real (cutSite 0) := by
  induction n with
  | zero =>
    constructor
    · have he : cutCount 0 = fun _ : Word => (0 : ℝ) := by
        funext c
        simp [cutCount]
      rw [he]
      exact integrable_const (0 : ℝ)
    · simp [cutCount]
  | succ n ih =>
    have hf : Integrable
        ((cutSite (-(n : ℤ))).indicator (fun _ => (1 : ℝ)))
        (ν : Measure Word) :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_cutSite _)
    have he : cutCount (n + 1) = fun c =>
        cutCount n c +
          (cutSite (-(n : ℤ))).indicator (fun _ => (1 : ℝ)) c := by
      funext c
      simp only [cutCount, Finset.sum_range_succ]
    rw [he]
    refine ⟨ih.1.add hf, ?_⟩
    rw [integral_add ih.1 hf, ih.2,
      cut_indicator_integral ν (measurableSet_cutSite (-(n : ℤ))),
      cutSite_real h (-(n : ℤ)), Nat.cast_succ, add_mul, one_mul]

private theorem gap_excludes {M : ℕ} {c : Word} (hc : spaced M c)
    {r s : ℕ} (hrs : r < s) (hs : s < M)
    (hcut : c (-(s : ℤ)) = true) :
    c (-(r : ℤ)) = false := by
  obtain ⟨d, hd, _, _, hn⟩ := (hc (-(s : ℤ))).2 hcut
  have hf := hn (s - r) (by omega) (by omega)
  rwa [show -(s : ℤ) + ((s - r : ℕ) : ℤ) = -(r : ℤ) by omega] at hf

private theorem cutCount_le_one {M : ℕ} {c : Word} (hc : spaced M c) :
    cutCount M c ≤ 1 := by
  by_cases hex : ∃ r : ℕ, r < M ∧ c (-(r : ℤ)) = true
  · obtain ⟨r, hr, hcr⟩ := hex
    unfold cutCount
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
    · have hmem : c ∈ cutSite (-(r : ℤ)) := hcr
      simp [Set.indicator, hmem]
    · intro s hs hne
      have hnot : c ∉ cutSite (-(s : ℤ)) := by
        change ¬ c (-(s : ℤ)) = true
        intro hcs
        rcases lt_or_gt_of_ne hne with hsr | hrs
        · have he := gap_excludes hc hsr hr hcr
          simp [hcs] at he
        · have he := gap_excludes hc hrs (Finset.mem_range.mp hs) hcs
          simp [hcr] at he
      simp [Set.indicator, hnot]
  · have hz : cutCount M c = 0 := by
      unfold cutCount
      apply Finset.sum_eq_zero
      intro r hr
      have hn : c ∉ cutSite (-(r : ℤ)) :=
        fun hcr => hex ⟨r, Finset.mem_range.mp hr, hcr⟩
      simp [Set.indicator, hn]
    rw [hz]
    exact zero_le_one

private def cutEvent (k : ℕ) : Set Word :=
  {c | ∃ r : ℕ, r < k ∧ c (-(r : ℤ)) = true}

private theorem measurableSet_cutEvent (k : ℕ) :
    MeasurableSet (cutEvent k) := by
  have he : cutEvent k = ⋃ r : ℕ, ⋃ (_ : r < k), cutSite (-(r : ℤ)) := by
    ext c
    simp [cutEvent, cutSite]
  rw [he]
  exact MeasurableSet.iUnion fun r =>
    MeasurableSet.iUnion fun _ => measurableSet_cutSite _

private theorem cutEvent_le_count (k : ℕ) (c : Word) :
    (cutEvent k).indicator (fun _ => (1 : ℝ)) c ≤ cutCount k c := by
  have hn (r : ℕ) (_hr : r ∈ Finset.range k) :
      0 ≤ (cutSite (-(r : ℤ))).indicator (fun _ => (1 : ℝ)) c := by
    by_cases hmem : c ∈ cutSite (-(r : ℤ)) <;>
      simp [Set.indicator, hmem]
  unfold cutCount
  by_cases hc : c ∈ cutEvent k
  · rw [Set.indicator_of_mem hc]
    obtain ⟨r, hr, hcr⟩ := hc
    have hmem : c ∈ cutSite (-(r : ℤ)) := hcr
    have hsum := Finset.single_le_sum hn (Finset.mem_range.mpr hr)
    rw [Set.indicator_of_mem hmem] at hsum
    exact hsum
  · simp only [Set.indicator, if_neg hc]
    exact Finset.sum_nonneg hn

end Markers
open Markers
theorem cut_loss {ν : Law} (h : Stationary ν) {M : ℕ} (hM : 0 < M)
    (hs : ∀ᵐ c ∂(ν : Measure Word), spaced M c) (k : ℕ) :
    (ν : Measure Word).real {c | ∃ r : ℕ, r < k ∧ c (-(r : ℤ)) = true} ≤ (k:ℝ) / M := by
  have hIM := cutCount_integral h M
  have hbound : (M : ℝ) * (ν : Measure Word).real (cutSite 0) ≤ 1 := by
    have hae : cutCount M ≤ᵐ[(ν : Measure Word)] (fun _ => (1 : ℝ)) := by
      filter_upwards [hs] with c hc
      exact cutCount_le_one hc
    have hi := integral_mono_ae hIM.1 (integrable_const (1 : ℝ)) hae
    rw [hIM.2] at hi
    simpa using hi
  have hIk := cutCount_integral h k
  have hind : Integrable ((cutEvent k).indicator (fun _ => (1 : ℝ)))
      (ν : Measure Word) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_cutEvent k)
  have hloss := integral_mono hind hIk.1 (cutEvent_le_count k)
  rw [cut_indicator_integral ν (measurableSet_cutEvent k), hIk.2] at hloss
  change (ν : Measure Word).real (cutEvent k) ≤ (k : ℝ) / M
  refine hloss.trans ?_
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hMr]
  calc
    (k : ℝ) * (ν : Measure Word).real (cutSite 0) * M =
        (k : ℝ) * ((M : ℝ) * (ν : Measure Word).real (cutSite 0)) := by ring
    _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg k)
    _ = (k : ℝ) := mul_one _

end StationaryWords.Shift
