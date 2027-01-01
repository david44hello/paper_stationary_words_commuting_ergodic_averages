-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
public import StationaryWords.WeightDistance
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.DistanceProof
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

private lemma block_shift_iterate (z : Name) (n l : ℕ) :
    block (forward (shift^[n] z)) 1 l = block (forward z) (n + 1) l := by
  funext i
  change (nameShift^[n] z) ((1 + i.val : ℕ) : ℤ) =
    z ((n + 1 + i.val : ℕ) : ℤ)
  simp only [nameShift_iterate, Nat.cast_add, add_assoc]

private lemma sum_range_succ_eq_Icc (v : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, v (n + 1)) = ∑ n ∈ Finset.Icc 1 N, v n := by
  refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro n _
    rfl

private lemma pattern_frequency_ae (ν : Law) [IsProbabilityMeasure ν]
    (he : Ergodic shift ν) (l : ℕ) (u : Fin l → Bool) :
    ∀ᵐ z ∂ν, Tendsto
      (mean fun n => if block (forward z) n l = u then 1 else 0)
      atTop (𝓝 (patternProb ν u)) := by
  let s : Set Name := {z | block (forward z) 1 l = u}
  have hs : MeasurableSet s := by
    have hm : Measurable (fun z : Name => block (forward z) 1 l) := by
      apply Measurable.of_eval
      intro i
      exact measurable_pi_apply ((1 + i.val : ℕ) : ℤ)
    exact hm (measurableSet_singleton u)
  let g : Name → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hg : Integrable g ν := (integrable_const (1 : ℝ)).indicator hs
  have hint : (∫ z, g z ∂ν) = patternProb ν u := by
    change (∫ z, s.indicator (fun _ => (1 : ℝ)) z ∂ν) = ν.real s
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  have heval (z : Name) (n : ℕ) :
      g (shift^[n] z) =
        if block (forward z) (n + 1) l = u then (1 : ℝ) else 0 := by
    by_cases h : block (forward z) (n + 1) l = u <;>
      simp [g, s, Set.indicator, block_shift_iterate, h]
  have hbir := he.ae_tendsto_birkhoffAverage hg
  rw [hint] at hbir
  filter_upwards [hbir] with z hz
  refine hz.congr' (Eventually.of_forall fun N => ?_)
  have hsum : birkhoffSum shift g N z =
      ∑ n ∈ Finset.Icc 1 N, if block (forward z) n l = u then (1 : ℝ) else 0 := by
    rw [← sum_range_succ_eq_Icc
      (fun n => if block (forward z) n l = u then (1 : ℝ) else 0) N]
    simp only [birkhoffSum, heval]
  simp only [birkhoffAverage, Pi.smul_apply, hsum, smul_eq_mul, mean,
    div_eq_mul_inv, mul_comm]

theorem proveTypicalNames : targetTypicalNames := by
  intro ν hν he
  letI : IsProbabilityMeasure ν := hν
  unfold TypicalNames Generic
  refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun u => ?_
  exact pattern_frequency_ae ν he l u

end StationaryWords.Walks.DistanceProof
