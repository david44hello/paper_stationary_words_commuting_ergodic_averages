-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.AtomicRecurrence
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset

def AtomicGeneric (a : Word) (ν : Law) : Prop :=
  ∀ f : Word → ℝ, Continuous f →
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, f (S^[n] a))
      atTop (𝓝 (∫ x, f x ∂(ν : Measure Word)))

def AtomicMoments (ν : Law) (ρ : ProbabilityMeasure Circle) : Prop :=
  ∀ j : ℤ, (∫ t : Circle, (t : ℂ) ^ j ∂(ρ : Measure Circle)) =
    ∫ x : Word, (sign (x 0) : ℂ) * (sign (x j) : ℂ) ∂(ν : Measure Word)

def atomicObs (d : ℕ) (x : Word) : ℝ := sign (x 1) * sign (x (1+d))

theorem atomicObs_cont (d : ℕ) : Continuous (atomicObs d) := by
  have hs : Continuous sign := continuous_of_discreteTopology
  exact (hs.comp (continuous_apply _)).mul (hs.comp (continuous_apply _))

theorem atomicObs_eval (a : Word) (d n : ℕ) :
    atomicObs d (S^[n] a) = sign (a ((n+1 : ℕ) : ℤ)) * sign (a ((d+n+1 : ℕ) : ℤ)) := by
  simp only [atomicObs, atomic_iterate, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℤ) + (1 + d) = d+n+1 by omega]

theorem atomicObs_compare (a : Word) (d n : ℕ) (s : ℝ) (hs : |s| = 1) :
    1 - s^d * atomicObs d (S^[n] a) ≤
      ‖(s : ℂ)^n * atomicWeight a n - (s : ℂ)^(d+n) * atomicWeight a (d+n)‖ := by
  rw [atomicObs_eval, Nat.add_comm d n, pow_add, mul_assoc, ← mul_sub, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, hs, one_pow, one_mul]
  simp only [atomicWeight, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  cases he : a ((n+1 : ℕ) : ℤ)
  · simp only [sign, Bool.false_eq_true, ↓reduceIte]
    refine le_trans ?_ (neg_le_abs _)
    linarith
  · simp only [sign, ↓reduceIte, one_mul]
    exact le_abs_self _

variable {ν : Law} {ρ : ProbabilityMeasure Circle} {p q : ℕ → ℕ} {a : Word}

theorem AtomicMoments.obs (hm : AtomicMoments ν ρ) (hν : Stationary ν) (d : ℕ) (s : ℝ) :
    (∫ z : Circle, ((s : ℂ) * (z : ℂ))^d ∂(ρ : Measure Circle)).re =
      s^d * ∫ x, atomicObs d x ∂(ν : Measure Word) := by
  let F : Word → ℝ := fun x => sign (x 0) * sign (x d)
  have hs : Continuous sign := continuous_of_discreteTopology
  have hF : Continuous F := (hs.comp (continuous_apply _)).mul (hs.comp (continuous_apply _))
  have hi : (∫ x, F x ∂(ν : Measure Word)) =
      ∫ x, atomicObs d x ∂(ν : Measure Word) := by
    have h := integral_map (μ := (ν : Measure Word)) hν.measurable.aemeasurable hF.aestronglyMeasurable
    rw [hν.map_eq] at h
    simpa [F, S_apply, atomicObs] using h
  have hpow := hm (d : ℤ)
  simp only [zpow_natCast] at hpow
  have hm' : (∫ t : Circle, (t : ℂ)^d ∂(ρ : Measure Circle)) =
      Complex.ofReal (∫ x, F x ∂(ν : Measure Word)) := by
    rw [hpow, ← integral_complex_ofReal]
    simp only [F, Complex.ofReal_mul]
  simp only [mul_pow, integral_const_mul, hm', hi, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem AtomicGeneric.lower (hg : AtomicGeneric a ν) (d : ℕ) (s : ℝ) (hs : |s| = 1)
    (C : ℝ) (hb : ∀ δ : ℝ, C < δ → ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range N, ‖(s : ℂ)^n * atomicWeight a n -
        (s : ℂ)^(d+n) * atomicWeight a (d+n)‖) ≤ δ * N) :
    1 - C ≤ s^d * ∫ x, atomicObs d x ∂(ν : Measure Word) := by
  have ht := (hg (atomicObs d) (atomicObs_cont d)).const_mul (s^d)
  by_contra! hlt
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (show C < 1 - s^d * ∫ x, atomicObs d x ∂(ν : Measure Word) by linarith)
  have hfin : ∀ᶠ N : ℕ in atTop, 1 - δ ≤
      s^d * ((N : ℝ)⁻¹ * ∑ n ∈ range N, atomicObs d (S^[n] a)) := by
    filter_upwards [hb δ hδ, eventually_gt_atTop 0] with N hn hN
    have he := (sum_le_sum (s := range N) (fun n _ => atomicObs_compare a d n s hs)).trans hn
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum] at he
    rw [mul_left_comm, le_inv_mul_iff₀ (by positivity)]
    linarith
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds ht hfin
  linarith

theorem AtomicStarts.moment_lower (ha : AtomicStarts p q a) (h : AtomicData p q)
    (hν : Stationary ν) (hg : AtomicGeneric a ν) (hm : AtomicMoments ν ρ) (j k : ℕ) :
    1 - 4 * atomicTail q j ≤
      (∫ z : Circle, (z : ℂ) ^ (2 * atomicLen q j * k) ∂(ρ : Measure Circle)).re := by
  have he := hm.obs hν (2 * atomicLen q j * k) 1
  simp only [Complex.ofReal_one, one_mul] at he
  rw [he]
  simpa only [one_pow, one_mul] using hg.lower (2 * atomicLen q j * k) 1 (by simp)
    (4 * atomicTail q j) (fun δ hδ => by
      simpa only [Complex.ofReal_one, one_pow, one_mul] using ha.discrepancy h j hδ k)

theorem AtomicStarts.negative_lower (ha : AtomicStarts p q a) (h : AtomicData p q)
    (hν : Stationary ν) (hg : AtomicGeneric a ν) (hm : AtomicMoments ν ρ) (k : ℕ) :
    1 - 4 * atomicTail q 0 ≤
      (∫ z : Circle, (-(z : ℂ)) ^ k ∂(ρ : Measure Circle)).re := by
  have he := hm.obs hν k (-1)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at he
  rw [he]
  exact hg.lower k (-1) (by simp) (4 * atomicTail q 0) (fun δ hδ => by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using ha.alternating h k hδ)


end StationaryWords.Shift
