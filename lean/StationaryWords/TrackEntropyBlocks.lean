-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.TrackEntropy
open MeasureTheory Filter Topology
open scoped Classical

/-! Block entropy, comparison probabilities and stationarity.

The window at offset k starts at time k+1. All entropies use natural logs.
-/

abbrev Block (n : ℕ) := Fin n → Bool

def window (k n : ℕ) (x : Word) : Block n := Walks.block (Walks.forward x) (k+1) n

theorem measurable_window (k n : ℕ) : Measurable (window k n) := by
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply (((k+1+i.val : ℕ) : ℤ))

private theorem coord (x : Word) (k : ℕ) (i : ℤ) :
    S^[k] x i = x ((k : ℤ) + i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', S_apply, ih]
    push_cast
    rw [add_assoc]

variable {ν : Law} {n : ℕ}

private theorem window_prob (hs : Stationary ν) (k : ℕ) (u : Block n) :
    (ν : Measure Word).real {x | window k n x = u} = Walks.patternProb ν u := by
  have he : {x | window k n x = u} = S^[k] ⁻¹' {x | window 0 n x = u} := by
    have hw (x : Word) : window k n x = window 0 n (S^[k] x) := by
      funext i
      simp only [window, Walks.block, Walks.forward, coord]
      congr 1
      omega
    ext x
    exact (congrArg (· = u) (hw x)).to_iff
  rw [he]
  exact (hs.iterate k).measureReal_preimage
    (measurableSet_eq_fun (measurable_window 0 n) measurable_const).nullMeasurableSet

private theorem window_integrable (ν : Law) (k : ℕ) (f : Block n → ℝ) :
    Integrable (fun x => f (window k n x)) (ν : Measure Word) :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable
    (measurable_window k n).aemeasurable).mp Integrable.of_finite

private theorem window_integral (hs : Stationary ν) (k : ℕ) (f : Block n → ℝ) :
    (∫ x, f (window k n x) ∂(ν : Measure Word)) =
      ∑ u, Walks.patternProb ν u * f u := by
  rw [← integral_map (measurable_window k n).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply (measurable_window k n)
    (measurableSet_singleton u)]
  exact congrArg (· * f u) (window_prob hs k u)

private theorem pattern_sum (hs : Stationary ν) (n : ℕ) :
    (∑ u : Block n, Walks.patternProb ν u) = 1 := by
  simpa using (window_integral hs 0 (fun _ : Block n => (1 : ℝ))).symm

/- The slack q - p is summed over *all* words, including those with p = 0. -/
private lemma comparison {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : 0 < p → 0 < q ∧ -Real.log q ≤ c) :
    Real.negMulLog p ≤ p * c + (q - p) := by
  rcases hp.eq_or_lt with he|hp
  · simpa [← he, Real.negMulLog] using hq
  obtain ⟨hq', hcost⟩ := hc hp
  have h := Real.log_le_sub_one_of_pos (div_pos hq' hp)
  rw [Real.log_div hq'.ne' hp.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub p (q / p), mul_div_cancel₀ _ hp.ne'] at hm
  unfold Real.negMulLog
  linarith [mul_le_mul_of_nonneg_left hcost hp.le]

/-- A comparison law only needs to be positive on the support of the block law. -/
theorem entropy_le_cost (hs : Stationary ν) (k : ℕ) (q c : Block n → ℝ)
    (hq : ∀ u, 0 ≤ q u) (hq₁ : ∑ u, q u = 1)
    (hc : ∀ u, 0 < Walks.patternProb ν u → 0 < q u ∧ -Real.log (q u) ≤ c u) :
    Walks.blockEntropy ν n ≤ ∫ x, c (window k n x) ∂(ν : Measure Word) := by
  rw [window_integral hs]
  calc
    _ ≤ ∑ u : Block n, (Walks.patternProb ν u * c u + (q u - Walks.patternProb ν u)) :=
      Finset.sum_le_sum fun u _ => comparison measureReal_nonneg (hq u) (hc u)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq₁, pattern_sum hs,
      sub_self, add_zero]

private def info (ν : Law) {n : ℕ} (u : Block n) : ℝ := -Real.log (Walks.patternProb ν u)

private theorem integral_info (hs : Stationary ν) (k n : ℕ) :
    (∫ x, info ν (window k n x) ∂(ν : Measure Word)) = Walks.blockEntropy ν n := by
  rw [window_integral hs]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [info, Real.negMulLog, neg_mul, mul_neg]

/-- Compare with the product of the two marginal laws. -/
theorem entropy_subadditive (hs : Stationary ν) : Subadditive (Walks.blockEntropy ν) := by
  intro m n
  let a (u : Block (m+n)) : Block m := fun i => u (Fin.castAdd n i)
  let b (u : Block (m+n)) : Block n := fun i => u (Fin.natAdd m i)
  have ha (x : Word) : a (window 0 (m+n) x) = window 0 m x := rfl
  have hb (x : Word) : b (window 0 (m+n) x) = window m n x := by
    funext i
    simp only [b, window, Walks.block, Walks.forward, Fin.val_natAdd]
    congr 2
    omega
  let q (u : Block (m+n)) := Walks.patternProb ν (a u) * Walks.patternProb ν (b u)
  let c (u : Block (m+n)) := info ν (a u) + info ν (b u)
  have hq₁ : ∑ u, q u = 1 := by
    rw [← (Fin.appendEquiv m n).sum_comp q, Fintype.sum_prod_type]
    have he (u : Block m) (v : Block n) : q (Fin.appendEquiv m n (u,v)) =
        Walks.patternProb ν u * Walks.patternProb ν v := by
      have hea : a (Fin.appendEquiv m n (u,v)) = u := funext (Fin.append_left u v)
      have heb : b (Fin.appendEquiv m n (u,v)) = v := funext (Fin.append_right u v)
      unfold q
      rw [hea, heb]
    simp only [he, ← Finset.mul_sum, pattern_sum hs, mul_one]
  have hc (u : Block (m+n)) (hu : 0 < Walks.patternProb ν u) :
      0 < q u ∧ -Real.log (q u) ≤ c u := by
    have ha' : 0 < Walks.patternProb ν (a u) := by
      rw [← window_prob hs 0]
      rw [← window_prob hs 0] at hu
      exact hu.trans_le (measureReal_mono fun x hx =>
        (ha x).symm.trans (congrArg a hx))
    have hb' : 0 < Walks.patternProb ν (b u) := by
      rw [← window_prob hs m]
      rw [← window_prob hs 0] at hu
      exact hu.trans_le (measureReal_mono fun x hx =>
        (hb x).symm.trans (congrArg b hx))
    refine ⟨mul_pos ha' hb', ?_⟩
    simp only [q, c, info, Real.log_mul ha'.ne' hb'.ne', neg_add]
    exact le_rfl
  refine (entropy_le_cost hs 0 q c (fun _ =>
    mul_nonneg measureReal_nonneg measureReal_nonneg) hq₁ hc).trans_eq ?_
  simp only [c, ha, hb]
  rw [integral_add (window_integrable ν 0 (info ν (n := m)))
    (window_integrable ν m (info ν (n := n))), integral_info hs, integral_info hs]

theorem rate_nonneg (ν : Law) (n : ℕ) : 0 ≤ Walks.blockEntropy ν n / n :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one) (Nat.cast_nonneg _)

theorem rate_bddBelow (ν : Law) :
    BddBelow (Set.range fun n : ℕ => Walks.blockEntropy ν n / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact rate_nonneg ν n

end StationaryWords.Shift.TrackEntropy
