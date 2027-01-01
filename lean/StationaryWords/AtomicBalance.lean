-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset

theorem atomic_balance (u : ℕ → ℝ) (A E η : ℝ) (p q : ℕ)
    (hpq : p < q) (hmod : p % 4 = 1 ∧ q % 4 = 1)
    (_hE : 0 ≤ E) (hη : 0 ≤ η) (hsmall : 2 * E * p ≤ η * q)
    (hb : ∀ k < p, |u k| ≤ E) (ha : |A| ≤ E)
    (hfour : ∀ k : ℕ, p + 4*k + 3 < q →
      |u (p+4*k) + u (p+4*k+1) + u (p+4*k+2) + u (p+4*k+3) - 4*A| ≤ 4*η) :
    |(∑ k ∈ Finset.range q, u k) - q * A| ≤ 2*η*q := by
  have init : |(∑ i ∈ range p, u i) - (p : ℝ) * A| ≤ 2 * E * p := by
    have hx : |∑ i ∈ range p, u i| ≤ (p : ℝ)*E := by
      rw [← Real.norm_eq_abs]
      have h := norm_sum_le_of_le (range p) (f := u) (n := fun _ => E)
        (fun i hi => (Real.norm_eq_abs _).le.trans (hb i (mem_range.mp hi)))
      simpa [nsmul_eq_mul] using h
    have hy : |(p : ℝ)*A| ≤ (p : ℝ)*E := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left ha (by positivity)
    refine (abs_sub _ _).trans ?_
    linarith
  have hsum (k : ℕ) (hk : p+4*k ≤ q) :
      |(∑ i ∈ range (p+4*k), u i) - ((p+4*k : ℕ) : ℝ) * A| ≤
        2 * E * p + (4*k : ℝ) * η := by
    induction k with
    | zero => simpa using init
    | succ k ih =>
      have h1 := abs_le.mp (ih (by omega))
      have h2 := abs_le.mp (hfour k (by omega))
      rw [show p+4*(k+1) = p+4*k+3+1 by omega, sum_range_succ,
        sum_range_succ (n := p+4*k+2), sum_range_succ (n := p+4*k+1),
        sum_range_succ (n := p+4*k)]
      push_cast at h1 ⊢
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : p+4*((q-p)/4) = q := by omega
  have hh := hsum _ he.le
  rw [he] at hh
  have hk : 4 * (((q-p)/4 : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (show 4*((q-p)/4) ≤ q by omega)
  exact hh.trans (by linarith [mul_le_mul_of_nonneg_right hk hη])

end StationaryWords.Shift
