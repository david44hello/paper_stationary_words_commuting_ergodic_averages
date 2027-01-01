-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Shift
public import StationaryWords.Walks
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal unitInterval

private theorem pathValue_at_zero (a z : Word) (N : ℕ) :
    pathValue a z N 0 = 0 := by
  have hzero : ((0 : I) : ℝ) = 0 := rfl
  have hempty : Finset.Icc (1 : ℕ) 0 = ∅ :=
    Finset.Icc_eq_empty_of_lt (by decide)
  simp [pathValue, hzero, hempty]

private theorem prefix_sum_bound (v : ℕ → ℝ) (hv : ∀ j, |v j| ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) :
    |(∑ j ∈ Finset.Icc 1 n, v j) - (∑ j ∈ Finset.Icc 1 m, v j)| ≤
      (n : ℝ) - (m : ℝ) := by
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨h₁, h₂.trans hmn⟩
  let D := Finset.Icc 1 n \ Finset.Icc 1 m
  have hsum : (∑ j ∈ D, v j) + (∑ j ∈ Finset.Icc 1 m, v j) =
      ∑ j ∈ Finset.Icc 1 n, v j :=
    Finset.sum_sdiff hsub
  have hcard : D.card = n - m := by
    unfold D
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
    omega
  rw [← hsum, add_sub_cancel_right]
  calc
    |∑ j ∈ D, v j| ≤ ∑ j ∈ D, |v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ D, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => hv j
    _ = (D.card : ℝ) := by simp
    _ = (n : ℝ) - (m : ℝ) := by
      rw [hcard, Nat.cast_sub hmn]

private theorem pathValue_bound_of_le (a z : Word) {N : ℕ} (hN : 0 < N)
    {s t : I} (hst : s ≤ t) :
    |pathValue a z N t - pathValue a z N s| ≤ dist s t + 1 / (N : ℝ) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  have hfloor : ⌊(s : ℝ) * N⌋₊ ≤ ⌊(t : ℝ) * N⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hst' hNr.le)
  have hbound :
      (⌊(t : ℝ) * N⌋₊ : ℝ) - (⌊(s : ℝ) * N⌋₊ : ℝ) ≤
        ((t : ℝ) - (s : ℝ)) * N + 1 := by
    have ht := Nat.floor_le (mul_nonneg t.property.1 hNr.le)
    have hs := Nat.lt_floor_add_one ((s : ℝ) * N)
    linarith only [ht, hs]
  have hdist : dist s t = (t : ℝ) - (s : ℝ) := by
    rw [dist_comm]
    change dist (t : ℝ) (s : ℝ) = _
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst')]
  let v : ℕ → ℝ := fun j => sign (a (j : ℤ)) * sign (z (j : ℤ))
  have hv : ∀ j, |v j| ≤ 1 := by
    intro j
    dsimp only [v]
    cases a (j : ℤ) <;> cases z (j : ℤ) <;> norm_num [sign]
  unfold pathValue
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hNr), hdist]
  calc
    _ ≤ (N : ℝ)⁻¹ * (((t : ℝ) - (s : ℝ)) * N + 1) :=
      mul_le_mul_of_nonneg_left
        ((prefix_sum_bound v hv hfloor).trans hbound)
        (inv_nonneg.mpr hNr.le)
    _ = (t : ℝ) - (s : ℝ) + 1 / (N : ℝ) := by
      rw [mul_add, mul_left_comm, inv_mul_cancel₀ hNr.ne']
      simp [one_div]

private theorem pathValue_bound (a z : Word) {N : ℕ} (hN : 0 < N)
    (s t : I) :
    |pathValue a z N t - pathValue a z N s| ≤ dist s t + 1 / (N : ℝ) := by
  rcases le_total s t with hst | hts
  · exact pathValue_bound_of_le a z hN hst
  · rw [abs_sub_comm, dist_comm]
    exact pathValue_bound_of_le a z hN hts

theorem limit_lipschitz {a z : Word} {f : I → ℝ} (h : PathLimit a z f) :
    f 0 = 0 ∧ LipschitzWith 1 f := by
  obtain ⟨φ, hφ, hlim⟩ := h
  have hpt (x : I) :
      Tendsto (fun i => pathValue a z (φ i) x) atTop (𝓝 (f x)) :=
    hlim.tendsto_at x
  constructor
  · have hz := hpt 0
    simp only [pathValue_at_zero] at hz
    exact tendsto_nhds_unique hz tendsto_const_nhds
  · have htop : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hreal : Tendsto (fun i => (φ i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp htop
    have herr : Tendsto (fun i => 1 / (φ i : ℝ)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp hreal
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]
    have hc : Tendsto (fun _ : ℕ => dist s t) atTop (𝓝 (dist s t)) :=
      tendsto_const_nhds
    have hu := hc.add herr
    rw [add_zero] at hu
    refine le_of_tendsto_of_tendsto ((hpt t).sub (hpt s)).abs hu ?_
    filter_upwards [htop.eventually (eventually_gt_atTop 0)] with i hi
    exact pathValue_bound a z hi s t

end StationaryWords.Shift
