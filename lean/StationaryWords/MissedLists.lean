-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem finite_union_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : ℕ} (E : Fin m → Set Ω)
    {p : ℝ} (hp : 0 ≤ p) (h : ∀ j, μ.real (E j) ≤ p) :
    μ.real (⋃ j, E j) ≤ (m : ℝ) * p := by
  have he : μ (⋃ j, E j) ≤ ENNReal.ofReal ((m : ℝ) * p) := by
    calc
      μ (⋃ j, E j) ≤ ∑' j, μ (E j) := measure_iUnion_le _
      _ = ∑ j, μ (E j) := tsum_fintype _
      _ ≤ ∑ _j : Fin m, ENNReal.ofReal p := by
        refine Finset.sum_le_sum ?_
        intro j _
        have hj := ENNReal.ofReal_le_ofReal (h j)
        change ENNReal.ofReal ((μ (E j)).toReal) ≤ ENNReal.ofReal p at hj
        rwa [ENNReal.ofReal_toReal (measure_ne_top μ (E j))] at hj
      _ = ENNReal.ofReal ((m : ℝ) * p) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ (m : ℝ) by positivity),
          ENNReal.ofReal_natCast]
  have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (by positivity)] at he'
  exact he'

private theorem subexponential_exp_bound (M : ℕ → ℕ)
    (hM : Tendsto (fun N => Real.log (M N + 1 : ℝ) / N) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N in atTop, (M N : ℝ) * (4 * Real.exp (-c * N)) ≤
      4 * Real.exp (-(c / 2)) ^ N := by
  have hlog : ∀ᶠ N in atTop, Real.log (M N + 1 : ℝ) / N < c / 2 :=
    hM.eventually (Iio_mem_nhds (half_pos hc))
  filter_upwards [hlog, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  have hpos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos
  have hlog' : Real.log (M N + 1 : ℝ) < c / 2 * N :=
    (div_lt_iff₀ hpos').mp hN
  have hcount : (M N : ℝ) ≤ Real.exp (c / 2 * N) := by
    have h := Real.exp_lt_exp.mpr hlog'
    rw [Real.exp_log (by positivity)] at h
    linarith
  calc
    (M N : ℝ) * (4 * Real.exp (-c * N)) ≤
        Real.exp (c / 2 * N) * (4 * Real.exp (-c * N)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 4 * Real.exp (-(c / 2)) ^ N := by
      rw [mul_left_comm, ← Real.exp_add, ← Real.exp_natCast_mul]
      rw [show c / 2 * (N : ℝ) + -c * N = (N : ℝ) * -(c / 2) by ring]

private theorem ae_eventually_of_geometric_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : ℕ → Set Ω)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (h : ∀ᶠ n in atTop, μ.real (E n) ≤ 4 * r ^ n) :
    ∀ᵐ y ∂μ, ∀ᶠ n in atTop, y ∉ E n := by
  have hnonneg : ∀ n, 0 ≤ μ.real (E n) := fun _ => ENNReal.toReal_nonneg
  have hgeom : Summable (fun n : ℕ => 4 * r ^ n) :=
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left 4
  have hs : Summable (fun n => μ.real (E n)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    rw [← summable_nat_add_iff N] at hgeom ⊢
    refine Summable.of_nonneg_of_le (fun n => hnonneg _) ?_ hgeom
    intro n
    exact hN (n + N) (by omega)
  have htsum : (∑' n, μ (E n)) = ENNReal.ofReal (∑' n, μ.real (E n)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hs]
    refine tsum_congr ?_
    intro n
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (E n))).symm
  apply ae_eventually_notMem
  rw [htsum]
  exact ENNReal.ofReal_ne_top

theorem missed_lists (hm : claimMissedpaths) : claimSubexponentialLists := by
  unfold claimMissedpaths at hm
  unfold claimSubexponentialLists
  intro k q μ hμ B M b A a hB hM hall
  have hdata : 3 ≤ k ∧ IsProbabilityMeasure μ := by
    obtain ⟨p, ν, _, hν, rfl⟩ := hμ
    have : IsProbabilityMeasure ν := hν.1
    exact ⟨p.hk, flatLaw_probability p ν⟩
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) hdata.1
  have : IsProbabilityMeasure μ := hdata.2
  have hfixed : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ y ∂μ, ∀ᶠ N in atTop, ∀ j,
        ‖listSum (A N j) (a N j) y‖ < ε * N := by
    intro ε hε
    let c : ℝ := ε ^ 2 / (4 * (k : ℝ) ^ 2 * B)
    have hc : 0 < c := by
      dsimp [c]
      positivity
    let E : ∀ N : ℕ, Fin (M N) → Set (Field k) :=
      fun N j => {y | ε * N ≤ ‖listSum (A N j) (a N j) y‖}
    let bad : ℕ → Set (Field k) := fun N => ⋃ j, E N j
    have hsingle (N : ℕ) (j : Fin (M N)) :
        μ.real (E N j) ≤ 4 * Real.exp (-c * N) := by
      have h := (hm k q μ hμ N B (b N j) (A N j) (a N j) hB
        (hall N j).1 (hall N j).2 ε hε).1
      have hid : -(ε ^ 2 * (N : ℝ)) / (4 * (k : ℝ) ^ 2 * B) = -c * N := by
        dsimp [c]
        ring
      rw [← hid]
      exact h
    have hunion (N : ℕ) :
        μ.real (bad N) ≤ (M N : ℝ) * (4 * Real.exp (-c * N)) :=
      finite_union_bound μ (E N) (by positivity) (hsingle N)
    have htail : ∀ᶠ N in atTop,
        μ.real (bad N) ≤ 4 * Real.exp (-(c / 2)) ^ N := by
      filter_upwards [subexponential_exp_bound M hM hc] with N hN
      exact (hunion N).trans hN
    have hr : Real.exp (-(c / 2)) < 1 := by
      simpa only [Real.exp_zero] using
        (Real.exp_lt_exp.mpr (show -(c / 2) < 0 by linarith))
    have hbad := ae_eventually_of_geometric_bound μ bad
      (Real.exp_pos _).le hr htail
    filter_upwards [hbad] with y hy
    filter_upwards [hy] with N hN
    intro j
    apply lt_of_not_ge
    intro hge
    apply hN
    change y ∈ ⋃ j, E N j
    exact Set.mem_iUnion.mpr ⟨j, hge⟩
  have hcountable : ∀ᵐ y ∂μ, ∀ m : ℕ, ∀ᶠ N in atTop, ∀ j,
      ‖listSum (A N j) (a N j) y‖ < (1 / ((m : ℝ) + 1)) * N := by
    rw [ae_all_iff]
    intro m
    exact hfixed (1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hcountable] with y hy
  intro ε hε
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
  filter_upwards [hy m] with N hN
  intro j
  exact (hN j).trans_le (mul_le_mul_of_nonneg_right hm'.le (Nat.cast_nonneg N))

end StationaryWords.Fields
