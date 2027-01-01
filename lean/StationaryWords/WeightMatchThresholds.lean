-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchTypical
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! Deterministic decreasing bounds for almost sure convergence. -/

private lemma cutoff {ν : Law} [IsProbabilityMeasure ν] {f : ℕ → Name → ℝ}
    (hm : ∀ n, Measurable (f n)) (h : ∀ᵐ z ∂ν, Tendsto (fun n => f n z) atTop (𝓝 0))
    (k : ℕ) : ∃ J : ℕ,
      ν {z | ∃ n ≥ J, (1/2:ℝ)^k < f n z} ≤ ((2:ℝ≥0∞)⁻¹)^k := by
  let E := fun J : ℕ => {z | ∃ n ≥ J, (1/2:ℝ)^k < f n z}
  have he (J : ℕ) : MeasurableSet (E J) := by
    simp only [E, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun n =>
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const (hm n))
  have hd : Antitone E := by
    rintro i j hij z ⟨n,hn,hz⟩
    exact ⟨n,hij.trans hn,hz⟩
  have hz : ν (⋂ J, E J) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with z hz hmem
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually_lt_const
      (by positivity : (0:ℝ) < (1/2:ℝ)^k))
    obtain ⟨n,hn,hzn⟩ := mem_iInter.mp hmem N
    exact (hN n hn).not_ge hzn.le
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (he n).nullMeasurableSet)
    hd ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  obtain ⟨N,hN⟩ := (ht.eventually_lt_const
    (pos_iff_ne_zero.mpr (pow_ne_zero k (by simp : (2:ℝ≥0∞)⁻¹ ≠ 0)))).exists
  exact ⟨N,hN.le⟩

theorem thresholds {ν : Law} [IsProbabilityMeasure ν] {f : ℕ → Name → ℝ}
    (hm : ∀ n, Measurable (f n)) (h : ∀ᵐ z ∂ν, Tendsto (fun n => f n z) atTop (𝓝 0)) :
    ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ Antitone b ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᵐ z ∂ν, ∀ᶠ j in atTop, f j z ≤ b j := by
  choose J hJ using cutoff hm h
  let E := fun k => {z | ∃ n ≥ J k, (1/2:ℝ)^k < f n z}
  have hs : (∑' k, ν (E k)) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun k : ℕ => ((2:ℝ≥0∞)⁻¹)^k) hJ) ?_
    rw [ENNReal.tsum_geometric]
    exact lt_top_iff_ne_top.mpr (by simp)
  have hex (n : ℕ) : ∃ k : ℕ, n < J k + k := ⟨n+1, by omega⟩
  let m := fun n => Nat.find (hex n)
  have mono : Monotone m := by
    intro x y hxy
    exact Nat.find_min' (hex x) (hxy.trans_lt (Nat.find_spec (hex y)))
  have mt : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (∑ i ∈ Finset.range k, (J i+i))] with n hn
    by_contra! hl
    have hh := Finset.single_le_sum (f := fun i => J i + i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr hl)
    exact (Nat.find_spec (hex n)).not_ge (hh.trans hn)
  let r := fun n => m n - 1
  have rt : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [mt.eventually (eventually_ge_atTop (k+1))] with n hn
    unfold r
    omega
  refine ⟨fun j => (1/2:ℝ)^r j, fun j => by positivity, ?_,
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp rt, ?_⟩
  · intro i j hij
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right (mono hij) 1)
  · filter_upwards [ae_eventually_notMem hs] with z hz
    filter_upwards [rt.eventually hz, mt.eventually (eventually_gt_atTop 0)] with j hj hj'
    apply le_of_not_gt
    intro hbad
    have hle : J (r j) + r j ≤ j :=
      le_of_not_gt (Nat.find_min (hex j) (show r j < m j by unfold r; omega))
    exact hj ⟨j, by omega, hbad⟩

end StationaryWords.Walks.WeightMatch
