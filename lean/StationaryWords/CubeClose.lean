-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CubeIndependent
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {R : ℝ} {ν : Measure Signs}

theorem embedded_generic (hR : 1 ≤ R) (a : Signs) (ha : Generic ν a) :
    Generic (ν.map (signEmbedding hR)) (signEmbedding hR a) := by
  have := ha.1
  have hm := (embed_measurable hR).measurable
  have hc : Continuous (signEmbedding hR) := by
    apply continuous_pi
    intro i
    exact (continuous_of_discreteTopology (f := fun b : Bool =>
      (⟨sign b, by simpa [Metric.mem_closedBall] using hR⟩ : Disk R))).comp (continuous_apply i)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr ha.1, fun f => ?_⟩
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  exact ha.2 (f.comp ⟨signEmbedding hR,hc⟩)

private theorem all_shifts {b : ℤ → ℝ} {C δ : ℝ}
    (hb : ∀ n, |b n| ≤ C) (hd : limsup (ravg b) atTop < δ)
    (ht : ∀ j : ℤ, Tendsto (fun N => ravg (fun n => b (n+j)) N - ravg b N) atTop (𝓝 0))
    (s : Finset ℤ) :
    ∀ᶠ N in atTop, ∀ j ∈ s, ravg (fun n => b (n+j)) N < δ := by
  have bound : IsBoundedUnder (· ≤ ·) atTop (ravg b) := by
    refine ⟨C, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [ravg, div_le_iff₀ (by positivity : (0 : ℝ) < N)]
    exact (Finset.sum_le_sum (s := Finset.Icc 1 N)
      fun n _ => (le_abs_self _).trans (hb n)).trans (by simp [Nat.card_Icc,mul_comm])
  obtain ⟨r,hr,hr'⟩ := exists_between hd
  apply (eventually_all_finset s).mpr
  intro j _
  filter_upwards [eventually_lt_of_limsup_lt hr bound,
    (ht j).eventually (gt_mem_nhds (sub_pos.mpr hr'))] with N hn hdiff
  linarith only [hn,hdiff]

private theorem avg_close {x y : Word R} {f : C(Word R,ℂ)} {ε K δ : ℝ} {s : Finset ℤ}
    (hf : ∀ x y : Word R, ‖f x - f y‖ ≤ ε + K * ∑ j ∈ s, ‖raw x j - raw y j‖)
    (hK : 0 < K) {N : ℕ} (hN : 0 < N)
    (hs : ∀ j ∈ s, ravg (fun n => ‖raw x (n+j) - raw y (n+j)‖) N < δ) :
    dist (avg (testSeq f x) N) (avg (testSeq f y) N) ≤ ε + K * (s.card * δ) := by
  have hN' : (0 : ℝ) < N := by positivity
  rw [dist_eq_norm, avg,avg,← sub_div, ← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ hN']
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.Icc 1 N) fun n _ => hf (shift n x) (shift n y)).trans
  simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum := Finset.sum_le_sum (s := s) fun j hj => (div_le_iff₀ hN').mp (hs j hj).le
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hK.le))
  exact le_of_eq (by ring)

/-- A zero infimum suffices even without a single nearest word. -/
theorem generic_of_gap (hR : 1 ≤ R) [IsProbabilityMeasure ν] (b : Word R)
    (h : gap (raw b) (matching ν) = 0)
    (hu : ∀ (f : C(Word R,ℂ)) (ε : ℝ), 0 < ε →
      ∃ (s : Finset ℤ) (K : ℝ), 0 < K ∧ ∀ x y : Word R,
        ‖f x - f y‖ ≤ ε + K * ∑ j ∈ s, ‖raw x j - raw y j‖)
    (ht : ∀ {f : ℤ → ℝ} {C : ℝ}, (∀ n, |f n| ≤ C) → ∀ j : ℤ,
      Tendsto (fun N => ravg (fun n => f (n+j)) N - ravg f N) atTop (𝓝 0)) :
    Generic (ν.map (signEmbedding hR)) b := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff (embed_measurable hR).measurable.aemeasurable).mpr inferInstance,
    fun f => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨s,K,hK,hf⟩ := hu f (ε/4) (by positivity)
  let δ : ℝ := ε/4 / (K * (s.card+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : K * ((s.card : ℝ) * δ) < ε/4 := by
    have e : δ * (K * (s.card + 1)) = ε/4 := div_mul_cancel₀ _ (by positivity)
    nlinarith only [e,mul_pos hd hK]
  have he' : gap (raw b) (matching ν) < ENNReal.ofReal δ := by rw [h]; exact ENNReal.ofReal_pos.mpr hd
  obtain ⟨a,ha⟩ := iInf_lt_iff.mp he'
  let z := signEmbedding hR a.val
  let d (n : ℤ) := ‖raw b n - raw z n‖
  have hlim : limsup (ravg d) atTop < δ := (ENNReal.ofReal_lt_ofReal_iff hd).mp ha
  have hbd (n : ℤ) : |d n| ≤ R + 1 := by
    dsimp [d]
    rw [abs_of_nonneg (norm_nonneg _)]
    apply (norm_sub_le _ _).trans
    exact add_le_add (by simpa only [raw, dist_zero_right] using Metric.mem_closedBall.mp (b n).property) (norm_sign _).le
  have hg := (embedded_generic hR a.val a.property.1).2 f
  filter_upwards [all_shifts hbd hlim (ht hbd) s, eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp hg (ε/4) (by positivity)] with N hs hN hnear
  have hclose := avg_close (x := b) (y := z) hf hK hN hs
  refine (dist_triangle _ (avg (testSeq f z) N) _).trans_lt ?_
  apply (add_lt_add_of_le_of_lt hclose hnear).trans
  linarith only [he,hsmall]

end StationaryWords.Words.Grids
