-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WordsEmpirical
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

theorem embed_measurable {R : ℝ} (hR : 1 ≤ R) :
    MeasurableEmbedding (signEmbedding hR) := by
  have hc : Continuous (signEmbedding hR) := by
    apply continuous_pi
    intro i
    exact (continuous_of_discreteTopology (f := fun b : Bool =>
      (⟨sign b, by simpa [Metric.mem_closedBall] using hR⟩ : Disk R))).comp (continuous_apply i)
  exact (hc.isClosedEmbedding (signEmbedding_injective hR)).measurableEmbedding

/-- The product ergodic theorem supplies the same limiting mean
distance at almost every pair of signs. -/
theorem two_signs {ν : Measure Signs} [IsProbabilityMeasure ν]
    (hw : WeakMixing (shift 1) ν) :
    ∀ᵐ a ∂ν, ∀ᵐ z ∂ν, lowerDistance (signs a) (signs z) =
      ∫ p : Signs × Signs, ‖signs p.1 0 - signs p.2 0‖ ∂ν.prod ν := by
  let d (p : Signs × Signs) := ‖signs p.1 0 - signs p.2 0‖
  let T : Signs × Signs → Signs × Signs := Prod.map (shift 1) (shift 1)
  have hi : Integrable d (ν.prod ν) := by
    have hs : Continuous sign := continuous_of_discreteTopology
    have hc : Continuous d := ((hs.comp ((continuous_apply 0).comp continuous_fst)).sub
      (hs.comp ((continuous_apply 0).comp continuous_snd))).norm
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Ergodic T (ν.prod ν) := hw
  have ha := he.toMeasurePreserving.quasiMeasurePreserving.ae (he.ae_tendsto_birkhoffAverage hi)
  refine Measure.ae_ae_of_ae_prod (p := fun p => lowerDistance (signs p.1) (signs p.2) =
    ∫ q, d q ∂ν.prod ν) ?_
  filter_upwards [ha] with p hp
  have hiter (n : ℕ) : T^[n] p = (shift n p.1, shift n p.2) := by
    rw [← StationaryTests.shift_iterate, ← StationaryTests.shift_iterate]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Function.iterate_succ_apply']
      rfl
  have havg (N : ℕ) :
      birkhoffAverage ℝ T d N (T p) = meanDistance (signs p.1) (signs p.2) N := by
    rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, birkhoffSum,meanDistance,ravg,
      ← StationaryTests.sum_pos]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Function.iterate_succ_apply, hiter]
    simp [d,signs,shift]
  have ht : Tendsto (meanDistance (signs p.1) (signs p.2)) atTop (𝓝 (∫ p, d p ∂ν.prod ν)) :=
    hp.congr' (Eventually.of_forall havg)
  exact ht.liminf_eq

/-- No measurability of the infimum over all matching words is
required. Work inside the conull set obtained from the product. -/
theorem gap_positive {ν : Measure Signs} [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 1 ≤ R) (hw : WeakMixing (shift 1) ν)
    (hp : 0 < ∫ p : Signs × Signs, ‖signs p.1 0 - signs p.2 0‖ ∂ν.prod ν)
    (hg : ∀ b : Seq, (∃ C, ∀ n, ‖b n‖ ≤ C) → gap b (matching ν) = 0 →
        ∀ ε : ℝ, 0 < ε → 0 < ν {z | lowerDistance b (signs z) < ε}) :
    ∀ᵐ b ∂ν.map (signEmbedding hR), 0 < gap (raw b) (matching ν) := by
  apply (embed_measurable hR).ae_map_iff.mpr
  filter_upwards [two_signs hw] with a ha
  change 0 < gap (signs a) (matching ν)
  by_contra! hn
  have hbad := hg (signs a) ⟨1,fun n => (norm_sign _).le⟩ (le_bot_iff.mp hn) _ hp
  apply hbad.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ha] with z hz
  exact not_lt.mpr hz.ge

end StationaryWords.Words.Grids
