-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CubeClose
public import StationaryWords.CubeImage
public import StationaryWords.CubeGap
public import StationaryWords.CubeMeas
public import StationaryWords.CubeUniform
public import StationaryWords.CubeShift
public import StationaryWords.CubeMass
public import StationaryWords.CubeParity
public import StationaryWords.CubeDensity
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

/-- Theorem 6.7. The parity hypothesis concerns joinings on actual sign
words. The bounds and absolute continuity compare measures on the disk.
The conclusion about the gap uses a product ergodic theorem only for
the weakly mixing, nonconstant sign law. -/
theorem cubeexclusion (hfk : Recurrence.{u}) (hbirk : IndicatorBirkhoff.{u}) :
    claimCubeexclusion.{u} := by
  intro Y _ k R hR ν X hk hs hp
  let γ := ν.map (signEmbedding hR)
  let B := {y | Generic γ (X.word y)}
  have := X.prob
  have := hs.1
  have : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (embed_measurable hR).measurable.aemeasurable).mpr hs.1
  have hB : MeasurableSet B := X.measurable_word (measurable_generic γ)
  have hg : X.genericOn B γ := ae_restrict_mem hB
  obtain ⟨h₁,h₂,hac⟩ := generic_bounds hfk hbirk hk hB hg (sign_repeat hR ν hp)
  refine ⟨h₁,h₂,hac,?_,?_⟩
  · intro hk'
    have : IsFiniteMeasure (X.imageLaw B) := by unfold Model.imageLaw; infer_instance
    have hr : 3 ≤ 2^k := (by decide : 3 ≤ 2^2).trans
      (Nat.pow_le_pow_right (by decide) hk')
    exact weak_lp_of_bound _ _ hac (2^k) ((2^k).choose 2) hr h₂
  intro hw hn
  have hmap : QuasiMeasurePreserving X.word (X.μ.restrict B) γ :=
    ⟨X.measurable_word.aemeasurable,hac⟩
  have hgood := hmap.ae (gap_positive hR hw (signs_positive hs hn)
    (fun _ hbound he => lower_of_gap hbound he))
  filter_upwards [(ae_restrict_iff' hB).mp hgood] with y hy
  by_contra! h
  have hzero : gap (raw (X.word y)) (matching ν) = 0 := le_bot_iff.mp h
  have hmem : y ∈ B := generic_of_gap hR _ hzero test_uniform (fun hf => ravg_translate hf)
  exact (hy hmem).ne' hzero

end StationaryWords.Words.Grids
