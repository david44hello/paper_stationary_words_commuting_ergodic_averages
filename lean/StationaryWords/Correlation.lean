-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

theorem S_iterate_apply (x : Word) (n : ℕ) (i : ℤ) :
    S^[n] x i = x ((n : ℤ) + i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S_apply, ih]
    push_cast
    rw [add_assoc]

/-- The Birkhoff observable gives the paper's average on positions 1 through n+1. -/
theorem corr_eq (a z : Word) (n : ℕ) :
    corr a z n = ((n+1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n+1), sign (a ((j : ℤ)+1)) * sign (z ((j : ℤ)+1)) := by
  simp only [corr, birkhoffAverage, smul_eq_mul, birkhoffSum, square, Prod.map_iterate,
    productSign, Prod.map_fst, Prod.map_snd, S_iterate_apply, add_zero, S_apply, add_comm (1 : ℤ)]

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem corr_abs (a z : Word) (n : ℕ) : |corr a z n| ≤ 1 := by
  rw [corr_eq, abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, sign_abs]

/-- As the correlations lie in the unit interval [-1,1], having both endpoints
as cluster points is equivalent to the two signed extremes of Theorem 5.3. -/
theorem matches_iff (a z : Word) :
    Matches a z ↔ limsup (corr a z) atTop = 1 ∧ liminf (corr a z) atTop = -1 := by
  have hu : ∀ᶠ n in atTop, corr a z n ≤ 1 :=
    Eventually.of_forall fun n => (abs_le.mp (corr_abs a z n)).2
  have hl : ∀ᶠ n in atTop, -1 ≤ corr a z n :=
    Eventually.of_forall fun n => (abs_le.mp (corr_abs a z n)).1
  have upper : IsBoundedUnder (· ≤ ·) atTop (corr a z) := ⟨1, hu⟩
  have lower : IsBoundedUnder (· ≥ ·) atTop (corr a z) := ⟨-1, hl⟩
  constructor
  · rintro ⟨hp, hm⟩
    exact ⟨le_antisymm (limsup_le_of_le lower.isCoboundedUnder_le hu) (hp.le_limsup upper),
      le_antisymm (hm.liminf_le lower) (le_liminf_of_le upper.isCoboundedUnder_ge hl)⟩
  · rintro ⟨hp, hm⟩
    refine ⟨?_, ?_⟩
    · rw [← hp]
      exact MapClusterPt.limsup lower.isCoboundedUnder_le upper
    · rw [← hm]
      exact MapClusterPt.liminf upper.isCoboundedUnder_ge lower

theorem Matches.diverges {a z : Word} (h : Matches a z) (c : ℝ) :
    ¬ Tendsto (corr a z) atTop (𝓝 c) := by
  intro hc
  obtain ⟨φ, hφ, hp⟩ := h.1.tendsto_subseq
  obtain ⟨ψ, hψ, hm⟩ := h.2.tendsto_subseq
  have ep : (1 : ℝ) = c := tendsto_nhds_unique hp (hc.comp hφ.tendsto_atTop)
  have em : (-1 : ℝ) = c := tendsto_nhds_unique hm (hc.comp hψ.tendsto_atTop)
  linarith

theorem continuous_productSign : Continuous productSign := by
  have h : Continuous sign := continuous_of_discreteTopology
  exact (h.comp ((continuous_apply 0).comp continuous_fst)).mul
    (h.comp ((continuous_apply 0).comp continuous_snd))

/-- A weakly mixing sign process gives measure zero to the exceptional set. -/
theorem exceptional_null {ν : Law} (hmix : WeakMixing ν) :
    (ν : Measure Word) (exceptional ν) = 0 := by
  let μ := (ν : Measure Word).prod (ν : Measure Word)
  have hi : Integrable productSign μ := continuous_productSign.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hT : Ergodic square μ := hmix
  have hh := hT.toMeasurePreserving.quasiMeasurePreserving.ae (hT.ae_tendsto_birkhoffAverage hi)
  have hj : ∀ᵐ p ∂μ, ¬ Matches p.1 p.2 := by
    filter_upwards [hh] with p hp
    exact fun h => h.diverges _ (hp.comp (tendsto_add_atTop_nat 1))
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [Measure.ae_ae_of_ae_prod hj] with a ha
  intro he
  obtain ⟨z, hz, hz'⟩ := (ha.and he.2).exists
  exact hz hz'

end StationaryWords.Shift
