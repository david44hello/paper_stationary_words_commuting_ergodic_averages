-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PolyFamily
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Poly
open Filter MeasureTheory Topology Finset
open scoped Classical

variable {ν : Law}

/-- Stationarity under the generator gives stationarity under all integer
translations, including the negative starting offsets in uniform genericity. -/
lemma translate_preserving (hs : Stationary ν) (h : ℤ) :
    MeasurePreserving (fun x => translate x h) (ν : Measure Word) (ν : Measure Word) := by
  have hm : MeasurePreserving S (ν : Measure Word) (ν : Measure Word) := hs
  by_cases hh : 0 ≤ h
  · have he : (fun x => translate x h) = S^[h.toNat] := by
      funext x i
      rw [translate, iter_coord, Int.toNat_of_nonneg hh]
    rw [he]
    exact hm.iterate _
  · have ht := (translate_cont h).measurable
    have he : (fun x => translate x h) ∘ S^[(-h).toNat] = id := by
      funext x i
      simp only [Function.comp_apply, translate, iter_coord, id_eq]
      congr 1
      omega
    have hi := hm.iterate (-h).toNat
    refine ⟨ht, ?_⟩
    conv_lhs => arg 2; rw [← hi.map_eq]
    rw [Measure.map_map ht hi.measurable, he, Measure.map_id]

lemma translate_mem (hs : Stationary ν) {x : Word} (hx : x ∈ K ν) (h : ℤ) :
    translate x h ∈ K ν := by
  have hm := translate_preserving hs h
  rw [K, Measure.mem_support_iff_forall] at hx ⊢
  intro U hU
  obtain ⟨V, hVU, hV, hy⟩ := mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hVU)
  rw [← hm.map_eq, Measure.map_apply hm.measurable hV.measurableSet]
  exact hx _ ((hV.preimage (translate_cont h)).mem_nhds hy)

lemma orbit_avg (x : Word) (n : ℕ) (g : Word → ℝ) :
    (∫ y, g y ∂(orbit S x n : Measure Word)) = timeAvg g x (n + 1) := by
  change (∫ y, g y ∂empiricalMeasure S (S x) n) = _
  rw [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring NNReal ℝ,
    birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, timeAvg, expect_eq_sum_div_card,
    card_range]
  rfl

lemma orbit_compl (hs : Stationary ν) {x : Word} (hx : x ∈ K ν) (n : ℕ) :
    (orbit S x n : Measure Word) (K ν)ᶜ = 0 := by
  let U := (K ν)ᶜ
  have hK : IsClosed (K ν) := Measure.isClosed_support
  have hU : MeasurableSet U := hK.isOpen_compl.measurableSet
  have h (i : ℕ) : S^[i+1] x ∉ U := by
    have he : S^[i+1] x = translate x (↑(i+1 : ℕ)) := funext (iter_coord _ x)
    rw [he]
    exact Set.notMem_compl_iff.mpr (translate_mem hs hx _)
  have hz : (orbit S x n : Measure Word).real U = 0 := by
    rw [← integral_indicator_one hU, orbit_avg, timeAvg]
    simp only [Set.indicator, h, ite_false, expect_eq_sum_div_card, sum_const_zero, zero_div]
  by_contra hn
  exact (ENNReal.toReal_pos hn (measure_ne_top _ _)).ne' hz

lemma limit_support (hs : Stationary ν) {x : ℕ → Word} (hx : ∀ i, x i ∈ K ν)
    {N : ℕ → ℕ} {ρ : Law} (ht : Tendsto (fun i => orbit S (x i) (N i)) atTop (𝓝 ρ)) :
    ∀ᵐ y ∂(ρ : Measure Word), y ∈ K ν := by
  have hK : IsClosed (K ν) := Measure.isClosed_support
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hK.isOpen_compl
  have hz (i : ℕ) := orbit_compl hs (hx i) (N i)
  simp only [hz, liminf_const] at h
  rw [ae_iff]
  exact le_antisymm h bot_le

lemma time_shift (x : Word) (n : ℕ) (g : Word → ℝ) {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) :
    ‖timeAvg (g ∘ S) x n - timeAvg g x n‖ ≤ (C+C) / n := by
  let v : ℕ → ℂ := fun j => g (S^[j+1] x)
  have hv (j : ℕ) : ‖v j‖ ≤ C := by
    rw [show v j = (g (S^[j+1] x) : ℂ) from rfl, Complex.norm_real]
    exact hg _
  have h := shift_bound hv n 1
  have he (j : ℕ) : v (j+1) = ((g ∘ S) (S^[j+1] x) : ℂ) := by
    simp only [v, Function.iterate_succ_apply' S (j+1), Function.comp_apply]
  simpa only [timeAvg, he, v, ← Complex.ofReal_expect, ← Complex.ofReal_sub,
    Complex.norm_real, Nat.cast_one, one_mul] using h

/-- Endpoint cancellation is uniform in the initial word. -/
lemma limit_stationary {x : ℕ → Word} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {ρ : Law} (ht : Tendsto (fun i => orbit S (x i) (N i)) atTop (𝓝 ρ)) :
    Stationary ρ := by
  refine ⟨continuous_S.measurable, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  have hg : Continuous (g : Word → ℝ) := g.continuous
  rw [integral_map continuous_S.aemeasurable hg.aestronglyMeasurable]
  obtain ⟨C,hC⟩ := (isCompact_range hg).isBounded.exists_norm_le
  have h := (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
    (hg.comp continuous_S) ht).sub
      (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hg ht)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique h ?_
  have hn : Tendsto (fun i => N i + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ (N i)) hN
  refine squeeze_zero_norm (a := fun i => (C+C) / (↑(N i + 1 : ℕ) : ℝ)) ?_
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn))
  intro i
  rw [orbit_avg, orbit_avg]
  exact time_shift _ _ _ (fun y => hC _ ⟨y,rfl⟩)

/-- Compactness of empirical laws upgrades uniqueness on the support to
uniform convergence of pattern frequencies over all points of that support. -/
theorem support_patterns (hs : Stationary ν) (hu : UniqueInvariant ν) :
    UniformPatterns (fun x : K ν => (x : Word)) ν := by
  intro m u ε hε
  by_contra h
  have hbad : ∀ n : ℕ, ∃ N : ℕ, n ≤ N ∧ ∃ x : K ν,
      ¬ |timeAvg (test u) x (N+1) - Walks.patternProb ν u| < ε := by
    intro n
    rw [Filter.not_eventually, frequently_atTop] at h
    obtain ⟨k,hk,hfail⟩ := h (n+1)
    obtain ⟨x,hx⟩ := not_forall.mp hfail
    exact ⟨k-1, by omega, x, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
  choose N hN hb using hbad
  choose x hx using hb
  obtain ⟨ρ,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq
    (fun i => orbit S (x i) (N i))
  have hn : Tendsto (N ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hN tendsto_id).comp hφ.tendsto_atTop
  have ht' : Tendsto (fun i => orbit S (x (φ i)) ((N ∘ φ) i)) atTop (𝓝 ρ) := ht
  have hinv := limit_stationary hn ht'
  have hsupp := limit_support hs (x := fun i => (x (φ i) : Word))
    (fun i => (x (φ i)).property) ht'
  have heq : ρ = ν := hu _ hinv hsupp
  subst ρ
  have hl := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
    (test_cont u) ht'
  rw [test_integral hs] at hl
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hl ε hε).exists
  rw [Real.dist_eq, orbit_avg] at hi
  exact hx (φ i) hi

theorem support (hs : Stationary ν) (hw : WeakMixing ν)
    (h0 : (∫ x, sign (x 0) ∂(ν : Measure Word)) = 0) (hu : UniqueInvariant ν) :
    UniformPoly (K ν) := by
  intro d ε hε
  filter_upwards [family hs hw h0 (support_patterns hs hu) d ε hε] with N hN
  intro a ha h P hP
  rw [← total_translate]
  exact hN ⟨_, translate_mem hs ha h⟩ P hP

end StationaryWords.Shift.Poly
