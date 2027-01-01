-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

section

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private def testIntegral (ν : ProbabilityMeasure X) (f : C(X, ℝ)) : ℝ :=
  ∫ y, f y ∂(ν : Measure X)

private lemma test_integrable (ν : ProbabilityMeasure X) (f : C(X, ℝ)) :
    Integrable (fun y => f y) (ν : Measure X) := by
  apply f.continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_compactSpace

private lemma testIntegral_dist (ν : ProbabilityMeasure X) (f g : C(X, ℝ)) :
    dist (testIntegral ν f) (testIntegral ν g) ≤ dist f g := by
  have hf := test_integrable ν f
  have hg := test_integrable ν g
  unfold testIntegral
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub hf hg]
  calc
    ‖∫ y, f y - g y ∂(ν : Measure X)‖
        ≤ ∫ y, ‖f y - g y‖ ∂(ν : Measure X) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _y : X, ‖f - g‖ ∂(ν : Measure X) := by
      apply integral_mono (hf.sub hg).norm (integrable_const _)
      intro y
      exact (f - g).norm_coe_le_norm y
    _ = ‖f - g‖ := by simp

private lemma orbit_testIntegral_eq (T : X → X) (x : X) (n : ℕ)
    (f : C(X, ℝ)) :
    testIntegral (orbit T x n) f =
      birkhoffAverage ℝ T (fun y => f y) (n + 1) (T x) := by
  change (∫ y, f y ∂(empiricalMeasure T (T x) n)) = _
  rw [integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring NNReal ℝ]

private lemma ae_orbit_testIntegral {T : X → X} {μ : ProbabilityMeasure X}
    (hT : Ergodic T μ) (f : C(X, ℝ)) :
    ∀ᵐ x ∂(μ : Measure X),
      Tendsto (fun n => testIntegral (orbit T x n) f) atTop
        (𝓝 (testIntegral μ f)) := by
  have h := hT.ae_tendsto_birkhoffAverage (test_integrable μ f)
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (Nat.le_succ n)
  filter_upwards [hT.toMeasurePreserving.quasiMeasurePreserving.ae h] with x hx
  change Tendsto (fun n => birkhoffAverage ℝ T (fun y => f y) n (T x))
    atTop (𝓝 (testIntegral μ f)) at hx
  simp only [orbit_testIntegral_eq]
  exact hx.comp hshift

private lemma tendsto_testIntegral_of_dense
    {s : Set C(X, ℝ)} (hd : Dense s)
    (ν : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (h : ∀ g : s, Tendsto (fun n => testIntegral (ν n) g.val) atTop
      (𝓝 (testIntegral μ g.val))) (f : C(X, ℝ)) :
    Tendsto (fun n => testIntegral (ν n) f) atTop
      (𝓝 (testIntegral μ f)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp (hd f) (ε / 3) hε'
  have hgf : dist g f < ε / 3 := by
    rw [dist_comm]
    exact hfg
  filter_upwards [Metric.tendsto_nhds.mp (h ⟨g, hg⟩) (ε / 3) hε'] with n hn
  change dist (testIntegral (ν n) g) (testIntegral μ g) < ε / 3 at hn
  calc
    dist (testIntegral (ν n) f) (testIntegral μ f)
        ≤ dist (testIntegral (ν n) f) (testIntegral (ν n) g) +
          dist (testIntegral (ν n) g) (testIntegral μ f) :=
      dist_triangle _ _ _
    _ ≤ dist f g + (dist (testIntegral (ν n) g) (testIntegral μ g) +
          dist g f) := by
      apply add_le_add (testIntegral_dist (ν n) f g)
      exact (dist_triangle _ (testIntegral μ g) _).trans
        (add_le_add le_rfl (testIntegral_dist μ g f))
    _ < ε / 3 + (ε / 3 + ε / 3) :=
      add_lt_add hfg (add_lt_add hn hgf)
    _ = ε := by ring

end

theorem ae_orbit_generic {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : ProbabilityMeasure X} (hT : Ergodic T μ) :
    ∀ᵐ x ∂(μ : Measure X), Tendsto (orbit T x) atTop (𝓝 μ) := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense (C(X, ℝ))
  letI : Countable s := hs.to_subtype
  have hall : ∀ᵐ x ∂(μ : Measure X), ∀ g : s,
      Tendsto (fun n => testIntegral (orbit T x n) g.val) atTop
        (𝓝 (testIntegral μ g.val)) := by
    rw [ae_all_iff]
    intro g
    exact ae_orbit_testIntegral hT g.val
  filter_upwards [hall] with x hx
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  let f : C(X, ℝ) := ⟨φ, φ.continuous⟩
  exact tendsto_testIntegral_of_dense hd (orbit T x) μ hx f

end StationaryWords.Shift
