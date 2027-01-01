-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.Generic
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Lists
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private def testMid {ι : Type} (x y : ι → ℝ) : ι → ℝ :=
  fun i => (x i + y i) / 2

private lemma testMid_closure {ι : Type} {s : Set (ι → ℝ)}
    (hm : ∀ x ∈ s, ∀ y ∈ s, testMid x y ∈ s) :
    ∀ x ∈ closure s, ∀ y ∈ closure s, testMid x y ∈ closure s := by
  have hright (x : ι → ℝ) (hx : x ∈ s) :
      closure s ⊆ (fun y => testMid x y) ⁻¹' closure s := by
    apply closure_minimal
    · intro y hy
      exact subset_closure (hm x hx y hy)
    · apply isClosed_closure.preimage
      apply continuous_pi
      intro i
      change Continuous (fun y : ι → ℝ => (x i + y i) / 2)
      fun_prop
  intro x hx y hy
  have hleft : closure s ⊆ (fun z => testMid z y) ⁻¹' closure s := by
    apply closure_minimal
    · intro z hz
      exact hright z hz hy
    · apply isClosed_closure.preimage
      apply continuous_pi
      intro i
      change Continuous (fun z : ι → ℝ => (z i + y i) / 2)
      fun_prop
  exact hleft hx

private lemma interval_mem_of_midpoints {s : Set ℝ} (hs : IsClosed s)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hm : ∀ x ∈ s, ∀ y ∈ s, (x + y) / 2 ∈ s)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ∈ s := by
  have hL : IsCompact (Icc 0 t ∩ s) := isCompact_Icc.inter_right hs
  have hR : IsCompact (Icc t 1 ∩ s) := isCompact_Icc.inter_right hs
  obtain ⟨l, hl, hmax⟩ :=
    hL.exists_isMaxOn ⟨0, ⟨le_rfl, ht0⟩, h0⟩ continuousOn_id
  obtain ⟨r, hr, hmin⟩ :=
    hR.exists_isMinOn ⟨1, ⟨ht1, le_rfl⟩, h1⟩ continuousOn_id
  have hl0 : 0 ≤ l := hl.1.1
  have hlt : l ≤ t := hl.1.2
  have htr : t ≤ r := hr.1.1
  have hr1 : r ≤ 1 := hr.1.2
  have hmid := hm l hl.2 r hr.2
  rcases le_total ((l + r) / 2) t with h | h
  · have hmem : (l + r) / 2 ∈ Icc 0 t ∩ s :=
      ⟨⟨by linarith, h⟩, hmid⟩
    have hle : (l + r) / 2 ≤ l := hmax hmem
    have heq : t = l := by linarith
    rw [heq]
    exact hl.2
  · have hmem : (l + r) / 2 ∈ Icc t 1 ∩ s :=
      ⟨⟨h, by linarith⟩, hmid⟩
    have hle : r ≤ (l + r) / 2 := hmin hmem
    have heq : t = r := by linarith
    rw [heq]
    exact hr.2

private lemma convex_of_testMid {ι : Type} {s : Set (ι → ℝ)}
    (hs : IsClosed s)
    (hm : ∀ x ∈ s, ∀ y ∈ s, testMid x y ∈ s) :
    Convex ℝ s := by
  intro x hx y hy a b ha hb hab
  let g : ℝ → ι → ℝ := fun t i => t * x i + (1 - t) * y i
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    change Continuous (fun t : ℝ => t * x i + (1 - t) * y i)
    fun_prop
  have h0 : (0 : ℝ) ∈ g ⁻¹' s := by
    change g 0 ∈ s
    have heq : g 0 = y := by
      funext i
      simp [g]
    rw [heq]
    exact hy
  have h1 : (1 : ℝ) ∈ g ⁻¹' s := by
    change g 1 ∈ s
    have heq : g 1 = x := by
      funext i
      simp [g]
    rw [heq]
    exact hx
  have hmid : ∀ u ∈ g ⁻¹' s, ∀ v ∈ g ⁻¹' s, (u + v) / 2 ∈ g ⁻¹' s := by
    intro u hu v hv
    change g ((u + v) / 2) ∈ s
    have heq : g ((u + v) / 2) = testMid (g u) (g v) := by
      funext i
      simp only [g, testMid]
      ring
    rw [heq]
    exact hm (g u) hu (g v) hv
  have hga : g a ∈ s :=
    interval_mem_of_midpoints (hs.preimage hg) h0 h1 hmid ha (by linarith)
  have heq : a • x + b • y = g a := by
    funext i
    change a * x i + b * y i = a * x i + (1 - a) * y i
    rw [show 1 - a = b by linarith]
  rw [heq]
  exact hga

private lemma average_mid_identity (d e u v : ℝ) (hd : 0 < d) (he : 0 < e) :
    (d⁻¹ * u + e⁻¹ * v) / 2 =
      (d * e + d * e)⁻¹ * (e * u + d * v) := by
  rw [← two_mul]
  field_simp <;> ring

section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private def midProb (μ ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨(2 : ℝ≥0∞)⁻¹ • ((μ : Measure X) + (ν : Measure X)), by
    constructor
    simp only [Measure.smul_apply, Measure.add_apply, measure_univ,
      smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma values_midProb (μ ν : ProbabilityMeasure X) (f : C(X, ℝ)) :
    values (midProb μ ν) f = (values μ f + values ν f) / 2 := by
  have hi (ρ : ProbabilityMeasure X) :
      Integrable (fun x => f x) (ρ : Measure X) := by
    simpa only [integrableOn_univ] using
      (f.continuous.continuousOn.integrableOn_compact
        (μ := (ρ : Measure X)) isCompact_univ)
  unfold values
  change (∫ x, f x ∂((2 : ℝ≥0∞)⁻¹ • ((μ : Measure X) + (ν : Measure X)))) = _
  rw [integral_smul_measure, integral_add_measure (hi μ) (hi ν)]
  norm_num [smul_eq_mul, ENNReal.toReal_inv] <;> ring

private lemma mem_uniform_of_fintype {ι : Type} [Fintype ι]
    {E : Set (ProbabilityMeasure X)} {ρ : ProbabilityMeasure X}
    (w : ι → ProbabilityMeasure X) (hcard : 0 < Fintype.card ι)
    (hw : ∀ i, w i ∈ E)
    (hv : ∀ f : C(X, ℝ),
      values ρ f = (Fintype.card ι : ℝ)⁻¹ * ∑ i, values (w i) f) :
    ρ ∈ uniformAverages E := by
  let σ := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, hcard, fun i => w (σ i), fun i => hw (σ i), ?_⟩
  intro f
  rw [hv f]
  exact congrArg (fun r : ℝ => (Fintype.card ι : ℝ)⁻¹ * r)
    (σ.sum_comp (fun i => values (w i) f)).symm

private lemma midProb_mem_uniform {E : Set (ProbabilityMeasure X)}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ uniformAverages E)
    (hν : ν ∈ uniformAverages E) :
    midProb μ ν ∈ uniformAverages E := by
  obtain ⟨d, hd, p, hp, hpv⟩ := hμ
  obtain ⟨e, he, q, hq, hqv⟩ := hν
  let w : (Fin d × Fin e) ⊕ (Fin d × Fin e) → ProbabilityMeasure X :=
    Sum.elim (fun ij => p ij.1) (fun ij => q ij.2)
  have hw : ∀ k, w k ∈ E := by
    intro k
    cases k with
    | inl ij => exact hp ij.1
    | inr ij => exact hq ij.2
  have hsum (f : C(X, ℝ)) :
      (∑ k, values (w k) f) =
        (e : ℝ) * (∑ i, values (p i) f) +
        (d : ℝ) * (∑ j, values (q j) f) := by
    simp [w, Fintype.sum_sum_type, Fintype.sum_prod_type,
      nsmul_eq_mul, Finset.mul_sum]
  refine mem_uniform_of_fintype w ?_ hw ?_
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    positivity
  · intro f
    rw [values_midProb, hpv f, hqv f, hsum f]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_add, Nat.cast_mul]
    exact average_mid_identity _ _ _ _ (by positivity) (by positivity)

private lemma uniform_image_midpoints (E : Set (ProbabilityMeasure X)) :
    ∀ x ∈ values '' uniformAverages E,
      ∀ y ∈ values '' uniformAverages E,
        testMid x y ∈ values '' uniformAverages E := by
  intro x hx y hy
  obtain ⟨μ, hμ, rfl⟩ := hx
  obtain ⟨ν, hν, rfl⟩ := hy
  refine ⟨midProb μ ν, midProb_mem_uniform hμ hν, ?_⟩
  funext f
  exact values_midProb μ ν f

end

variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
theorem convex_uniform (E : Set (ProbabilityMeasure (Word × Y))) :
    Convex ℝ (closure (values '' uniformAverages E)) := by
  exact convex_of_testMid isClosed_closure
    (testMid_closure (uniform_image_midpoints E))

end StationaryWords.Shift.Lists
