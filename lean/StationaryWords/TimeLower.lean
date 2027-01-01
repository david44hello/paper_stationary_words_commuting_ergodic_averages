-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TimePieces
public import StationaryWords.Cluster
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical unitInterval
namespace Lists

variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {ν : Law} {a : Word} {R : Y → Y} {μ : ProbabilityMeasure Y} {y : Y}
  {ρ : ProbabilityMeasure (I × Word × Y)}

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem timed_dist {N : ℕ} (hn : 0 < N) (f g : C(I × Word × Y,ℝ)) :
    dist (timed R a y N f) (timed R a y N g) ≤ dist f g := by
  rw [Real.dist_eq,timed,timed,← mul_sub,← Finset.sum_sub_distrib,abs_mul,
    abs_inv,Nat.abs_cast,inv_mul_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : (Finset.Icc 1 N).card • dist f g = (N:ℝ) * dist f g := by
    simp [Nat.card_Icc,nsmul_eq_mul]
  rw [← hc]
  apply Finset.sum_le_card_nsmul
  intro n _
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist _

private theorem values_dist (f g : C(I × Word × Y,ℝ)) :
    dist (values ρ f) (values ρ g) ≤ dist f g := by
  have hf := f.continuous.integrable_of_hasCompactSupport
    (μ := (ρ : Measure (I × Word × Y))) (HasCompactSupport.of_compactSpace _)
  have hg := g.continuous.integrable_of_hasCompactSupport
    (μ := (ρ : Measure (I × Word × Y))) (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm,dist_eq_norm,values,values,← integral_sub hf hg]
  simpa using norm_integral_le_of_norm_le_const (μ := (ρ : Measure (I × Word × Y)))
    (f := fun p => f p - g p) (C := ‖f-g‖) (Eventually.of_forall fun p => (f-g).norm_coe_le_norm p)

/-- The dense tests choose a single subsequence. The two functionals have
norm at most one so it works for every other test as well. -/
private theorem time_of_cluster {D : Set C(I × Word × Y,ℝ)} [Countable D] (hd : Dense D)
    (h : MapClusterPt (fun f : D => values ρ f.val) atTop
      (fun n : ℕ => fun f : D => timed R a y n f.val)) : TimeLimit R a y ρ := by
  obtain ⟨φ,hφ,hc⟩ := h.tendsto_subseq
  refine ⟨φ,hφ,fun f => ?_⟩
  change Tendsto (fun i => timed R a y (φ i) f) atTop (𝓝 (values ρ f))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp (hd f) _ hp
  have ht : Tendsto (fun i => timed R a y (φ i) g) atTop (𝓝 (values ρ g)) :=
    tendsto_pi_nhds.mp hc ⟨g,hg⟩
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0),
    Metric.tendsto_nhds.mp ht _ hp] with i hi hi'
  have h₁ : dist (timed R a y (φ i) f) (timed R a y (φ i) g) < ε/3 :=
    (timed_dist hi f g).trans_lt hfg
  have h₂ : dist (values ρ g) (values ρ f) < ε/3 :=
    (values_dist g f).trans_lt (by rwa [dist_comm])
  refine (dist_triangle _ (timed R a y (φ i) g) _).trans_lt ?_
  have h₃ := dist_triangle (timed R a y (φ i) g) (values ρ g) (values ρ f)
  linarith only [h₁,hi',h₂,h₃]

private theorem stamped_list (ha : fits ν a) (hR : Continuous R)
    {d : ℕ} (hd : 0 < d) {θ : Fin d → ProbabilityMeasure (Word × Y)}
    (hθ : ∀ i, θ i ∈ ergodicJoinings ν R μ) :
    ∀ᵐ y ∂(μ : Measure Y), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ f : C(I × Word × Y,ℝ),
        Tendsto (fun j => timed R a y (φ j) f) atTop (𝓝 (stepped θ f)) := by
  obtain ⟨G,hG,hν,hf⟩ := ha
  have hp : ∀ᵐ y ∂(μ : Measure Y), ∀ i, ∃ z ∈ G, Tendsto (orbit (joint R) (z,y))
      atTop (𝓝 (θ i)) := ae_all_iff.mpr fun i =>
    partner_generic hR (hθ i).1 (hθ i).2 hG hν
  filter_upwards [hp] with y hy
  choose z hz ht using hy
  obtain ⟨φ,hφ,h⟩ := hf d hd z hz
  exact ⟨φ,hφ,realize_steps hd ht hφ.tendsto_atTop h⟩

/-- One conull set works for the entire closure of the step profiles.
Only the countable restrictions of those profiles enter the intersection. -/
theorem time_lower (ha : fits ν a) (hR : Continuous R) (μ : ProbabilityMeasure Y) :
    ∀ᵐ y ∂(μ : Measure Y), ∀ ρ : ProbabilityMeasure (I × Word × Y),
      values ρ ∈ closure {v | ∃ (d : ℕ) (_ : 0 < d) (θ : Fin d → ProbabilityMeasure (Word × Y)),
        (∀ i, θ i ∈ ergodicJoinings ν R μ) ∧ v = stepped θ} → TimeLimit R a y ρ := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense C(I × Word × Y,ℝ)
  let : Countable D := hD.to_subtype
  let P : (C(I × Word × Y,ℝ) → ℝ) → D → ℝ := fun v f => v f.val
  have hP : Continuous P := continuous_pi fun f => continuous_apply f.val
  let E := {v | ∃ (d : ℕ) (_ : 0 < d) (θ : Fin d → ProbabilityMeasure (Word × Y)),
        (∀ i, θ i ∈ ergodicJoinings ν R μ) ∧ v = stepped θ}
  let u : Y → ℕ → D → ℝ := fun y n => P (timed R a y n)
  have h : ∀ v ∈ P '' E, ∀ᵐ y ∂(μ : Measure Y), MapClusterPt v atTop (u y) := by
    rintro _ ⟨_,⟨d,hd',θ,hθ,rfl⟩,rfl⟩
    filter_upwards [stamped_list ha hR hd' hθ] with y hy
    obtain ⟨φ,hφ,ht⟩ := hy
    have hlim : Tendsto (u y ∘ φ) atTop (𝓝 (P (stepped θ))) :=
      tendsto_pi_nhds.mpr fun f => ht f.val
    exact MapClusterPt.of_comp hφ.tendsto_atTop hlim.mapClusterPt
  filter_upwards [simultaneous_mapCluster u μ _ h] with y hy
  intro ρ hρ
  have hc : IsClosed {v | MapClusterPt v atTop (u y)} := by
    simp only [mapClusterPt_atTop_iff_forall_mem_closure, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_closure
  exact time_of_cluster hd (closure_minimal hy hc
    (image_closure_subset_closure_image hP (mem_image_of_mem P hρ)))

end Lists

end StationaryWords.Shift
