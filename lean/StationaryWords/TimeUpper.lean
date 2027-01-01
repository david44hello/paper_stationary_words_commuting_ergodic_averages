-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TimeUpperStamp
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical unitInterval ENNReal ProbabilityTheory

/-! ## Necessary conditions for normalized-time limits (Theorem 5.6) -/

variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {R : Y → Y} {a : Word} {y : Y} {ν : Law} {μ : ProbabilityMeasure Y}
    {ρ : ProbabilityMeasure (I × Word × Y)}

/-! ### Projections retaining time -/

private theorem time_projection {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (h : TimeLimit R a y ρ) {π : Word × Y → X} (hp : Continuous π)
    {T : X → X} {x : X} {ξ : ProbabilityMeasure X}
    (hx : Tendsto (orbit T x) atTop (𝓝 ξ))
    (he : ∀ n : ℕ, π (S^[n] a,R^[n] y) = T^[n] x) :
    (ρ : Measure (I × Word × Y)).map (Prod.map id π) = volume.prod (ξ : Measure X) := by
  obtain ⟨φ, hφ, hlim⟩ := h
  have hc : Continuous (Prod.map (id : I → I) π) := continuous_id.prodMap hp
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f : C(I × X,ℝ) := ⟨g, g.continuous⟩
  have hg : Continuous (g : I × X → ℝ) := g.continuous
  rw [integral_map hc.measurable.aemeasurable hg.aestronglyMeasurable]
  have hf := hlim (f.comp ⟨_, hc⟩)
  refine tendsto_nhds_unique hf ?_
  refine ((stamp_orbit hx f).comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Prod.map_apply, id_eq, he]

theorem TimeLimit.wordProjection (h : TimeLimit R a y ρ)
    (ha : Tendsto (orbit S a) atTop (𝓝 ν)) :
    (ρ : Measure (I × Word × Y)).map (Prod.map id Prod.fst) = volume.prod (ν : Measure Word) :=
  time_projection h continuous_fst ha fun _ => rfl

theorem TimeLimit.partnerProjection (h : TimeLimit R a y ρ)
    (hy : Tendsto (orbit R y) atTop (𝓝 μ)) :
    (ρ : Measure (I × Word × Y)).map (Prod.map id Prod.snd) = volume.prod (μ : Measure Y) :=
  time_projection h continuous_snd hy fun _ => rfl

theorem TimeLimit.timeMarginal (h : TimeLimit R a y ρ)
    (ha : Tendsto (orbit S a) atTop (𝓝 ν)) :
    (ρ : Measure (I × Word × Y)).fst = volume := by
  have he := congrArg Measure.fst (h.wordProjection ha)
  rw [Measure.fst_prod] at he
  change Measure.map Prod.fst (Measure.map _ _) = _ at he
  rw [Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)] at he
  exact he

/-! ### The error from advancing the spatial coordinates by one -/

private theorem stamp_increment {n N : ℕ} (hn : n ≤ N) :
    dist (stamp n N) (stamp (n+1) N) ≤ 1/(N:ℝ) := by
  rcases hn.eq_or_lt with rfl | h
  · have he : stamp (n+1) n = stamp n n := by
      apply Subtype.ext
      simp [stamp]
    rw [he, dist_self]
    positivity
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq, stamp_step h, abs_of_nonneg (by positivity)]

private theorem telescope (v : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, v (n+1)) - (∑ n ∈ Finset.Icc 1 N, v n) =
      v (1+N) - v 1 := by
  rw [← Finset.sum_sub_distrib, show Finset.Icc 1 N = Finset.Ico 1 (N+1) by ext; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simpa only [← Nat.add_assoc, Nat.add_zero] using Finset.sum_range_sub (fun n => v (1+n)) N

private theorem shift_error {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : C(I × X,ℝ)) (x : ℕ → X) :
    Tendsto (fun N : ℕ =>
      (N:ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, f (stamp n N,x (n+1))) -
      (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (stamp n N,x n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/2 := by positivity
  obtain ⟨δ, hδ, hc⟩ := stamp_uniform f he
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually (gt_mem_nhds hδ),
    (tendsto_const_div_atTop_nhds_zero_nat (2*‖f‖)).eventually (gt_mem_nhds he)]
      with N hn hδ' hsmall
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  let v (n : ℕ) := f (stamp n N,x n)
  have ht : |(∑ n ∈ Finset.Icc 1 N, f (stamp n N,x (n+1))) -
      (∑ n ∈ Finset.Icc 1 N, v (n+1))| ≤ (N:ℝ)*(ε/2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun n hn => hc (stamp n N) (stamp (n+1) N)
      (lt_of_le_of_lt (stamp_increment (Finset.mem_Icc.mp hn).2) hδ') (x (n+1))).trans ?_
    simp
  have hu : |(∑ n ∈ Finset.Icc 1 N, v (n+1)) - ∑ n ∈ Finset.Icc 1 N, v n| ≤ 2*‖f‖ := by
    rw [telescope, ← Real.norm_eq_abs, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  rw [Real.dist_eq, sub_zero, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn'), ← div_eq_inv_mul,
    div_lt_iff₀ hn']
  refine (abs_sub_le _ (∑ n ∈ Finset.Icc 1 N, v (n+1)) _).trans_lt ?_
  rw [div_lt_iff₀ hn'] at hsmall
  exact (add_le_add ht hu).trans_lt (by linarith)

theorem TimeLimit.invariant (h : TimeLimit R a y ρ) (hR : Continuous R) :
    (ρ : Measure (I × Word × Y)).map (Prod.map id (joint R)) = ρ := by
  obtain ⟨φ, hφ, hlim⟩ := h
  have hc : Continuous (Prod.map (id : I → I) (joint R)) :=
    continuous_id.prodMap (continuous_S.prodMap hR)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f : C(I × Word × Y,ℝ) := ⟨g, g.continuous⟩
  have hg : Continuous (g : I × Word × Y → ℝ) := g.continuous
  rw [integral_map hc.measurable.aemeasurable hg.aestronglyMeasurable]
  have ht := (hlim (f.comp ⟨_, hc⟩)).sub (hlim f)
  have he := (shift_error f (fun n => (S^[n] a,R^[n] y))).comp hφ.tendsto_atTop
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ht (he.congr' ?_)
  filter_upwards with i
  simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Prod.map_apply,
    id_eq, joint, Function.iterate_succ_apply']

/-! ### Disintegrating the invariant probability over time -/

private theorem kernel_projection {Z X : Type} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {κ : Kernel I Z} [IsMarkovKernel κ]
    {π : Z → X} (hp : Measurable π) {ξ : Measure X} [IsProbabilityMeasure ξ]
    (h : ((volume : Measure I) ⊗ₘ κ).map (Prod.map id π) = volume.prod ξ) :
    ∀ᵐ t ∂(volume : Measure I), (κ t).map π = ξ := by
  have he : (volume : Measure I) ⊗ₘ κ.map π = volume ⊗ₘ Kernel.const I ξ := by
    rw [Measure.compProd_map hp, Measure.compProd_const, h]
  filter_upwards [Kernel.ae_eq_of_compProd_eq he] with t ht
  rw [← Kernel.map_apply κ hp t, ht, Kernel.const_apply]

private theorem kernel_invariant {Z : Type} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {κ : Kernel I Z} [IsMarkovKernel κ]
    {T : Z → Z} (hT : Measurable T)
    (h : ((volume : Measure I) ⊗ₘ κ).map (Prod.map id T) = volume ⊗ₘ κ) :
    ∀ᵐ t ∂(volume : Measure I), (κ t).map T = κ t := by
  have he : (volume : Measure I) ⊗ₘ κ.map T = volume ⊗ₘ κ := by
    rw [Measure.compProd_map hT, h]
  filter_upwards [Kernel.ae_eq_of_compProd_eq he] with t ht
  rw [← Kernel.map_apply κ hT t, ht]

private theorem ae_joining {κ : Kernel I (Word × Y)} [IsMarkovKernel κ]
    (hR : Continuous R)
    (h₁ : ((volume : Measure I) ⊗ₘ κ).map (Prod.map id Prod.fst) = volume.prod (ν : Measure Word))
    (h₂ : ((volume : Measure I) ⊗ₘ κ).map (Prod.map id Prod.snd) = volume.prod (μ : Measure Y))
    (hi : ((volume : Measure I) ⊗ₘ κ).map (Prod.map id (joint R)) = volume ⊗ₘ κ) :
    ∀ᵐ t ∂(volume : Measure I), Joining ν R μ ⟨κ t, inferInstance⟩ := by
  have hj : Measurable (joint R) := (continuous_S.prodMap hR).measurable
  filter_upwards [kernel_projection measurable_fst h₁, kernel_projection measurable_snd h₂,
    kernel_invariant hj hi] with t ht₁ ht₂ hti
  exact ⟨⟨hj, hti⟩, ⟨measurable_fst, ht₁⟩, ⟨measurable_snd, ht₂⟩⟩

/-- Cover the exceptional fibers by a measurable null set and replace them
by a single good fiber. This does not require measurability of the predicate. -/
private theorem correct_fibers {Z : Type} [MeasurableSpace Z] (P : Z → Prop)
    {u : I → Z} (hu : Measurable u) (h : ∀ᵐ t ∂(volume : Measure I), P (u t)) :
    ∃ v : I → Z, Measurable v ∧ (∀ t, P (v t)) ∧ u =ᵐ[volume] v := by
  obtain ⟨t₀, ht₀⟩ := h.exists
  let E := {t : I | ¬ P (u t)}
  let F := toMeasurable volume E
  have hF : MeasurableSet F := measurableSet_toMeasurable _ _
  have hnull : volume F = 0 := (measure_toMeasurable E).trans (ae_iff.mp h)
  refine ⟨F.piecewise (fun _ => u t₀) u, Measurable.piecewise hF measurable_const hu, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ F
    · rw [Set.piecewise_eq_of_mem _ _ _ ht]
      exact ht₀
    rw [Set.piecewise_eq_of_notMem _ _ _ ht]
    by_contra he
    exact ht (subset_toMeasurable volume E he)
  · have ha : ∀ᵐ t ∂volume, t ∉ F := by simpa [ae_iff] using hnull
    filter_upwards [ha] with t ht
    exact (Set.piecewise_eq_of_notMem _ _ _ ht).symm

/-- The measure-level identities imply an everywhere-defined measurable
path of joinings, with the prescribed integral for every continuous test. -/
theorem joiningPath_of_projections [Nonempty Y] (hR : Continuous R)
    (ht : (ρ : Measure (I × Word × Y)).fst = volume)
    (h₁ : (ρ : Measure (I × Word × Y)).map (Prod.map id Prod.fst) = volume.prod (ν : Measure Word))
    (h₂ : (ρ : Measure (I × Word × Y)).map (Prod.map id Prod.snd) = volume.prod (μ : Measure Y))
    (hi : (ρ : Measure (I × Word × Y)).map (Prod.map id (joint R)) = ρ) :
    JoiningPath ν R μ ρ := by
  let κ := (ρ : Measure (I × Word × Y)).condKernel
  have hκ : (volume : Measure I) ⊗ₘ κ = (ρ : Measure (I × Word × Y)) := by
    rw [← ht]
    exact Measure.disintegrate _ _
  let u : I → ProbabilityMeasure (Word × Y) := fun t => ⟨κ t, inferInstance⟩
  have hu : Measurable u := κ.measurable.subtype_mk
  have hj : ∀ᵐ t ∂(volume : Measure I), Joining ν R μ (u t) :=
    ae_joining (κ := κ) hR (by rw [hκ]; exact h₁) (by rw [hκ]; exact h₂)
      (by rw [hκ]; exact hi)
  obtain ⟨θ, hm, hθ, he⟩ := correct_fibers (Joining ν R μ) hu hj
  refine ⟨θ, hm, hθ, fun f => ?_⟩
  have hf : Integrable f (ρ : Measure (I × Word × Y)) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← Measure.integral_condKernel hf, ht]
  apply integral_congr_ae
  filter_upwards [he] with t he'
  change (∫ p, f (t,p) ∂(u t : Measure (Word × Y))) = _
  rw [he']

/-- The necessary direction of Theorem 5.6 for any pair of generic points. -/
theorem time_upper {Y : Type} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {R : Y → Y} (hR : Continuous R)
    {ν : Law} {μ : ProbabilityMeasure Y} {a : Word} {y : Y}
    (ha : Tendsto (orbit S a) atTop (𝓝 ν))
    (hy : Tendsto (orbit R y) atTop (𝓝 μ))
    {ρ : ProbabilityMeasure (I × Word × Y)} (h : TimeLimit R a y ρ) :
    JoiningPath ν R μ ρ := by
  let : Nonempty Y := ⟨y⟩
  exact joiningPath_of_projections hR (h.timeMarginal ha) (h.wordProjection ha)
    (h.partnerProjection hy) (h.invariant hR)

end StationaryWords.Shift
