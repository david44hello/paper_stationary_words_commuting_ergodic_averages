-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma cluster_iff_basis {X : Type*} [TopologicalSpace X]
    {B : Set (Set X)} (hB : TopologicalSpace.IsTopologicalBasis B)
    (θ : X) (u : ℕ → X) :
    MapClusterPt θ atTop u ↔
      ∀ U : B, θ ∈ U.val → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ u n ∈ U.val := by
  change (𝓝 θ ⊓ Filter.map u atTop).NeBot ↔ _
  rw [Filter.inf_neBot_iff]
  constructor
  · intro h U hθ N
    have ht : u '' Ici N ∈ Filter.map u atTop := by
      apply Filter.mem_map.mpr
      exact mem_of_superset (Ici_mem_atTop N) (fun n hn => ⟨n, hn, rfl⟩)
    obtain ⟨x, hx, n, hn, rfl⟩ :=
      h ((hB.isOpen U.property).mem_nhds hθ) ht
    exact ⟨n, hn, hx⟩
  · intro h s hs t ht
    obtain ⟨U, hU, hθ, hUs⟩ := hB.mem_nhds_iff.mp hs
    obtain ⟨N, hN⟩ := mem_atTop_sets.mp (Filter.mem_map.mp ht)
    obtain ⟨n, hn, hnu⟩ := h ⟨U, hU⟩ hθ N
    exact ⟨u n, hUs hnu, hN n hn⟩

private lemma measurable_mapCluster_event {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (u : Y → ℕ → X) (θ : X)
    (hu : ∀ n, Continuous fun y => u y n) :
    MeasurableSet {y | MapClusterPt θ atTop (u y)} := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  letI : Countable ↥B := hBc.to_subtype
  have hset : {y | MapClusterPt θ atTop (u y)} =
      ⋂ U : B, ⋂ (_ : θ ∈ U.val), ⋂ N : ℕ,
        ⋃ n : ℕ, ⋃ (_ : N ≤ n), {y | u y n ∈ U.val} := by
    ext y
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
    exact cluster_iff_basis hB θ (u y)
  rw [hset]
  refine MeasurableSet.iInter fun U => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => ?_
  exact ((hB.isOpen U.property).preimage (hu n)).measurableSet

private lemma continuous_orbit_partner {R : Y → Y} (hR : Continuous R)
    (a : Word) (n : ℕ) :
    Continuous (fun y : Y => orbit (joint R) (a, y) n) := by
  have hT : Continuous (joint R) := by
    unfold joint
    exact (continuous_S.comp continuous_fst).prodMk (hR.comp continuous_snd)
  have hinit : Continuous (fun y : Y => joint R (a, y)) :=
    hT.comp (continuous_const.prodMk continuous_id)
  rw [continuous_iff_continuousAt]
  intro y
  unfold ContinuousAt
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  change Tendsto
    (fun z : Y => ∫ x, f x ∂empiricalMeasure (joint R) (joint R (a, z)) n)
    (𝓝 y) (𝓝 (∫ x, f x ∂empiricalMeasure (joint R) (joint R (a, y)) n))
  have heval (z : Y) :
      (∫ x, f x ∂empiricalMeasure (joint R) (joint R (a, z)) n) =
        birkhoffAverage ℝ (joint R) f (n + 1) (joint R (a, z)) := by
    apply integral_empiricalMeasure_eq_birkhoffaverage
    all_goals
      first
      | exact f.continuous
      | exact f.continuous.measurable
      | exact f.continuous.stronglyMeasurable
      | exact hT
      | exact hT.measurable
      | infer_instance
  simp only [heval]
  have hsum (s : Finset ℕ) : Continuous (fun z : Y =>
      ∑ i ∈ s, f ((joint R)^[i] (joint R (a, z)))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hi' : Continuous (fun z : Y =>
          f ((joint R)^[i] (joint R (a, z)))) :=
        f.continuous.comp ((hT.iterate i).comp hinit)
      exact hi'.add ih
  have hc : Continuous (fun z : Y =>
      birkhoffAverage ℝ (joint R) f (n + 1) (joint R (a, z))) := by
    unfold birkhoffAverage birkhoffSum
    have hcst : Continuous (fun _ : Y => (((n + 1 : ℕ) : ℝ)⁻¹)) :=
      continuous_const
    exact hcst.smul (hsum (Finset.range (n + 1)))
  exact hc.continuousAt

theorem measurable_cluster {R : Y → Y} (hR : Continuous R) (a : Word)
    (θ : ProbabilityMeasure (Word × Y)) :
    MeasurableSet {y | θ ∈ limits R a y} := by
  exact measurable_mapCluster_event (fun y => orbit (joint R) (a, y)) θ
    (fun n => continuous_orbit_partner hR a n)

theorem simultaneous_mapCluster {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (u : Y → ℕ → X) (μ : ProbabilityMeasure Y)
    (E : Set X)
    (he : ∀ θ ∈ E, ∀ᵐ y ∂(μ : Measure Y), MapClusterPt θ atTop (u y)) :
    ∀ᵐ y ∂(μ : Measure Y), E ⊆ {θ | MapClusterPt θ atTop (u y)} := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  letI : Countable ↥B := hBc.to_subtype
  have hhit : ∀ᵐ y ∂(μ : Measure Y), ∀ U : B,
      (U.val ∩ E).Nonempty →
        (U.val ∩ {θ | MapClusterPt θ atTop (u y)}).Nonempty := by
    refine ae_all_iff.mpr fun U => ?_
    by_cases hU : (U.val ∩ E).Nonempty
    · obtain ⟨φ, hφU, hφE⟩ := hU
      filter_upwards [he φ hφE] with y hy
      exact fun _ => ⟨φ, hφU, hy⟩
    · exact Eventually.of_forall fun _ h => (hU h).elim
  filter_upwards [hhit] with y hy
  intro θ hθ
  apply (cluster_iff_basis hB θ (u y)).mpr
  intro U hθU
  obtain ⟨φ, hφU, hφ⟩ := hy U ⟨θ, hθU, hθ⟩
  exact (cluster_iff_basis hB φ (u y)).mp hφ U hφU

theorem simultaneous_limits (R : Y → Y) (a : Word) (μ : ProbabilityMeasure Y)
    (E : Set (ProbabilityMeasure (Word × Y)))
    (he : ∀ θ ∈ E, ∀ᵐ y ∂(μ : Measure Y), θ ∈ limits R a y) :
    ∀ᵐ y ∂(μ : Measure Y), E ⊆ limits R a y := by
  exact simultaneous_mapCluster (fun y => orbit (joint R) (a, y)) μ E he

end StationaryWords.Shift
