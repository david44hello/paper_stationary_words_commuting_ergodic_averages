-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Correlation
public import StationaryWords.Orbit
public import StationaryWords.Diagonal
public import StationaryWords.Transitive
public import StationaryWords.Density
public import StationaryWords.ClosedSupport
public import StationaryWords.Generic
public import StationaryWords.Cluster
public import StationaryWords.Residual
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

section Factor
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem project_limit {T : X → X} {U : Y → Y} {f : X → Y}
    (hf : Continuous f) (hc : Function.Semiconj f T U) {x : X}
    {φ : ℕ → ℕ} {ρ : ProbabilityMeasure X}
    (h : Tendsto (orbit T x ∘ φ) atTop (𝓝 ρ)) :
    Tendsto (orbit U (f x) ∘ φ) atTop (𝓝 (ρ.map f)) := by
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf
  simpa only [Function.comp_def, orbit_map hf hc] using hp

end Factor

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

omit [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem continuous_joint {R : Y → Y} (h : Continuous R) : Continuous (joint R) :=
  (continuous_S.comp continuous_fst).prodMk (h.comp continuous_snd)

omit [CompactSpace Y] in
private theorem orbit_correlation (R : Y → Y) (a z : Word) (y : Y) (n : ℕ) :
    (∫ p, productSign (p.1, p.2.1) ∂(orbit (Prod.map S (joint R)) (a,z,y) n :
      Measure (Word × Word × Y))) = corr a z n := by
  change (∫ p, productSign (p.1, p.2.1) ∂empiricalMeasure (Prod.map S (joint R))
    (S a, S z, R y) n) = _
  rw [integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring NNReal ℝ]
  simp only [corr, birkhoffAverage, birkhoffSum, square, joint, Prod.map_iterate,
    Prod.map_apply]

/-- Matching a generic name along one subsequence is enough to realize its
joining. The triple empirical limit is concentrated on equal first two words. -/
theorem matching_transfers {R : Y → Y} (hR : Continuous R)
    {a z : Word} {y : Y} {θ : ProbabilityMeasure (Word × Y)}
    (hm : Matches a z)
    (hg : Tendsto (orbit (joint R) (z,y)) atTop (𝓝 θ)) : θ ∈ limits R a y := by
  let T := Prod.map S (joint R)
  let x := (a,z,y)
  let f : Word × Word × Y → Word × Y := fun p => (p.1,p.2.2)
  have hT : Continuous T := (continuous_S.comp continuous_fst).prodMk
    ((continuous_joint hR).comp continuous_snd)
  obtain ⟨φ, hφ, hc⟩ := hm.1.tendsto_subseq
  obtain ⟨ρ, ψ, hψ, hρ⟩ := CompactSpace.tendsto_subseq (orbit T x ∘ φ)
  have hindex : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have ht : Tendsto (orbit T x ∘ (φ ∘ ψ)) atTop (𝓝 ρ) := hρ
  have hinv := orbit_invariant hT (MapClusterPt.of_comp hindex ht.mapClusterPt)
  have hone : (∫ p, productSign (p.1,p.2.1) ∂(ρ : Measure (Word × Word × Y))) = 1 := by
    have hcont : Continuous (fun p : Word × Word × Y => productSign (p.1,p.2.1)) :=
      continuous_productSign.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    apply tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hcont ht)
    simpa only [Function.comp_def, T, x, orbit_correlation] using hc.comp hψ.tendsto_atTop
  have hdiag := diagonal_limit hinv hone
  have heq : ρ.map f = ρ.map Prod.snd := by
    apply Subtype.ext
    apply Measure.map_congr
    filter_upwards [hdiag] with p hp
    exact Prod.ext hp rfl
  have hfirst := project_limit (f := f) (U := joint R)
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) (fun _ => rfl) ht
  have hsecond := project_limit (f := Prod.snd) (U := joint R)
    continuous_snd (fun _ => rfl) ht
  have e : ρ.map Prod.snd = θ := tendsto_nhds_unique hsecond (hg.comp hindex)
  rw [heq, e] at hfirst
  exact MapClusterPt.of_comp hindex hfirst.mapClusterPt


/-- Any pair limit has the prescribed marginals once the second coordinate is
generic. Uniqueness on the first support is enough, without a rate of convergence. -/
theorem limit_is_joining {ν : Law} (hν : Stationary ν) (hu : UniqueInvariant ν)
    {a : Word} (ha : a ∈ K ν) {R : Y → Y} (hR : Continuous R)
    {μ : ProbabilityMeasure Y} {y : Y} (hy : Tendsto (orbit R y) atTop (𝓝 μ))
    {θ : ProbabilityMeasure (Word × Y)} (ht : θ ∈ limits R a y) : Joining ν R μ θ := by
  change MapClusterPt θ atTop (orbit (joint R) (a, y)) at ht
  obtain ⟨φ, hφ, h⟩ := ht.tendsto_subseq
  have hfst : MapClusterPt (θ.map Prod.fst) atTop (orbit S a) :=
    MapClusterPt.of_comp hφ.tendsto_atTop
      (project_limit (U := S) continuous_fst (fun _ => rfl) h).mapClusterPt
  have hsnd := project_limit (U := R) continuous_snd (fun _ => rfl) h
  have ef := hu _ (orbit_invariant continuous_S hfst) (invariant_on_support hν ha hfst)
  have es := tendsto_nhds_unique hsnd (hy.comp hφ.tendsto_atTop)
  exact ⟨orbit_invariant (continuous_joint hR) ht, ⟨measurable_fst, congrArg Subtype.val ef⟩,
    ⟨measurable_snd, congrArg Subtype.val es⟩⟩

/-- Use a joining's first marginal to match names and the second to descend the
resulting conull set. The second marginal goes through a Borel cluster event. -/
theorem ae_one_joining {ν : Law} {a : Word} (ha : a ∈ exceptional ν)
    {R : Y → Y} (hR : Continuous R) {μ : ProbabilityMeasure Y}
    {θ : ProbabilityMeasure (Word × Y)} (hj : Joining ν R μ θ)
    (he : Ergodic (joint R) θ) :
    ∀ᵐ y ∂(μ : Measure Y), θ ∈ limits R a y := by
  have hp := hj.2.1.quasiMeasurePreserving.ae ha.2
  rw [← hj.2.2.map_eq, ae_map_iff measurable_snd.aemeasurable (measurable_cluster hR a θ)]
  filter_upwards [hp, ae_orbit_generic (μ := θ) he] with p hm hg
  exact matching_transfers hR hm hg

theorem realizes_ergodic {ν : Law} (hν : Stationary ν) (hu : UniqueInvariant ν)
    {a : Word} (ha : a ∈ exceptional ν) {R : Y → Y} (hR : Continuous R)
    {μ : ProbabilityMeasure Y} (he : Ergodic R μ) : RealizesErgodic ν a R μ := by
  have hl := simultaneous_limits R a μ {θ | Joining ν R μ θ ∧ Ergodic (joint R) θ}
    (fun _ hj => ae_one_joining ha hR hj.1 hj.2)
  filter_upwards [hl, ae_orbit_generic (μ := μ) he] with y hyl hy
  exact ⟨hyl, fun _ ht => limit_is_joining hν hu ha.1 hR hy ht⟩

/-- Theorem 5.4. The matching point and the dynamical hypotheses are used
explicitly, as in the reference to Theorems 5.2 and 5.3 in the statement. -/
theorem support_ergodic : SupportErgodic := by
  intro ν hν hw hm hu he
  refine ⟨exceptional_dense hν hm he, exceptional_isGδ ν, exceptional_null hw, ?_,
    transitive_of_mixing hw⟩
  intro a ha Z _ _ _ _ R μ hR
  exact realizes_ergodic hν hu ha R.continuous hR

end StationaryWords.Shift
