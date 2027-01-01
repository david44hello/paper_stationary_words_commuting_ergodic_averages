-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
open scoped ENNReal

theorem continuous_corr (n : ℕ) :
    Continuous (fun p : Word × Word => corr p.1 p.2 n) := by
  have hs : Continuous square := by
    change Continuous (fun p : Word × Word => (S p.1, S p.2))
    exact (continuous_S.comp continuous_fst).prodMk
      (continuous_S.comp continuous_snd)
  have he : Continuous (fun a : Word => sign (a 0)) := by
    have hb : Continuous sign := continuous_of_discreteTopology
    exact hb.comp (continuous_apply 0)
  have hp : Continuous productSign := by
    unfold productSign
    exact (he.comp continuous_fst).mul (he.comp continuous_snd)
  have hsum (s : Finset ℕ) :
      Continuous (fun p : Word × Word =>
        ∑ i ∈ s, productSign (square^[i] (square p))) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hp.comp ((hs.iterate i).comp hs)).add ih
  have hscale : Continuous (fun _ : Word × Word =>
      ((↑(n + 1) : ℝ)⁻¹)) := continuous_const
  unfold corr birkhoffAverage
  exact hscale.smul (hsum (Finset.range (n + 1)))

theorem cluster_iff_balls (b : ℝ) (f : ℕ → ℝ) :
    MapClusterPt b atTop f ↔
      ∀ k N : ℕ, ∃ n ≥ N, f n ∈ Metric.ball b (1 / ((k : ℝ) + 1)) := by
  change NeBot (𝓝 b ⊓ Filter.map f atTop) ↔ _
  constructor
  · intro h k N
    letI : NeBot (𝓝 b ⊓ Filter.map f atTop) := h
    have hball : Metric.ball b (1 / ((k : ℝ) + 1)) ∈ 𝓝 b :=
      Metric.ball_mem_nhds b (by positivity)
    have himage : f '' Ici N ∈ Filter.map f atTop := by
      change ∀ᶠ n in atTop, f n ∈ f '' Ici N
      exact (eventually_ge_atTop N).mono fun n hn => ⟨n, hn, rfl⟩
    have hm : Metric.ball b (1 / ((k : ℝ) + 1)) ∩ (f '' Ici N) ∈
        𝓝 b ⊓ Filter.map f atTop :=
      Filter.mem_inf_iff.mpr ⟨_, hball, _, himage, rfl⟩
    obtain ⟨y, hy, n, hn, rfl⟩ := Filter.nonempty_of_mem hm
    exact ⟨n, hn, hy⟩
  · intro h
    refine ⟨?_⟩
    intro he
    have hempty : (∅ : Set ℝ) ∈ 𝓝 b ⊓ Filter.map f atTop := by
      rw [he]
      simp
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_inf_iff.mp hempty
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (show ∀ᶠ n in atTop, f n ∈ V from hV)
    obtain ⟨n, hn, hfn⟩ := h k N
    have hmem : f n ∈ U ∩ V :=
      ⟨hball (Metric.ball_subset_ball hk.le hfn), hN n hn⟩
    rw [← hUV] at hmem
    exact hmem

private def hit (b : ℝ) (k N : ℕ) : Set (Word × Word) :=
  {p | ∃ n ≥ N, corr p.1 p.2 n ∈ Metric.ball b (1 / ((k : ℝ) + 1))}

private lemma isOpen_hit (b : ℝ) (k N : ℕ) :
    IsOpen (hit b k N) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨n, hn, hpn⟩ := hp
  have hm : (fun q : Word × Word => corr q.1 q.2 n) ⁻¹'
      Metric.ball b (1 / ((k : ℝ) + 1)) ∈ 𝓝 p :=
    (Metric.isOpen_ball.preimage (continuous_corr n)).mem_nhds hpn
  exact Filter.mem_of_superset hm fun q hq => ⟨n, hn, hq⟩

private lemma isOpen_section_gt (μ : Measure Word)
    (U : Set (Word × Word)) (hU : IsOpen U) (r : ℝ≥0∞) :
    IsOpen {a : Word | r < μ {z : Word | (a, z) ∈ U}} := by
  apply isClosed_compl_iff.mp
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp ha
  have hle (n : ℕ) : μ {z : Word | (u n, z) ∈ U} ≤ r :=
    le_of_not_gt (hu n)
  let A : ℕ → Set Word :=
    fun n => {z | ∀ m ≥ n, (u m, z) ∈ U}
  have hmono : Monotone A := by
    intro i j hij z hz m hm
    exact hz m (hij.trans hm)
  have hsub : {z : Word | (a, z) ∈ U} ⊆ ⋃ n, A n := by
    intro z hz
    have hc : Continuous (fun x : Word => (x, z)) :=
      continuous_id.prodMk continuous_const
    have hop : IsOpen {x : Word | (x, z) ∈ U} :=
      hU.preimage hc
    have hev : ∀ᶠ n in atTop, (u n, z) ∈ U :=
      hlim (hop.mem_nhds hz)
    exact mem_iUnion.mpr (eventually_atTop.mp hev)
  change ¬ r < μ {z : Word | (a, z) ∈ U}
  apply not_lt_of_ge
  refine (measure_mono hsub).trans ?_
  apply le_of_tendsto (tendsto_measure_iUnion_atTop hmono)
  apply Eventually.of_forall
  intro n
  refine le_trans (measure_mono ?_) (hle n)
  intro z hz
  exact hz n le_rfl

private lemma full_mass_iff_rat (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    1 ≤ t ↔
      ∀ q : {q : ℚ // (q : ℝ) < 1}, ENNReal.ofReal (q.val : ℝ) < t := by
  constructor
  · intro h q
    apply lt_of_lt_of_le _ h
    have hq : ENNReal.ofReal (q.val : ℝ) < ENNReal.ofReal (1 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr q.property
    simpa only [ENNReal.ofReal_one] using hq
  · intro h
    by_contra! hlt
    have hr : t.toReal < (1 : ℝ) := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr hlt
    obtain ⟨q, hq, hq1⟩ := exists_rat_btwn hr
    have hle := ENNReal.ofReal_le_ofReal hq.le
    rw [ENNReal.ofReal_toReal ht] at hle
    exact (not_lt_of_ge hle) (h ⟨q, hq1⟩)

private lemma isGδ_ae_open (μ : Measure Word) [IsProbabilityMeasure μ]
    (U : Set (Word × Word)) (hU : IsOpen U) :
    IsGδ {a : Word | ∀ᵐ z ∂μ, (a, z) ∈ U} := by
  have heq : {a : Word | ∀ᵐ z ∂μ, (a, z) ∈ U} =
      ⋂ q : {q : ℚ // (q : ℝ) < 1},
        {a : Word | ENNReal.ofReal (q.val : ℝ) < μ {z : Word | (a, z) ∈ U}} := by
    ext a
    simp only [mem_setOf_eq, mem_iInter]
    have hc : Continuous (fun z : Word => (a, z)) :=
      continuous_const.prodMk continuous_id
    have hm : MeasurableSet {z : Word | (a, z) ∈ U} :=
      (hU.preimage hc).measurableSet
    rw [ae_iff]
    change μ ({z : Word | (a, z) ∈ U}ᶜ) = 0 ↔ _
    rw [measure_compl hm (measure_ne_top μ _), measure_univ,
      tsub_eq_zero_iff_le]
    exact full_mass_iff_rat _ (measure_ne_top μ _)
  rw [heq]
  exact IsGδ.iInter fun q =>
    (isOpen_section_gt μ U hU (ENNReal.ofReal (q.val : ℝ))).isGδ

private lemma isGδ_ae_cluster (ν : Law) (b : ℝ) :
    IsGδ {a : Word | ∀ᵐ z ∂(ν : Measure Word),
      MapClusterPt b atTop (corr a z)} := by
  have heq : {a : Word | ∀ᵐ z ∂(ν : Measure Word),
      MapClusterPt b atTop (corr a z)} =
      ⋂ k : ℕ, ⋂ N : ℕ,
        {a : Word | ∀ᵐ z ∂(ν : Measure Word), (a, z) ∈ hit b k N} := by
    ext a
    simp only [mem_setOf_eq, mem_iInter, cluster_iff_balls, ae_all_iff, hit]
  rw [heq]
  exact IsGδ.iInter fun k => IsGδ.iInter fun N =>
    isGδ_ae_open (ν : Measure Word) (hit b k N) (isOpen_hit b k N)

theorem exceptional_isGδ (ν : Law) : IsGδ (exceptional ν) := by
  have hK : IsClosed (K ν) := by
    unfold K
    apply Measure.isClosed_support
  have heq : exceptional ν =
      K ν ∩
        ({a : Word | ∀ᵐ z ∂(ν : Measure Word),
            MapClusterPt (1 : ℝ) atTop (corr a z)} ∩
         {a : Word | ∀ᵐ z ∂(ν : Measure Word),
            MapClusterPt (-1 : ℝ) atTop (corr a z)}) := by
    ext a
    simp only [exceptional, mem_setOf_eq, mem_inter_iff, Matches]
    constructor
    · rintro ⟨ha, h⟩
      exact ⟨ha, h.mono (fun _ hz => hz.1), h.mono (fun _ hz => hz.2)⟩
    · rintro ⟨ha, hp, hm⟩
      exact ⟨ha, hp.and hm⟩
  rw [heq]
  exact hK.isGδ.inter ((isGδ_ae_cluster ν 1).inter (isGδ_ae_cluster ν (-1)))

end StationaryWords.Shift
