-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped ENNReal
namespace Lists

variable {ν : Law} {a : Word} {d : ℕ}

def tol (m : ℕ) : ℝ := (1/2:ℝ)^m

theorem tol_pos (m : ℕ) : 0 < tol m := by unfold tol; positivity

theorem tol_tendsto : Tendsto tol atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

/-- A large compact set for one accuracy. Each tuple can choose its own
prefix length. The compact set is common to the whole tuple. -/
def goodAt (ν : Law) (hd : 0 < d) (m : ℕ) : Set Word :=
  {a | ∃ G : Set Word, IsCompact G ∧ (ν : Measure Word) Gᶜ < ENNReal.ofReal (tol m) ∧
    ∀ z : Fin d → Word, (∀ i, z i ∈ G) →
      ∃ N : ℕ, m ≤ N ∧ pieceError hd a z N < tol m}

theorem goodAt_of_fits (ha : fits ν a) (hd : 0 < d) (m : ℕ) :
    a ∈ goodAt ν hd m := by
  obtain ⟨G,hG,hν,hfit⟩ := ha
  have hp : ENNReal.ofReal (tol m) ≠ 0 := (ENNReal.ofReal_pos.mpr (tol_pos m)).ne'
  obtain ⟨C,hC,hc,he⟩ := hG.exists_isCompact_sdiff_lt (measure_ne_top (ν : Measure Word) G) hp
  refine ⟨C,hc,?_,?_⟩
  · refine lt_of_le_of_lt ?_ he
    apply measure_mono_ae
    filter_upwards [hν] with x hx
    exact fun h => ⟨hx,h⟩
  intro z hz
  obtain ⟨φ,hφ,ht⟩ := hfit d hd z (fun i => hC (hz i))
  obtain ⟨k,hk,hk'⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).and
    (ht.eventually (gt_mem_nhds (tol_pos m)))).exists
  exact ⟨φ k,hk,hk'⟩

theorem fit_subseq {z : Fin d → Word} (hd : 0 < d)
    (h : ∀ᶠ m in atTop, ∃ N : ℕ, m ≤ N ∧ pieceError hd a z N < tol m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => pieceError hd a z (φ j)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  choose f hf hf' using fun j => hM (j+M) (Nat.le_add_left _ _)
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono hf (tendsto_add_atTop_nat M)
  have hs : Tendsto (fun j => pieceError hd a z (f j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tol_tendsto.comp (tendsto_add_atTop_nat M))
      (fun _ => by unfold pieceError; positivity) (fun j => (hf' j).le)
  exact (show MapClusterPt 0 atTop (pieceError hd a z) from
    MapClusterPt.of_comp ht hs.mapClusterPt).tendsto_subseq

theorem fits_of_goodAt (h : ∀ d : ℕ, ∀ hd : 0 < d, ∀ m, a ∈ goodAt ν hd m) : fits ν a := by
  choose G hc he hfit using h
  let H : Set Word := {x | ∀ d : ℕ, ∀ hd : 0 < d, ∀ᶠ m in atTop, x ∈ G d hd m}
  refine ⟨H,?_,?_,?_⟩
  · simp only [H, eventually_atTop, ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun d => MeasurableSet.iInter fun hd =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (hc d hd i).measurableSet
  · simp only [H, mem_ofPred, ae_all_iff]
    intro d hd
    have hs : Summable tol := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsmall : (∑' m, (ν : Measure Word) (G d hd m)ᶜ) ≠ ⊤ := by
      refine ne_of_lt ((ENNReal.tsum_le_tsum (fun m => (he d hd m).le)).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (tol_pos m).le) hs]
      exact ENNReal.ofReal_lt_top
    simpa only [mem_compl_iff,not_not] using ae_eventually_notMem hsmall
  intro d hd z hz
  have hG : ∀ᶠ m in atTop, ∀ i, z i ∈ G d hd m :=
    eventually_all.mpr fun i => hz i d hd
  exact fit_subseq hd (hG.mono fun m hm => hfit d hd m z hm)

private theorem tube_section {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X × Y)} (ho : IsOpen U) {D : Set Y} (hc : IsCompact D)
    {a : X} (h : ∀ y ∈ D, (a,y) ∈ U) : ∀ᶠ x in 𝓝 a, ∀ y ∈ D, (x,y) ∈ U := by
  have he : ({a} : Set X) ×ˢ D ⊆ U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = a at hx
    subst x
    exact h y hy
  obtain ⟨V,W,hv,_,ha,hdw,hvw⟩ := generalized_tube_lemma isCompact_singleton hc ho he
  filter_upwards [hv.mem_nhds (ha (mem_singleton a))] with x hx
  exact fun y hy => hvw ⟨hx,hdw hy⟩

private theorem tuple_compact {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {G : Set X} (hG : IsCompact G) (d : ℕ) :
    IsCompact {z : Fin d → X | ∀ i, z i ∈ G} := by
  apply IsClosed.isCompact
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => hG.isClosed.preimage (continuous_apply i)

private theorem open_some {X : Type} [TopologicalSpace X] {u : ℕ → X → ℝ}
    (h : ∀ N, Continuous (u N)) (m : ℕ) :
    IsOpen {p | ∃ N, m ≤ N ∧ u N p < tol m} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨n,hn,hx⟩
  exact mem_of_superset ((isOpen_lt (h n) continuous_const).mem_nhds hx)
    (fun _ hy => ⟨n,hn,hy⟩)

theorem goodAt_open (ν : Law) (hd : 0 < d) (m : ℕ)
    (hcont : ∀ N, Continuous (fun p : Word × (Fin d → Word) => pieceError hd p.1 p.2 N)) :
    IsOpen (goodAt ν hd m) := by
  let u (N : ℕ) (p : Word × (Fin d → Word)) := pieceError hd p.1 p.2 N
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨G,hG,hμ,h⟩
  have ho := open_some (u := u) hcont m
  filter_upwards [tube_section ho (tuple_compact hG d) (a := a) h] with x hx
  exact ⟨G,hG,hμ,hx⟩

theorem fits_isGδ (ν : Law)
    (hcont : ∀ {d : ℕ} (hd : 0 < d) (N : ℕ),
      Continuous (fun p : Word × (Fin d → Word) => pieceError hd p.1 p.2 N)) :
    IsGδ {a | fits ν a} := by
  have he : {a | fits ν a} = ⋂ d, ⋂ hd : 0 < d, ⋂ m, goodAt ν hd m := by
    ext a
    simp only [mem_iInter, mem_ofPred]
    exact ⟨fun h _ hd m => goodAt_of_fits h hd m, fits_of_goodAt⟩
  rw [he]
  exact IsGδ.iInter fun _ => IsGδ.iInter fun hd => IsGδ.iInter fun m =>
    (goodAt_open ν hd m (hcont hd)).isGδ

end Lists

end StationaryWords.Shift
