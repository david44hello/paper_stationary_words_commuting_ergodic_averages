-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words

noncomputable section
namespace StationaryWords.Words.Grids

open Set MeasureTheory Filter Topology

/-- The neighborhoods also work for an empty closed set. All limits are taken
in the original topology, independently of the compatible metric used here. -/
private theorem shrinking_opens {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.MetrizableSpace Z] {S : Set Z} (hs : IsClosed S) :
    ∃ U : ℕ → Set Z, (∀ n, IsOpen (U n)) ∧ (∀ n, S ⊆ U n) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : ℕ → Z) (x : Z),
        Tendsto v atTop (𝓝 x) → (∀ j, v j ∈ U (φ j)) → x ∈ S := by
  let _ := TopologicalSpace.metrizableSpaceMetric Z
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => Metric.thickening (r n) S, fun _ => Metric.isOpen_thickening,
    fun n => Metric.self_subset_thickening (by unfold r; positivity) S, ?_⟩
  intro φ hφ v x hv hmem
  rw [← hs.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨j, hj, hj'⟩ := ((Metric.tendsto_nhds.mp hv _ (half_pos hε)).and
    ((hr.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨y, hy, hdist⟩ := Metric.mem_thickening_iff.mp (hmem j)
  refine ⟨y, hy, (dist_triangle x (v j) y).trans_lt ?_⟩
  rw [dist_comm x, ← add_halves ε]
  exact add_lt_add hj (hdist.trans hj')

variable {k m : ℕ} {R : ℝ} {κ : Measure (Grid k m R)}
    {f : C(Word R, ℂ)} {δ : ℝ} {C K G : Set (Word R)} {A : Set (Grid k m R)}

/-- Perturb a single grid into the required conull set, keeping all shifts fixed.
The finitely many coordinate conditions give one neighborhood of the original grid. -/
private theorem transfer_grid {U W : Set (Word R)} (hu : IsOpen U) (hw : IsOpen W)
    (ha : A ∈ ae κ) {z : Grid k m R} (hz : z ∈ κ.support) (t : Vertex k m → ℤ)
    (h : ∀ i, together (t i) z i ∈ W ∧ ∀ j, j ≠ i → together (t i) z j ∈ U) :
    ∃ y ∈ κ.support ∩ A, ∀ i, together (t i) y i ∈ W ∧
      ∀ j, j ≠ i → together (t i) y j ∈ U := by
  let P (y : Grid k m R) := ∀ i, together (t i) y i ∈ W ∧
    ∀ j, j ≠ i → together (t i) y j ∈ U
  have hc (i j : Vertex k m) : Continuous (fun y : Grid k m R => together (t i) y j) :=
    continuous_pi fun n => (continuous_apply (t i + n)).comp (continuous_apply j)
  have hn : ∀ᶠ y in 𝓝 z, P y := by
    refine eventually_all.mpr fun i => ?_
    refine Eventually.and ?_ (eventually_all.mpr fun j => ?_)
    · exact (hw.preimage (hc i i)).mem_nhds (h i).1
    · by_cases hj : j = i
      · exact Eventually.of_forall fun _ hne => (hne hj).elim
      · have he : ∀ᶠ y in 𝓝 z, together (t i) y j ∈ U :=
          (hu.preimage (hc i j)).mem_nhds ((h i).2 j hj)
        exact he.mono fun _ hy _ => hy
  have hp := (Measure.mem_support_iff_forall z).mp hz {y | P y} hn
  have hm : ∀ᵐ y ∂κ, y ∈ κ.support ∩ A := inter_mem κ.support_mem_ae ha
  obtain ⟨y, hy, hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae hm)
  exact ⟨y, hy', hy⟩

/-- One subsequence of the entire array of shifted grids gives all pivot limits. -/
public theorem pivot_compact (hC : IsCompact C) (hK : IsCompact K) (hG : K ⊆ G)
    (ho : ∀ x ∈ C, δ < osc f x) (ha : A ∈ ae κ)
    (hr : ∀ U : Set (Word R), IsOpen U → K ⊆ U → ∀ L : ℕ,
      ∃ z ∈ κ.support, ∃ t : Vertex k m → ℤ,
        (∀ i, together (t i) z i ∈ C ∧ ∀ h, h ≠ i → together (t i) z h ∈ U) ∧
        ∀ i h, i ≠ h → (L : ℤ) ≤ |t i - t h|) :
    PivotWitnesses κ f δ G A := by
  obtain ⟨U, hu, hku, hlimK⟩ := shrinking_opens hK.isClosed
  obtain ⟨W, hw, hcw, hlimC⟩ := shrinking_opens hC.isClosed
  have step (L : ℕ) : ∃ (z : Grid k m R) (t : Vertex k m → ℤ), z ∈ κ.support ∩ A ∧
      (∀ i, together (t i) z i ∈ W L ∧ ∀ h, h ≠ i → together (t i) z h ∈ U L) ∧
      ∀ i h, i ≠ h → (L : ℤ) ≤ |t i - t h| := by
    obtain ⟨z, hz, t, ht, hsep⟩ := hr (U L) (hu L) (hku L) L
    obtain ⟨y, hy, hyt⟩ := transfer_grid (hu L) (hw L) ha hz t
      (fun i => ⟨hcw L (ht i).1, (ht i).2⟩)
    exact ⟨y, t, hy, hyt, hsep⟩
  choose z t hz hmem hsep using step
  let shifts (L : ℕ) (i : Vertex k m) := together (t L i) (z L)
  obtain ⟨w, φ, hφ, hconv⟩ := CompactSpace.tendsto_subseq shifts
  refine ⟨z ∘ φ, fun i j => t (φ j) i, w, fun j => hz (φ j), ?_, ?_⟩
  · intro i
    have hi : Tendsto (fun j => together (t (φ j) i) (z (φ j))) atTop (𝓝 (w i)) :=
      tendsto_pi_nhds.mp hconv i
    refine ⟨hi, ho _ ?_, fun h hne => hG ?_⟩
    · exact hlimC φ hφ _ _ (tendsto_pi_nhds.mp hi i) fun j => (hmem (φ j) i).1
    · exact hlimK φ hφ _ _ (tendsto_pi_nhds.mp hi h) fun j => (hmem (φ j) i).2 h hne
  · intro i h hne
    exact tendsto_atTop_mono (fun j => hsep (φ j) i h hne)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)

end StationaryWords.Words.Grids
