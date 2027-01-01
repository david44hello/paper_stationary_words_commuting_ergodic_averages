-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words

noncomputable section
namespace StationaryWords.Words
open MeasureTheory Filter
open scoped ENNReal

/-! Positive mixtures retain absolute continuity of every component. We use
a countable mixture for common domination and a finite uniform one for the
cyclic translations of the grid. -/

section Mixtures

variable {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

private def mix (w : I → ℝ≥0∞) (μ : I → Measure X) : Measure X :=
  Measure.sum fun i => w i • μ i

private lemma mix_map (w : I → ℝ≥0∞) (μ : I → Measure X) {f : X → Y} (hf : Measurable f) :
    (mix w μ).map f = mix w (fun i => (μ i).map f) := by
  unfold mix
  rw [Measure.map_sum hf.aemeasurable]
  exact congrArg Measure.sum (funext fun i => Measure.map_smul (w i) hf.aemeasurable)

private lemma mix_const {w : I → ℝ≥0∞} (hw : ∑' i, w i = 1) (ν : Measure X) :
    mix w (fun _ => ν) = ν := by
  ext s hs
  rw [mix, Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul, ENNReal.tsum_mul_right, hw, one_mul]

private lemma mix_le {w : I → ℝ≥0∞} (hw : ∑' i, w i = 1)
    {μ : I → Measure X} {ν : Measure X} (h : ∀ i, μ i ≤ ν) :
    mix w μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [mix, Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑' i, w i * ν s := tsum_le_tsum fun i => mul_le_mul_right (h i s) _
    _ = _ := by rw [ENNReal.tsum_mul_right, hw, one_mul]

private lemma mix_invariant (w : I → ℝ≥0∞) {μ : I → Measure X} {f : X → X}
    (hf : Measurable f) (h : ∀ i, (μ i).map f = μ i) :
    (mix w μ).map f = mix w μ := by
  rw [mix_map _ _ hf]
  exact congrArg (mix w) (funext h)

private lemma mix_ae [Countable I] (w : I → ℝ≥0∞) {μ : I → Measure X} {p : X → Prop}
    (h : ∀ i, ∀ᵐ x ∂μ i, p x) : ∀ᵐ x ∂mix w μ, p x :=
  Measure.ae_sum_iff.mpr fun i => Measure.ae_smul_measure (h i) (w i)

private lemma mix_ac {w : I → ℝ≥0∞} {μ : I → Measure X} (i : I) (hi : w i ≠ 0) :
    μ i ≪ mix w μ :=
  Measure.absolutelyContinuous_sum_right i (Measure.absolutelyContinuous_smul hi)

private lemma positive_weights (I : Type) [Countable I] [Nonempty I] :
    ∃ w : I → ℝ≥0∞, (∀ i, w i ≠ 0) ∧ ∑' i, w i = 1 := by
  obtain ⟨a, ha, hsum⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero I
  obtain ⟨j⟩ := ‹Nonempty I›
  have hpos : 0 < ∑' i, a i := (ha j).trans_le (le_tsum a j)
  refine ⟨fun i => (∑' t, a t)⁻¹ * a i,
    fun i => mul_ne_zero (ENNReal.inv_ne_zero.mpr hsum.ne) (ha i).ne', ?_⟩
  rw [ENNReal.tsum_mul_left, ENNReal.inv_mul_cancel hpos.ne' hsum.ne]

end Mixtures

/-- The common coupling in Theorem 6.3 dominates each member in the sense
of absolute continuity. The index type can be finite or countably infinite. -/
public theorem common_coupling {k m : ℕ} {R : ℝ} {I : Type} [Countable I] [Nonempty I]
    {γ : Measure (Word R)} (κ : I → Measure (Grid k m R)) (h : ∀ i, Coupling γ (κ i)) :
    ∃ ρ : Measure (Grid k m R), Coupling γ ρ ∧ ∀ i, κ i ≪ ρ := by
  obtain ⟨w, hw, hw₁⟩ := positive_weights I
  obtain ⟨j⟩ := ‹Nonempty I›
  have hm := (h j).1.2.measurable
  refine ⟨mix w κ, ⟨⟨?_, hm, mix_invariant w hm (fun i => (h i).1.2.map_eq)⟩,
    ?_, mix_ae w (fun i => (h i).2.2)⟩, fun i => mix_ac i (hw i)⟩
  · constructor
    rw [mix, Measure.sum_apply _ MeasurableSet.univ]
    have hm₁ (i : I) : κ i Set.univ = 1 := (h i).1.1.measure_univ
    simp only [smul_apply, smul_eq_mul, hm₁, mul_one, hw₁]
  · intro v
    rw [mix_map _ _ (measurable_pi_apply v)]
    have he (i : I) : (κ i).map (fun z => z v) = γ := (h i).2.1 v
    simp only [he, mix_const hw₁]

private lemma push_invariant {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {S : X → X} {T : Y → Y} {f : X → Y}
    (hs : MeasurePreserving S μ μ) (ht : Measurable T) (hf : Measurable f)
    (he : T ∘ f = f ∘ S) : (μ.map f).map T = μ.map f := by
  rw [Measure.map_map ht hf, he, ← Measure.map_map hf hs.measurable, hs.map_eq]

section Cyclic

variable {k m : ℕ} {R : ℝ}

private def rotateGrid (t : Vertex k m) (z : Grid k m R) : Grid k m R := fun v => z (v + t)

private lemma rotate_measurable (t : Vertex k m) :
    Measurable (rotateGrid (R := R) t) :=
  measurable_pi_iff.mpr fun v => measurable_pi_apply (v + t)

/-- Translation of each slot sends an embedded two-point choice to another
embedded choice, with the same Boolean corner indices. -/
private lemma rotate_compatible [NeZero m] (t : Vertex k m) {z : Grid k m R} (hz : Compatible z) :
    Compatible (rotateGrid t z) := by
  intro a n
  exact hz (fun i => (a i).trans (Equiv.addRight (t i)).toEmbedding) n

private lemma uniform_total (I : Type) [Fintype I] [Nonempty I] :
    (∑' _i : I, (Fintype.card I : ℝ≥0∞)⁻¹) = 1 := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)]

private lemma symmetrize [NeZero m] {γ : Measure (Word R)} {σ : Measure (Grid k m R)}
    (hs : MeasurePreserving (together 1) σ σ) (hc : ∀ᵐ z ∂σ, Compatible z)
    (hdom : ∀ i, σ.map (fun z => z i) ≤ γ) :
    ∃ (μ : Measure (Grid k m R)) (η : Measure (Word R)),
      MeasurePreserving (together 1) μ μ ∧ (∀ᵐ z ∂μ, Compatible z) ∧ σ ≪ μ ∧
      η ≤ γ ∧ ∀ i, μ.map (fun z => z i) = η := by
  let w := fun _ : Vertex k m => (Fintype.card (Vertex k m) : ℝ≥0∞)⁻¹
  let ν (t : Vertex k m) := σ.map (rotateGrid t)
  let marg (t : Vertex k m) := σ.map (fun z => z t)
  have hw : ∑' t, w t = 1 := uniform_total _
  refine ⟨mix w ν, mix w marg, ⟨hs.measurable, mix_invariant w hs.measurable ?_⟩,
    mix_ae w ?_, ?_, mix_le hw hdom, ?_⟩
  · intro t
    exact push_invariant hs hs.measurable (rotate_measurable t) rfl
  · intro t
    unfold ν
    rw [ae_map_iff (rotate_measurable t).aemeasurable isClosed_compatible.measurableSet]
    exact hc.mono fun z hz => rotate_compatible t hz
  · have hzero : ν 0 = σ := by
      have hid : rotateGrid (R := R) (0 : Vertex k m) = id := by
        funext z v
        simp [rotateGrid]
      unfold ν
      rw [hid, Measure.map_id]
    have hpos : w 0 ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
    exact hzero ▸ (mix_ac (μ := ν) 0 hpos)
  · intro i
    rw [mix_map _ _ (measurable_pi_apply i)]
    have he (t : Vertex k m) : (ν t).map (fun z => z i) = marg (i+t) :=
      Measure.map_map (measurable_pi_apply i) (rotate_measurable t)
    simp only [he]
    exact Measure.sum_comp_equiv (Equiv.addLeft i) (fun t => w t • marg t)

end Cyclic

/-- For a dominated invariant marginal the missing mass is invariant as well.
Cancel the finite common summand after applying the shift to the decomposition. -/
private lemma residual_invariant {X : Type} [MeasurableSpace X] {T : X → X}
    {γ η : Measure X} [IsFiniteMeasure η] (hγ : MeasurePreserving T γ γ)
    (hη : η.map T = η) (hle : η ≤ γ) : MeasurePreserving T (γ - η) (γ - η) := by
  refine ⟨hγ.measurable, (Measure.add_left_inj η _ _).mp ?_⟩
  calc
    _ = (γ - η + η).map T := by rw [Measure.map_add _ _ hγ.measurable, hη]
    _ = γ - η + η := by rw [Measure.sub_add_cancel_of_le hle, hγ.map_eq]

/-- Completion in Theorem 6.1. Average over the cyclic translations of the
vertex set, then add the missing marginal on constant grids. -/
public theorem complete_coupling {k m : ℕ} {R : ℝ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {γ : Measure (Word R)} (hγ : Stationary (shift 1) γ)
    {σ : Measure (Grid k m R)} [IsFiniteMeasure σ]
    (hs : MeasurePreserving (together 1) σ σ) (hc : ∀ᵐ z ∂σ, Compatible z)
    (hdom : ∀ i, σ.map (fun z => z i) ≤ γ) :
    ∃ κ : Measure (Grid k m R), Coupling γ κ ∧ σ ≪ κ := by
  have : NeZero m := ⟨by omega⟩
  have : IsProbabilityMeasure γ := hγ.1
  obtain ⟨μ, η, hμ, hcμ, hσ, hle, hmarg⟩ := symmetrize hs hc hdom
  have : IsFiniteMeasure η := isFiniteMeasure_of_le γ hle
  have hη : η.map (shift 1) = η := by
    rw [← hmarg 0]
    exact push_invariant hμ hγ.2.measurable (measurable_pi_apply 0) rfl
  have hr := residual_invariant hγ.2 hη hle
  let Δ : Word R → Grid k m R := fun z _ => z
  have hd : Measurable Δ := measurable_pi_iff.mpr fun _ => measurable_id
  let κ := (γ - η).map Δ + μ
  have hkπ (i : Vertex k m) : κ.map (fun z => z i) = γ := by
    unfold κ
    rw [Measure.map_add _ _ (measurable_pi_apply i),
      hmarg, Measure.map_map (measurable_pi_apply i) hd]
    change (γ - η).map id + η = γ
    rw [Measure.map_id, Measure.sub_add_cancel_of_le hle]
  refine ⟨κ, ⟨⟨?_, hs.measurable, ?_⟩, hkπ, ?_⟩, hσ.add_right' _⟩
  · have : IsProbabilityMeasure (κ.map (fun z => z 0)) := by rw [hkπ]; exact hγ.1
    exact Measure.isProbabilityMeasure_of_map (measurable_pi_apply 0).aemeasurable
  · unfold κ
    rw [Measure.map_add _ _ hs.measurable,
      hμ.map_eq, push_invariant hr hs.measurable hd rfl]
  · refine ae_add_measure_iff.mpr ⟨?_, hcμ⟩
    rw [ae_map_iff hd.aemeasurable isClosed_compatible.measurableSet]
    exact Eventually.of_forall fun z => compatible_diagonal ⟨0, hk⟩ z

end StationaryWords.Words
