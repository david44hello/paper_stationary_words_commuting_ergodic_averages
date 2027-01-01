-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Cross
public import StationaryWords.Geometry
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
variable {k q : ℕ}

private def parityTerm (u : Site k) (A : Sites k) (J : Finset (Steps q))
    (y : Field k) : ℝ :=
  X A y * ∏ n ∈ J, parities q u y n

private lemma parity_sq (u : Site k) (n : Steps q) (y : Field k) :
    parities q u y n ^ 2 = 1 :=
  X_sq (corner u n.val) y

private lemma parityTerm_empty (q : ℕ) (u : Site k) (A : Sites k) :
    parityTerm u A (∅ : Finset (Steps q)) = X A := by
  funext y
  simp [parityTerm]

private lemma parityTerm_insert (u : Site k) (A : Sites k)
    (J : Finset (Steps q)) (n : Steps q) (hn : n ∉ J) :
    parityTerm u A (insert n J) =
      fun y => parityTerm u A J y * parities q u y n := by
  funext y
  simp only [parityTerm, Finset.prod_insert hn]
  ring

private lemma parityTerm_mul (u : Site k) (A : Sites k)
    (J : Finset (Steps q)) (n : Steps q) :
    ∃ K : Finset (Steps q),
      (fun y => parityTerm u A J y * parities q u y n) = parityTerm u A K := by
  by_cases hn : n ∈ J
  · refine ⟨J.erase n, ?_⟩
    have he := parityTerm_insert u A (J.erase n) n (by simp)
    rw [Finset.insert_erase hn] at he
    funext y
    rw [he, mul_assoc, ← pow_two, parity_sq, mul_one]
  · exact ⟨insert n J, (parityTerm_insert u A J n hn).symm⟩

private lemma parityTerm_integrable (μ : Law k) [IsProbabilityMeasure μ]
    (u : Site k) (A : Sites k) (J : Finset (Steps q)) :
    Integrable (parityTerm u A J) μ := by
  have hm : Measurable (parityTerm u A J) ∧
      ∀ y, parityTerm u A J y ^ 2 = 1 := by
    induction J using Finset.induction_on with
    | empty =>
        rw [parityTerm_empty]
        exact ⟨measurable_X A, X_sq A⟩
    | @insert n J hn ih =>
        rw [parityTerm_insert u A J n hn]
        have hp : Measurable (fun y => parities q u y n) :=
          measurable_X (corner u n.val)
        refine ⟨ih.1.mul hp, ?_⟩
        intro y
        simp only [mul_pow, ih.2, parity_sq, one_mul]
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    hm.1.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (parityTerm u A J y), hm.2 y]

private lemma sign_event_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {f g : Ω → ℝ} {B : Set ℝ}
    (hB : MeasurableSet (g ⁻¹' B))
    (hg : ∀ y, g y ^ 2 = 1)
    (hf : Integrable f ν)
    (hfg : Integrable (fun y => f y * g y) ν)
    (h0 : (∫ y, f y ∂ν) = 0)
    (h1 : (∫ y, f y * g y ∂ν) = 0) :
    (∫ y in g ⁻¹' B, f y ∂ν) = 0 := by
  let a : ℝ := if (1 : ℝ) ∈ B then 1 else 0
  let b : ℝ := if (-1 : ℝ) ∈ B then 1 else 0
  have he : (g ⁻¹' B).indicator f =
      fun y => ((a + b) / 2) * f y + ((a - b) / 2) * (f y * g y) := by
    funext y
    have hs : g y = 1 ∨ g y = -1 := by
      have hp : (g y - 1) * (g y + 1) = 0 := by
        nlinarith [hg y]
      rcases mul_eq_zero.mp hp with hp | hp
      · left
        linarith
      · right
        linarith
    rcases hs with hy | hy
    · simp only [Set.indicator, Set.mem_preimage, hy, a, b]
      split_ifs <;> ring
    · simp only [Set.indicator, Set.mem_preimage, hy, a, b]
      split_ifs <;> ring
  rw [← integral_indicator hB, he,
    integral_add (hf.const_mul ((a + b) / 2)) (hfg.const_mul ((a - b) / 2)),
    integral_const_mul, integral_const_mul, h0, h1]
  ring

private def parityTests (q : ℕ) (μ : Law k) (u : Site k) (A : Sites k)
    (t : Set (Field k)) : Prop :=
  ∀ J : Finset (Steps q), (∫ y in t, parityTerm u A J y ∂μ) = 0

private lemma parityTests_coordinate {μ : Law k} [IsProbabilityMeasure μ]
    (u : Site k) (A : Sites k) (n : Steps q)
    (B : Set ℝ) (hB : MeasurableSet B)
    (t : Set (Field k)) (ht : parityTests q μ u A t) :
    parityTests q μ u A ({y | parities q u y n ∈ B} ∩ t) := by
  intro J
  let g : Field k → ℝ := fun y => parities q u y n
  have hg : Measurable g := measurable_X (corner u n.val)
  have hm : MeasurableSet (g ⁻¹' B) := hg hB
  have hi (K : Finset (Steps q)) :
      Integrable (parityTerm u A K) (μ.restrict t) :=
    (parityTerm_integrable μ u A K).integrableOn
  obtain ⟨K, hK⟩ := parityTerm_mul u A J n
  have he : (fun y => parityTerm u A J y * g y) = parityTerm u A K := hK
  change (∫ y in (g ⁻¹' B) ∩ t, parityTerm u A J y ∂μ) = 0
  rw [← Measure.restrict_restrict hm]
  refine sign_event_integral_zero (ν := μ.restrict t)
    (f := parityTerm u A J) (g := g) (B := B)
    hm (fun y => parity_sq u n y) (hi J) ?_ (ht J) ?_
  · rw [he]
    exact hi K
  · rw [he]
    exact ht K

private lemma parity_generateFrom {ι : Type*} (C : Set (Set (ι → ℝ)))
    (hC : ∀ s ∈ C, MeasurableSet s)
    (hcoord : ∀ i : ι, ∀ B : Set ℝ, MeasurableSet B →
      (fun z : ι → ℝ => z i) ⁻¹' B ∈ C) :
    (inferInstance : MeasurableSpace (ι → ℝ)) =
      MeasurableSpace.generateFrom C := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hC)
  change (⨆ i : ι, MeasurableSpace.comap (fun z : ι → ℝ => z i)
    (inferInstance : MeasurableSpace ℝ)) ≤ _
  refine iSup_le ?_
  intro i s hs
  rcases hs with ⟨B, hB, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom (hcoord i B hB)

theorem parity_condition {μ : Law k} [IsProbabilityMeasure μ]
    (u : Site k) (A : Sites k)
    (h : ∀ J : Finset (Steps q),
      (∫ y, X A y * ∏ n ∈ J, parities q u y n ∂μ) = 0)
    (H : Set (Steps q → ℝ)) (hH : MeasurableSet H) :
    (∫ y in parities q u ⁻¹' H, X A y ∂μ) = 0 := by
  let C : Set (Set (Steps q → ℝ)) :=
    {s | MeasurableSet s ∧
      ∀ t : Set (Field k), parityTests q μ u A t →
        parityTests q μ u A ((parities q u ⁻¹' s) ∩ t)}
  have hpi : IsPiSystem C := by
    intro s hs t ht _
    refine ⟨hs.1.inter ht.1, ?_⟩
    intro v hv
    rw [Set.preimage_inter, Set.inter_assoc]
    exact hs.2 _ (ht.2 _ hv)
  have hgen : (inferInstance : MeasurableSpace (Steps q → ℝ)) =
      MeasurableSpace.generateFrom C := by
    refine parity_generateFrom C (fun s hs => hs.1) ?_
    intro n B hB
    have hev : Measurable (fun z : Steps q → ℝ => z n) :=
      measurable_pi_apply n
    refine ⟨hev hB, ?_⟩
    intro t ht
    exact parityTests_coordinate u A n B hB t ht
  have hfull : parityTests q μ u A Set.univ := by
    intro J
    rw [setIntegral_univ]
    exact h J
  have hf : Integrable (X A) μ := by
    simpa only [parityTerm_empty] using
      parityTerm_integrable μ u A (∅ : Finset (Steps q))
  have h0 : (∫ y, X A y ∂μ) = 0 := by
    simpa only [Finset.prod_empty, mul_one] using h ∅
  have hp := measurable_parities q u
  induction H, hH using MeasurableSpace.induction_on_inter hgen hpi with
  | empty =>
      simp
  | basic s hs =>
      have hz := hs.2 Set.univ hfull (∅ : Finset (Steps q))
      simpa only [Set.inter_univ, parityTerm_empty] using hz
  | compl s hs ih =>
      have hm : MeasurableSet (parities q u ⁻¹' s) := hp hs
      have he : ((parities q u ⁻¹' s)ᶜ).indicator (X A) =
          fun y => X A y - (parities q u ⁻¹' s).indicator (X A) y := by
        funext y
        by_cases hy : parities q u y ∈ s <;> simp [Set.indicator, hy]
      rw [Set.preimage_compl, ← integral_indicator hm.compl, he,
        integral_sub hf (hf.indicator hm), integral_indicator hm, h0, ih, sub_zero]
  | iUnion s hd hm ih =>
      rw [Set.preimage_iUnion]
      have hm' : ∀ i, MeasurableSet (parities q u ⁻¹' s i) := by
        intro i
        apply hp
        first | exact hm i | exact hd i
      have hd' : Pairwise (fun i j =>
          Disjoint (parities q u ⁻¹' s i) (parities q u ⁻¹' s j)) := by
        intro i j hij
        have hdij : Disjoint (s i) (s j) := by
          first | exact hd hij | exact hm hij
        refine Set.disjoint_left.mpr ?_
        intro y hy hy'
        exact Set.disjoint_left.mp hdij
          (show parities q u y ∈ s i from hy)
          (show parities q u y ∈ s j from hy')
      rw [integral_iUnion hm' hd' hf.integrableOn]
      simp only [ih, tsum_zero]

end StationaryWords.Fields
