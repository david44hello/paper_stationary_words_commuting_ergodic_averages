-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchPatterns
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open Set MeasureTheory Filter Topology

/-! Push the approximation assertion through the scenery reading.
The events used in the transfer concern finite windows only. -/

def Covered (D : Finset Word) (η : ℝ) (j : ℕ) (z : Name) : Prop :=
  periodicWindow (forward z) (P j) (Nat.sqrt (P (j+1))) ∧
    ∃ v : ↥D, (mismatches (forward z) v.val (P j) : ℝ) ≤ η * P j

private lemma measurable_covered (D : Finset Word) (η : ℝ) (j : ℕ) :
    MeasurableSet {z | Covered D η j z} := by
  simp only [Covered, periodicWindow, ofPred_and, ofPred_exists, ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.iUnion fun v => ?_)
  · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun
        (measurable_pi_apply ((n + P j : ℕ) : ℤ)) (measurable_pi_apply (n : ℤ))
  · simp only [← err_sum]
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_fun_sum
    intro n _
    exact (measurable_of_countable (fun t => if t ≠ v.val n then (1:ℝ) else 0)).comp
      (measurable_pi_apply (n : ℤ))

theorem raw_cover {μ : WalkLaw} [IsProbabilityMeasure μ] (ha : Approximation 2 μ) :
    ∃ (W : ℕ → Finset Word) (η : ℕ → ℝ),
      (∀ j, (W j).card ≤ 2 ^ (2^j + 2*j^2 : ℕ) ∧
        ∀ v ∈ W j, Function.Periodic v (P j)) ∧
      (∀ j, 0 ≤ η j) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᵐ z ∂sceneryLaw μ, ∀ᶠ j in atTop, Covered (W j) (η j) j z := by
  obtain ⟨W,η,_,hw,hn,ht,h⟩ := ha
  refine ⟨W,η,hw,hn,ht,?_⟩
  have hm : MeasurableSet {z | ∀ᶠ j in atTop, Covered (W j) (η j) j z} := by
    simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurable_covered _ _ j
  rw [sceneryLaw, ae_map_iff measurable_readScenery.aemeasurable hm]
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := fair ℤ)).ae h] with x hx
  filter_upwards [hx] with j hj
  obtain ⟨hper,v,hv,hclose⟩ := hj x.2
  exact ⟨hper,⟨v,hv⟩,hclose⟩

/-- Approximate the actual periodic sample with the candidate at
absolute indices. -/
theorem Covered.period {D : Finset Word} {η : ℝ} {j : ℕ} {z : Name}
    (h : Covered D η j z) :
    ∃ v ∈ D, (mismatches (repeatWord (P j) (forward z)) v (P j) : ℝ) ≤ η * P j := by
  obtain ⟨v,hv⟩ := h.2
  refine ⟨v.val,v.property,?_⟩
  rw [← err_sum] at hv ⊢
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hv
  intro n hn
  obtain ⟨hn,hn'⟩ := Finset.mem_Icc.mp hn
  simp only [errBit, repeat_first _ _ hn hn']

def opposite (v : Word) : Word := fun n => !(v n)

lemma opposite_periodic {v : Word} {p : ℕ} (h : Function.Periodic v p) :
    Function.Periodic (opposite v) p := fun n => congrArg Bool.not (h n)

lemma mismatches_opposite (v w : Word) (p : ℕ) :
    mismatches (opposite v) (opposite w) p = mismatches v w p := by
  simp [mismatches, opposite]

theorem Covered.opp {D : Finset Word} {η : ℝ} {j : ℕ} {z : Name}
    (h : Covered D η j z) (hD : ∀ v ∈ D, opposite v ∈ D) :
    Covered D η j (flip z) := by
  obtain ⟨v,hv⟩ := h.2
  refine ⟨fun n hn hn' => congrArg Bool.not (h.1 n hn hn'), ⟨_,hD _ v.property⟩, ?_⟩
  change (mismatches (opposite (forward z)) (opposite v.val) (P j) : ℝ) ≤ _
  rw [mismatches_opposite]
  exact hv

end StationaryWords.Walks.WeightMatch
