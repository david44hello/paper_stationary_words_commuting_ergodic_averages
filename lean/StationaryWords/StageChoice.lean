-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Uniform
public import StationaryWords.Correlation
public import StationaryWords.External.Paglino.Birkhoff
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem tracking_representatives {μ : Measure State} [IsProbabilityMeasure μ]
    {A B : Set State} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hA : 1-δ ≤ μ.real A) (hB : 1-δ ≤ μ.real B)
    {S : Finset State} (d : State → State → ℕ → ℝ)
    (hsym : ∀ a b t, d a b t = d b a t)
    (htri : ∀ a b c t, d a c t ≤ d a b t + d b c t)
    (hcov : ∀ x ∈ A, ∃ y ∈ S, ∀ t, d x y t ≤ δ) :
    ∃ D : Finset State, (↑D : Set State) ⊆ A ∩ B ∧ D.card ≤ S.card ∧
      1 - 2 * δ ≤ μ.real (A ∩ B) ∧
      ∀ x ∈ A ∩ B, ∃ y ∈ D, ∀ t, d x y t ≤ 2 * δ := by
  let P : State → Prop := fun y => ∃ z ∈ A ∩ B, ∀ t, d z y t ≤ δ
  have hsel : ∀ y : State, ∃ z : State, P y → z ∈ A ∩ B ∧ ∀ t, d z y t ≤ δ := by
    intro y
    by_cases hy : P y
    · obtain ⟨z, hz, hzy⟩ := hy
      exact ⟨z, fun _ => ⟨hz, hzy⟩⟩
    · exact ⟨y, fun h => (hy h).elim⟩
  choose f hf using hsel
  refine ⟨(S.filter P).image f, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change z ∈ (S.filter P).image f at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (hf y (Finset.mem_filter.mp hy).2).1
  · exact Finset.card_image_le.trans
      (Finset.card_le_card (Finset.filter_subset P S))
  · have hsum : μ (A ∪ B) + μ (A ∩ B) = μ A + μ B := by
      apply measure_union_add_inter <;> assumption
    have heq := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at heq
    have hu : μ (A ∪ B) ≤ 1 := by
      calc
        μ (A ∪ B) ≤ μ univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hu' : (μ (A ∪ B)).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_mono ENNReal.one_ne_top hu)
    change 1 - δ ≤ (μ A).toReal at hA
    change 1 - δ ≤ (μ B).toReal at hB
    change 1 - 2 * δ ≤ (μ (A ∩ B)).toReal
    linarith only [hA, hB, heq, hu']
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov x hx.1
    have hpy : P y := ⟨x, hx, hxy⟩
    refine ⟨f y, Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨hy, hpy⟩, rfl⟩, ?_⟩
    intro t
    calc
      d x (f y) t ≤ d x y t + d y (f y) t := htri x y (f y) t
      _ = d x y t + d (f y) y t := by rw [hsym y (f y) t]
      _ ≤ δ + δ := add_le_add (hxy t) ((hf y hpy).2 t)
      _ = 2 * δ := (two_mul δ).symm

end StationaryWords.Shift
