-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ScenerySpread
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology

variable {μ : WalkLaw}

theorem shift_iterate_int {α : Type*} (c : ℤ → α) (n : ℕ) (k : ℤ) :
    shift^[n] c k = c (n+k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change shift^[n] c (1+k) = c _
    rw [ih]
    congr 1
    omega

theorem position_add (c : Increments ℤ) (n m : ℕ) :
    position c (n+m) = position c n + position (shift^[n] c) m := by
  unfold position
  rw [Finset.sum_range_add]
  simp only [shift_iterate_int,Nat.cast_add]

theorem pair_control [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ)
    (h : spread μ) (r : ℕ) (A : List ℕ) {δ : ℝ} (hd : 0 < δ) (L : ℕ) :
    ∃ t : Finset ℕ, L ≤ t.card ∧ ∀ j ∈ t, ∀ k ∈ t, j ≠ k →
      overlap μ (j+r) (pairs r A j k) ≤ overlap μ r A + δ := by
  let S := (r::A).toFinset
  let m := S.sup id
  let η := δ / ((S.card : ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hr : r ≤ m := Finset.le_sup (f := id) (show r ∈ S by simp [S])
  obtain ⟨t,ht,hpair⟩ := h m η hη L
  refine ⟨t,ht,?_⟩
  intro j hj k hk hne
  let E : Set (Increments ℤ) := {c | ∃ a ∈ A, position c r = position c a}
  let D (a : ℕ) := {c : Increments ℤ | position c (j+r) = position c (k+a)}
  have hE : MeasurableSet E := by
    simp only [E,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
      (measurableSet_eq_fun (measurable_position _) (measurable_position _))
  have hsub : {c : Increments ℤ | ∃ a ∈ pairs r A j k, position c (j+r) = position c a} ⊆
      (shift^[j] ⁻¹' E) ∪ (⋃ a ∈ S, D a) := by
    rintro c ⟨u,hu,he⟩
    rcases List.mem_append.mp hu with ha|ha
    · obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
      rw [position_add,position_add c j a] at he
      exact Or.inl ⟨a,ha',add_left_cancel he⟩
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    exact Or.inr (mem_iUnion₂.mpr ⟨a,List.mem_toFinset.mpr ha',he⟩)
  have hsum : μ.real (⋃ a ∈ S, D a) ≤ δ := by
    calc
      _ ≤ ∑ a ∈ S, μ.real (D a) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ S, η := Finset.sum_le_sum fun a ha =>
        (hpair j hj k hk hne r hr a (Finset.le_sup (f := id) ha)).le
      _ ≤ δ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply le_trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) hη.le)
        exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((hs.iterate j).measureReal_preimage hE.nullMeasurableSet).le hsum))

end StationaryWords.Walks.Scenery
