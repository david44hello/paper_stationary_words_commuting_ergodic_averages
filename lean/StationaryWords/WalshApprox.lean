-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.OddWalsh

/-!
# Approximation by finite Walsh sums (Theorem 5.2)

Approximate the positive set in measure,
keeping the base variable unrestricted. Expand the resulting sign exactly on
the finite cube of word coordinates, including the constant character.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory
open scoped Classical symmDiff

/-- The event may inspect the whole base and a fixed finite set of word coordinates. -/
private def finiteEvents : Set (Set State) :=
  {A | MeasurableSet A ∧ ∃ G : Finset ℤ, ∀ (x : Base) (D D' : Word),
    (∀ j ∈ G, D j = D' j) → ((x, D) ∈ A ↔ (x, D') ∈ A)}

private theorem finiteEvents_algebra : IsSetAlgebra finiteEvents where
  empty_mem := ⟨MeasurableSet.empty, ∅, fun _ _ _ _ => Iff.rfl⟩
  compl_mem := by
    rintro A ⟨hA, G, hG⟩
    exact ⟨hA.compl, G, fun x D D' h => not_congr (hG x D D' h)⟩
  union_mem := by
    rintro A B ⟨hA, G, hG⟩ ⟨hB, H, hH⟩
    refine ⟨hA.union hB, G ∪ H, fun x D D' h => or_congr (hG x D D' ?_) (hH x D D' ?_)⟩
    · exact fun j hj => h j (Finset.mem_union_left _ hj)
    · exact fun j hj => h j (Finset.mem_union_right _ hj)

/-- Both the base projection and every word evaluation are measurable for this algebra. -/
private theorem finiteEvents_generate :
    (inferInstance : MeasurableSpace State) = MeasurableSpace.generateFrom finiteEvents := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h => h.1)
  have hid : Measurable[MeasurableSpace.generateFrom finiteEvents, inferInstance]
      (id : State → State) := by
    apply Measurable.prod
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨hB.preimage measurable_fst, ∅, fun _ _ _ _ => Iff.rfl⟩
    · have hcoord (j : ℤ) : Measurable (fun p : State => p.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      let : MeasurableSpace State := MeasurableSpace.generateFrom finiteEvents
      apply Measurable.of_eval
      intro j B hB
      refine MeasurableSpace.measurableSet_generateFrom ⟨hcoord j hB, {j}, ?_⟩
      intro x D D' h
      change D j ∈ B ↔ D' j ∈ B
      rw [h j (Finset.mem_singleton_self j)]
  exact fun _ h => hid h

private def eventSign (A : Set State) (p : State) : ℝ := if p ∈ A then 1 else -1

/-- Sign errors have size two precisely on the symmetric difference. -/
private theorem event_approx (μ : Measure State) [IsFiniteMeasure μ]
    (F : State → Bool) (hF : Measurable F) (ε : ℝ) (hε : 0 < ε) :
    ∃ A ∈ finiteEvents, (∫ p, |sign (F p) - eventSign A p| ∂μ) < ε := by
  let S := F ⁻¹' {true}
  have hS : MeasurableSet S := hF (measurableSet_singleton true)
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
    finiteEvents_algebra finiteEvents_generate
  obtain ⟨A, hA, herr⟩ := hd.approx S hS (measure_ne_top μ S) (ε / 2) (half_pos hε)
  refine ⟨A, hA, ?_⟩
  have heq : (fun p => |sign (F p) - eventSign A p|) =
      (S ∆ A).indicator (fun _ => (2 : ℝ)) := by
    funext p
    by_cases hp : p ∈ A <;> cases h : F p <;>
      norm_num [eventSign, sign, Set.indicator, Set.mem_symmDiff, S, h, hp]
  rw [heq, integral_indicator_const _ (hS.symmDiff hA.1), smul_eq_mul, measureReal_def]
  exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (ENNReal.toReal_lt_of_lt_ofReal herr)

/-- Outside the inspected coordinates any fixed completion works. -/
private def completeWord (G : Finset ℤ) (w : G → Bool) : Word :=
  fun j => if hj : j ∈ G then w ⟨j, hj⟩ else false

private theorem bit_factor (a b : Bool) :
    (1 / 2 : ℝ) * (1 + sign a * sign b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [sign]

/-- The normalized sum over characters is the indicator of one pattern. -/
private theorem pattern_kernel (G : Finset ℤ) (w : G → Bool) (D : Word) :
    (1 / 2 : ℝ) ^ G.card *
      ∑ E ∈ G.powerset, walsh E (completeWord G w) * walsh E D =
    if w = (fun j : G => D j) then 1 else 0 := by
  have hprod : (∏ j ∈ G, (1 + sign (completeWord G w j) * sign (D j))) =
      ∑ E ∈ G.powerset, walsh E (completeWord G w) * walsh E D := by
    rw [Finset.prod_one_add]
    simp only [walsh, Finset.prod_mul_distrib]
  rw [← hprod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp_rw [bit_factor]
  split_ifs with hw
  · refine Finset.prod_eq_one fun j hj => ?_
    simp [completeWord, hj, hw]
  · obtain ⟨⟨j, hj⟩, hne⟩ := Function.ne_iff.mp hw
    apply Finset.prod_eq_zero hj
    exact ite_eq_right (by simpa [completeWord, hj] using hne)

/-- A coefficient is the average of the signed character over the finite cube. -/
private def cubeCoeff (A : Set State) (G E : Finset ℤ) (x : Base) : ℝ :=
  (1 / 2 : ℝ) ^ G.card * ∑ w : G → Bool,
    eventSign A (x, completeWord G w) * walsh E (completeWord G w)

private theorem cubeCoeff_measurable {A : Set State} (hA : MeasurableSet A)
    (G E : Finset ℤ) : Measurable (cubeCoeff A G E) := by
  have hs : Measurable (eventSign A) :=
    Measurable.ite hA measurable_const measurable_const
  unfold cubeCoeff
  refine measurable_const.mul (Finset.measurable_sum _ fun w _ => ?_)
  exact (hs.comp measurable_prodMk_right).mul measurable_const

private theorem cubeCoeff_bound (A : Set State) (G E : Finset ℤ) (x : Base) :
    |cubeCoeff A G E x| ≤ 1 := by
  have hs (p : State) : |eventSign A p| = 1 := by
    unfold eventSign
    split <;> simp
  have hb (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  have hw (D : Word) : |walsh E D| = 1 := by simp [walsh, Finset.abs_prod, hb]
  rw [cubeCoeff, abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ G.card)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  simp [abs_mul, hs, hw]

private theorem cube_reconstruct (A : Set State) (G : Finset ℤ) (x : Base) (D : Word) :
    ∑ E ∈ G.powerset, cubeCoeff A G E x * walsh E D =
      eventSign A (x, completeWord G (fun j : G => D j)) := by
  calc
    _ = ∑ w : G → Bool, eventSign A (x, completeWord G w) *
          ((1 / 2 : ℝ) ^ G.card *
            ∑ E ∈ G.powerset, walsh E (completeWord G w) * walsh E D) := by
      simp only [cubeCoeff, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun E _ => ?_
      ring
    _ = _ := by
      simp_rw [pattern_kernel]
      simp

/-- Approximate a measurable sign in L¹ by a finite expansion, with one
measurable coefficient of modulus at most one per subset of the window. -/
theorem walsh_approx : WalshApprox := by
  intro ρ _ F hF ε hε
  obtain ⟨A, ⟨hA, G, hG⟩, herr⟩ := event_approx (ρ.prod (Walks.fair ℤ)) F hF ε hε
  let e := (Fintype.equivFin ↥G.powerset).symm
  refine ⟨Fintype.card ↥G.powerset, fun i => (e i).val, fun i => cubeCoeff A G (e i).val,
    fun i => ⟨cubeCoeff_measurable hA G _, 1, cubeCoeff_bound A G _⟩, ?_⟩
  have hexp (p : State) :
      ∑ i, cubeCoeff A G (e i).val p.1 * walsh (e i).val p.2 = eventSign A p := by
    rw [Equiv.sum_comp e (fun E : G.powerset => cubeCoeff A G E.val p.1 * walsh E.val p.2),
      Finset.sum_coe_sort G.powerset (fun E => cubeCoeff A G E p.1 * walsh E p.2),
      cube_reconstruct]
    have hm := hG p.1 (completeWord G (fun j : G => p.2 j)) p.2
      (fun j hj => by simp [completeWord, hj])
    simp only [eventSign, hm, Prod.mk.eta]
  simp_rw [hexp]
  exact herr

end StationaryWords.Shift
