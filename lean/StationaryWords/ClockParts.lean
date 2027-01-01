-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Clocks

@[expose] public section
noncomputable section
namespace StationaryWords.Clocks

open MeasureTheory Filter

/-! Lemma 8.5. A last or first visit at any site forces all visit sets
to be finite, almost surely. The displacement between two sites is unchanged
when the time origin moves, so the counting argument works across sites. -/

namespace Clock

variable (C : Clock)

/-- Displacement of the visit at t measured from the visit at n. -/
theorem site_sub_at_shift (n t : ℤ) (x : C.X) :
    C.site (t - n) (C.U n x) = C.site t x - C.site n x := by
  have h := C.site_add n (t - n) x
  rw [show n + (t - n) = t by omega] at h
  omega

/-- Mark times by membership of the translated clock in M, at most once
per site. With probability one, if any time is marked, each site is visited
only finitely often, even when counting both time directions. -/
theorem ae_finite_of_unique_mark (M : Set C.X) (hM : MeasurableSet M)
    (hunique : ∀ (x : C.X) (i j : ℤ), C.U i x ∈ M → C.U j x ∈ M →
      C.site i x = C.site j x → i = j) :
    ∀ᵐ x ∂C.μ, ∀ t : ℤ, C.U t x ∈ M → ∀ a : ℤ, {n : ℤ | C.site n x = a}.Finite := by
  -- Seen from time n, a marked time t has index t - n. For each fixed
  -- displacement b, at most one such relative index can be marked at b.
  have h (t b : ℤ) :
      ∀ᵐ x ∂C.μ, {n : ℤ | C.site (t - n) (C.U n x) = b ∧ C.U (t - n) (C.U n x) ∈ M}.Finite := by
    let B (n : ℤ) := {y | C.site (t - n) y = b} ∩ (C.U (t - n) ⁻¹' M)
    have hm (n : ℤ) : MeasurableSet (B n) :=
      (measurableSet_eq_fun (C.site_measurable _) measurable_const).inter
        ((C.preserves _).measurable hM)
    have hd : Pairwise (Function.onFun Disjoint B) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      rintro y ⟨hi, hmi⟩ ⟨hj, hmj⟩
      have he := hunique y (t - i) (t - j) hmi hmj (Eq.trans hi (Eq.symm hj))
      omega
    -- The expected count after shifting each event separately is the
    -- measure of the disjoint union before shifting, hence at most one.
    apply ae_finite_setOfPred_mem (s := fun n => C.U n ⁻¹' B n)
    have hp (n : ℤ) := (C.preserves n).measure_preimage (hm n).nullMeasurableSet
    simp_rw [hp]
    rw [← measure_iUnion hd hm]
    exact measure_ne_top _ _
  filter_upwards [ae_all_iff.mpr (fun t => ae_all_iff.mpr (h t))] with x hx
  intro t ht a
  apply (hx t (C.site t x - a)).subset
  intro n hn
  change C.site n x = a at hn
  constructor
  · rw [C.site_sub_at_shift, hn]
  · rwa [← C.add, sub_add_cancel]

/-- A direction D containing at least one of each pair of opposite nonzero
offsets can have at most one endpoint per site. We use the two half-lines. -/
private theorem ae_finite_of_endpoint (D : Set ℤ)
    (hD : ∀ i j : ℤ, i ≠ j → j - i ∈ D ∨ i - j ∈ D) :
    ∀ᵐ x ∂C.μ, ∀ t : ℤ, (∀ d : D, C.site d (C.U t x) ≠ 0) →
      ∀ a : ℤ, {n : ℤ | C.site n x = a}.Finite := by
  apply C.ae_finite_of_unique_mark {y | ∀ d : D, C.site d y ≠ 0}
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun d =>
      (measurableSet_eq_fun (C.site_measurable d) (measurable_const (a := (0 : ℤ)))).compl
  · intro x i j hi hj he
    by_contra hne
    rcases hD i j hne with hd | hd
    · exact hi ⟨j - i, hd⟩ ((C.site_sub_at_shift i j x).trans (sub_eq_zero.mpr he.symm))
    · exact hj ⟨i - j, hd⟩ ((C.site_sub_at_shift j i x).trans (sub_eq_zero.mpr he))

/-- Almost surely either every site has finitely many visits or every
visited site has visits arbitrarily far in both time directions. -/
theorem ae_visits_dichotomy :
    ∀ᵐ x ∂C.μ, (∀ a : ℤ, {n : ℤ | C.site n x = a}.Finite) ∨
      ∀ a : ℤ, {n : ℤ | C.site n x = a}.Nonempty →
        ¬ BddAbove {n : ℤ | C.site n x = a} ∧ ¬ BddBelow {n : ℤ | C.site n x = a} := by
  have hlast := C.ae_finite_of_endpoint (Set.Ioi 0) (by
    intro i j hij
    simp only [Set.mem_Ioi]
    omega)
  have hfirst := C.ae_finite_of_endpoint (Set.Iio 0) (by
    intro i j hij
    simp only [Set.mem_Iio]
    omega)
  filter_upwards [hlast, hfirst] with x hL hF
  refine or_iff_not_imp_left.mpr fun hinf a ha => ⟨?_, ?_⟩
  · intro hb
    let t := sSup {n : ℤ | C.site n x = a}
    have ht : C.site t x = a := Int.csSup_mem ha hb
    apply hinf
    apply hL t
    intro d hd
    have hle : t + d.val ≤ t := le_csSup hb (show C.site (t + d.val) x = a by
      rw [C.site_add, hd, add_zero, ht])
    have hp : 0 < d.val := d.property
    omega
  · intro hb
    let t := sInf {n : ℤ | C.site n x = a}
    have ht : C.site t x = a := Int.csInf_mem ha hb
    apply hinf
    apply hF t
    intro d hd
    have hle : t ≤ t + d.val := csInf_le hb (show C.site (t + d.val) x = a by
      rw [C.site_add, hd, add_zero, ht])
    have hp : d.val < 0 := d.property
    omega

/-- The event E of the paper, namely arbitrarily late returns to zero. -/
def recurrentPart : Set C.X := {x | ¬ BddAbove {n : ℤ | C.site n x = 0}}

theorem measurableSet_recurrentPart : MeasurableSet C.recurrentPart := by
  simp only [recurrentPart, not_bddAbove_iff, Set.mem_ofPred_eq, Set.ofPred_forall,
    Set.ofPred_exists]
  refine MeasurableSet.iInter fun t => MeasurableSet.iUnion fun n => ?_
  by_cases ht : t < n
  · simp only [ht, and_true]
    exact measurableSet_eq_fun (C.site_measurable n) measurable_const
  · simp [ht]

theorem mem_recurrentPart_shift_iff (n : ℤ) (x : C.X) :
    C.U n x ∈ C.recurrentPart ↔ ¬ BddAbove {t : ℤ | C.site t x = C.site n x} := by
  simp only [recurrentPart, Set.mem_ofPred_eq, not_bddAbove_iff]
  constructor
  · intro h b
    obtain ⟨t, ht, hbt⟩ := h (b - n)
    exact ⟨n + t, by rw [C.site_add, ht, add_zero], by omega⟩
  · intro h b
    obtain ⟨t, ht, hbt⟩ := h (n + b)
    exact ⟨t - n, by rw [C.site_sub_at_shift, ht, sub_self], by omega⟩

theorem recurrentPart_invariant (n : ℤ) : C.U n ⁻¹' C.recurrentPart =ᵐ[C.μ] C.recurrentPart := by
  filter_upwards [C.ae_visits_dichotomy] with x hx
  change C.U n x ∈ C.recurrentPart ↔ ¬ BddAbove {t : ℤ | C.site t x = 0}
  rw [C.mem_recurrentPart_shift_iff]
  rcases hx with h | h
  · exact iff_of_false (not_not.mpr (h (C.site n x)).bddAbove) (not_not.mpr (h 0).bddAbove)
  · exact iff_of_true (h (C.site n x) ⟨n, rfl⟩).1 (h 0 ⟨0, C.site_zero x⟩).1

theorem returns_of_mem_recurrentPart {x : C.X} (hx : x ∈ C.recurrentPart) : C.Returns x := by
  obtain ⟨t, ht, hp⟩ := not_bddAbove_iff.mp hx 0
  refine ⟨t.toNat, by omega, ?_⟩
  rwa [Int.toNat_of_nonneg hp.le]

theorem ae_finiteVisits_compl : ∀ᵐ x ∂C.μ.restrict C.recurrentPartᶜ, C.FiniteVisits x := by
  rw [ae_restrict_iff' C.measurableSet_recurrentPart.compl]
  filter_upwards [C.ae_visits_dichotomy] with x hx
  intro hne a
  rcases hx with h | h
  · exact (h a).preimage (f := fun n : ℕ => (n : ℤ)) (Nat.cast_injective.injOn)
  · exact (hne (h 0 ⟨0, C.site_zero x⟩).1).elim

end Clock

/-- Lemma 8.5, the recurrent and transient parts of an arbitrary clock. -/
theorem clockparts : claimClockparts := by
  intro C
  refine ⟨C.recurrentPart, C.measurableSet_recurrentPart, C.recurrentPart_invariant,
    ?_, C.ae_finiteVisits_compl⟩
  rw [ae_restrict_iff' C.measurableSet_recurrentPart]
  exact Eventually.of_forall fun _ => C.returns_of_mem_recurrentPart

end StationaryWords.Clocks
