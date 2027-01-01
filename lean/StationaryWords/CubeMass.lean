-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma sign_injective : Function.Injective sign := by
  intro a b hab
  cases a <;> cases b <;> simp [sign] at hab <;> norm_num at hab <;> rfl

private lemma measurable_signs_zero : Measurable (fun z : Signs => signs z 0) := by
  have h1 : Measurable (fun z : Signs => z 0) := measurable_pi_apply 0
  have h2 : Measurable sign := measurable_of_countable sign
  exact h2.comp h1

private lemma integrable_signs_diff {ν : Measure Signs} [IsFiniteMeasure ν] :
    Integrable (fun p : Signs × Signs => ‖signs p.1 0 - signs p.2 0‖) (ν.prod ν) := by
  have hm : Measurable (fun p : Signs × Signs => ‖signs p.1 0 - signs p.2 0‖) :=
    ((measurable_signs_zero.comp measurable_fst).sub
      (measurable_signs_zero.comp measurable_snd)).norm
  refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc ‖signs p.1 0 - signs p.2 0‖
      ≤ ‖signs p.1 0‖ + ‖signs p.2 0‖ := norm_sub_le _ _
    _ = 1 + 1 := by simp [signs]
    _ = 2 := by norm_num

private lemma ae_coord_eq_of_integral_zero {ν : Measure Signs} (h : Stationary (shift 1) ν)
    (h0 : ∫ p : Signs × Signs, ‖signs p.1 0 - signs p.2 0‖ ∂ν.prod ν = 0) :
    ∀ n : ℤ, ∀ᵐ p : Signs × Signs ∂ν.prod ν, p.1 n = p.2 n := by
  rcases h with ⟨hprob, hpres⟩
  have hae0 : ∀ᵐ p : Signs × Signs ∂ν.prod ν, ‖signs p.1 0 - signs p.2 0‖ = 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) integrable_signs_diff).mp h0
  have hbase : ∀ᵐ p : Signs × Signs ∂ν.prod ν, p.1 0 = p.2 0 := by
    filter_upwards [hae0] with p hp
    rw [norm_eq_zero, sub_eq_zero] at hp
    exact sign_injective hp
  have hpres2 : MeasurePreserving (Prod.map (shift (A := Bool) 1) (shift (A := Bool) 1))
      (ν.prod ν) (ν.prod ν) := hpres.prod hpres
  have hstep_fwd : ∀ n : ℤ,
      (∀ᵐ p : Signs × Signs ∂ν.prod ν, p.1 n = p.2 n) →
      (∀ᵐ p : Signs × Signs ∂ν.prod ν, p.1 (n + 1) = p.2 (n + 1)) := by
    intro n hn
    have hm1 : Measurable (fun p : Signs × Signs => p.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    have hm2 : Measurable (fun p : Signs × Signs => p.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    have hmeas : MeasurableSet {p : Signs × Signs | p.1 n ≠ p.2 n} :=
      (measurableSet_eq_fun hm1 hm2).compl
    rw [ae_iff]
    change (ν.prod ν) {p : Signs × Signs | p.1 (n + 1) ≠ p.2 (n + 1)} = 0
    have hsub : {p : Signs × Signs | p.1 (n + 1) ≠ p.2 (n + 1)} =
        (Prod.map (shift (A := Bool) 1) (shift (A := Bool) 1)) ⁻¹'
          {p : Signs × Signs | p.1 n ≠ p.2 n} := by
      ext p
      simp [Prod.map, shift, add_comm]
    rw [hsub, hpres2.measure_preimage hmeas.nullMeasurableSet]
    exact ae_iff.mp hn
  have hstep_bwd : ∀ n : ℤ,
      (∀ᵐ p : Signs × Signs ∂ν.prod ν, p.1 n = p.2 n) →
      (∀ᵐ p : Signs × Signs ∂ν.prod ν, p.1 (n - 1) = p.2 (n - 1)) := by
    intro n hn
    have hm1 : Measurable (fun p : Signs × Signs => p.1 (n - 1)) :=
      (measurable_pi_apply (n - 1)).comp measurable_fst
    have hm2 : Measurable (fun p : Signs × Signs => p.2 (n - 1)) :=
      (measurable_pi_apply (n - 1)).comp measurable_snd
    have hmeas : MeasurableSet {p : Signs × Signs | p.1 (n - 1) ≠ p.2 (n - 1)} :=
      (measurableSet_eq_fun hm1 hm2).compl
    rw [ae_iff]
    change (ν.prod ν) {p : Signs × Signs | p.1 (n - 1) ≠ p.2 (n - 1)} = 0
    have hpres_pre := hpres2.measure_preimage hmeas.nullMeasurableSet
    rw [← hpres_pre]
    have hsub : (Prod.map (shift (A := Bool) 1) (shift (A := Bool) 1)) ⁻¹'
        {p : Signs × Signs | p.1 (n - 1) ≠ p.2 (n - 1)} =
        {p : Signs × Signs | p.1 n ≠ p.2 n} := by
      ext p
      simp [Prod.map, shift, add_sub_cancel_left, add_comm 1]
    rw [hsub]
    exact ae_iff.mp hn
  intro n
  induction n using Int.induction_on with
  | zero => exact hbase
  | succ k ih => exact hstep_fwd k ih
  | pred k ih =>
      have : -(↑k : ℤ) - 1 = -(↑(k + 1) : ℤ) := by push_cast; ring
      simpa [this] using hstep_bwd (-(↑k : ℤ)) ih

theorem signs_positive {ν : Measure Signs} (h : Stationary (shift 1) ν)
    (hn : ∀ a, ν ≠ Measure.dirac a) :
    0 < ∫ p : Signs × Signs, ‖signs p.1 0 - signs p.2 0‖ ∂ν.prod ν := by
  rcases h with ⟨hprob, hpres⟩
  have hnonneg : 0 ≤ ∫ p : Signs × Signs, ‖signs p.1 0 - signs p.2 0‖ ∂ν.prod ν :=
    integral_nonneg fun _ => norm_nonneg _
  rcases lt_or_eq_of_le hnonneg with hpos | hzero
  · exact hpos
  · exfalso
    have hall : ∀ n : ℤ, ∀ᵐ p : Signs × Signs ∂ν.prod ν, p.1 n = p.2 n :=
      ae_coord_eq_of_integral_zero ⟨hprob, hpres⟩ hzero.symm
    have hae_eq : ∀ᵐ p : Signs × Signs ∂ν.prod ν, p.1 = p.2 := by
      rw [← ae_all_iff] at hall
      filter_upwards [hall] with p hp
      funext n
      exact hp n
    have hdiag_meas : MeasurableSet {p : Signs × Signs | p.1 = p.2} := by
      have : {p : Signs × Signs | p.1 = p.2} = ⋂ n : ℤ, {p : Signs × Signs | p.1 n = p.2 n} := by
        ext p
        simp [funext_iff]
      rw [this]
      refine MeasurableSet.iInter fun n => ?_
      exact measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
        ((measurable_pi_apply n).comp measurable_snd)
    have hfub : ∀ᵐ a : Signs ∂ν, ∀ᵐ z : Signs ∂ν, a = z :=
      (Measure.ae_prod_iff_ae_ae hdiag_meas).mp hae_eq
    obtain ⟨a, ha⟩ : ∃ a : Signs, ∀ᵐ z : Signs ∂ν, a = z := hfub.exists
    have hsing_meas : MeasurableSet ({a} : Set Signs) := by
      have : ({a} : Set Signs) = ⋂ n : ℤ, {z : Signs | z n = a n} := by
        ext z
        simp [funext_iff]
      rw [this]
      exact MeasurableSet.iInter fun n =>
        measurableSet_eq_fun (measurable_pi_apply n) measurable_const
    have hcompl_zero : ν ({a}ᶜ) = 0 := by
      have : ({a}ᶜ : Set Signs) = {z : Signs | a ≠ z} := by
        ext z
        simp [eq_comm]
      rw [this]
      exact ae_iff.mp ha
    have hdirac : ν = Measure.dirac a := by
      ext s hs
      have huniv : ν Set.univ = 1 := measure_univ
      have ha_one : ν {a} = 1 := by
        have hsplit : ν Set.univ = ν {a} + ν ({a}ᶜ) := by
          rw [← measure_union disjoint_compl_right hsing_meas.compl, union_compl_self]
        rw [huniv, hcompl_zero, add_zero] at hsplit
        exact hsplit.symm
      by_cases has : a ∈ s
      · have hsub : ({a} : Set Signs) ⊆ s := singleton_subset_iff.mpr has
        have hle1 : 1 ≤ ν s := ha_one ▸ measure_mono hsub
        have hle2 : ν s ≤ 1 := huniv ▸ measure_mono (subset_univ s)
        simp [Measure.dirac_apply' a hs, has, le_antisymm hle2 hle1]
      · have hsub : s ⊆ ({a}ᶜ : Set Signs) := fun z hzs hza =>
          has (mem_singleton_iff.mp hza ▸ hzs)
        have h0 : ν s = 0 := nonpos_iff_eq_zero.mp (hcompl_zero ▸ measure_mono hsub)
        simp [Measure.dirac_apply' a hs, has, h0]
    exact hn a hdirac

end StationaryWords.Words.Grids
