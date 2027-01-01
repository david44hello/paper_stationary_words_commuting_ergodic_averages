-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ClassLift
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {r s : ℕ} {B : Base}

theorem step_nat {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    step T n x = T^[n] x := by
  change (((T.toEquiv : Equiv.Perm X) ^ (n:ℤ)) x) = _
  rw [zpow_natCast,Equiv.Perm.coe_pow]
  rfl

/-- The convergence principle extends by normalization to any invariant
finite restriction, including the case of a null event. -/
theorem finite_principle (hp : ConvergencePrinciple r)
    {X : Type} [MeasurableSpace X] (μ : Measure X)
    (T : Fin r → X ≃ᵐ X) (f : Fin r → X → ℂ)
    (ht : ∀ i, MeasurePreserving (T i) μ μ) (hc : Commuting T)
    (hf : ∀ i, BoundedReading (f i)) (U : Set X) (hu : MeasurableSet U)
    (hinv : ∀ i, T i ⁻¹' U = U) (hfin : μ U < ⊤) :
    ∀ᵐ x ∂μ, x ∈ U → Converges (mean fun n => weight T f x n) := by
  apply (ae_restrict_iff' hu).mp
  by_cases hn : μ U = 0
  · rw [Measure.restrict_eq_zero.mpr hn]
    simp
  let η := (μ U)⁻¹ • μ.restrict U
  have : IsProbabilityMeasure η := by
    constructor
    simp only [η,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hn hfin.ne]
  have hη (i) : MeasurePreserving (T i) η η := by
    have h := (ht i).restrict_preimage hu
    rw [hinv i] at h
    exact h.smul_measure _
  have h := hp X η T f hη hc hf
  rw [ae_iff, show η = (μ U)⁻¹ • μ.restrict U from rfl, Measure.smul_apply,
    smul_eq_mul, mul_eq_zero] at h
  exact ae_iff.mpr (h.resolve_left (ENNReal.inv_ne_zero.mpr hfin.ne))

def weightAt (Y : System r s B) (f : Fin r → Y.X.Ω → ℂ) (x : Y.X.Ω) (n : ℕ) : ℂ :=
  weight (first Y) f x n

def flagged {Z : Type} (j : Fin r) (f : Fin r → Z → ℂ) (i : Fin r) (p : Z × Label) : ℂ :=
  (if i = j then if p.2 0 then 1 else 0 else 1) * f i p.1

theorem flagged_bounded {Z : Type} [MeasurableSpace Z] (j : Fin r)
    (f : Fin r → Z → ℂ) (hf : ∀ i, UnitReading (f i)) (i : Fin r) :
    BoundedReading (flagged j f i) := by
  refine ⟨?_,1,fun p => ?_⟩
  · apply Measurable.mul _ ((hf i).1.comp measurable_fst)
    by_cases hi : i = j
    · simp only [hi, if_true]
      exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd)
        measurable_const) measurable_const measurable_const
    simp [hi]
  · unfold flagged
    split
    · split <;> simp [(hf i).2 p.1]
    · simpa using (hf i).2 p.1

theorem flagged_weight {Z : Type} [MeasurableSpace Z] (j : Fin r)
    (T : Fin r → Z ≃ᵐ Z) (f : Fin r → Z → ℂ) (x : Z) (z : Label) (n : ℕ) :
    weight (fun i => liftMap (T i)) (flagged j f) (x,z) n =
      if z n then weight T f x n else 0 := by
  simp only [weight,step_nat,lift_iterate,flagged,zero_add,Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' _ j, if_pos (Finset.mem_univ _)]
  split <;> simp

theorem lift_commute (Y : System r s B) : Commuting (fun i => liftMap (first Y i)) := by
  intro i j p
  exact Prod.ext (Y.commute (.inl i) (.inl j) p.1) rfl

end StationaryWords.Returns.Classes
