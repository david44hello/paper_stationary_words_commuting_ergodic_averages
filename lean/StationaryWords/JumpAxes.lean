-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
public import StationaryWords.MovingAxes

noncomputable section
namespace StationaryWords.Walks.Jumps
open MeasureTheory ProbabilityTheory
open scoped Classical

/-- The expectation of a sign determines its two masses. -/
private lemma fair_of_centered {μ : Measure Bool} [IsProbabilityMeasure μ]
    (hc : (∫ b, sign b ∂μ) = 0) : μ = uniformOn Set.univ := by
  let ν := uniformOn (Set.univ : Set Bool)
  have hsum (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
      ρ.real {true} + ρ.real {false} = 1 := by
    have hu : ({true} : Set Bool) ∪ {false} = Set.univ := by
      ext b
      cases b <;> simp
    rw [← measureReal_union (by simp) (measurableSet_singleton _), hu, probReal_univ]
  have hsame : ν.real {true} = ν.real {false} := by
    simp only [ν, measureReal_def, uniformOn_univ, Measure.count_singleton]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool] at hc
  simp [sign] at hc
  change μ = ν
  refine Measure.ext_of_singleton fun b => ?_
  rw [← measureReal_eq_measureReal_iff]
  cases b <;> linarith only [hc, hsame, hsum μ, hsum ν]

private def bit (x : ℝ) : Bool := if x = 1 then true else false

private lemma measurable_bit : Measurable bit :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

variable {k : ℕ}

private lemma sign_bit (v : Lattice k) (D : Fields.Axes k) :
    sign (bit (Fields.axialProduct D v)) = Fields.axialProduct D v := by
  rcases Fields.moving_axial_sign v D with h | h <;> norm_num [h, sign, bit]

/-- Independence is indexed by distinct sites of the layer. The path can revisit
any of these sites arbitrarily often. -/
private lemma layer_law (hk : 3 ≤ k) :
    MeasurePreserving (fun D : Fields.Axes k => fun v : Fields.MovingStart k =>
      bit (Fields.axialProduct D v.val)) (Fields.axesLaw k) (fair (Fields.MovingStart k)) := by
  have : IsProbabilityMeasure (Fields.axesLaw k) := by unfold Fields.axesLaw; infer_instance
  let X (v : Fields.MovingStart k) (D : Fields.Axes k) := bit (Fields.axialProduct D v.val)
  have hm (v : Fields.MovingStart k) : Measurable (X v) :=
    measurable_bit.comp (Fields.moving_axial_measurable v.val)
  obtain ⟨hi, hc⟩ := Fields.moving_axes hk
  have hind : iIndepFun X (Fields.axesLaw k) :=
    hi.comp (fun _ => bit) (fun _ => measurable_bit)
  have hmarg (v : Fields.MovingStart k) :
      (Fields.axesLaw k).map (X v) = uniformOn Set.univ := by
    apply fair_of_centered
    rw [integral_map (hm v).aemeasurable (measurable_of_finite sign).aestronglyMeasurable]
    simpa only [X, sign_bit] using hc v.val
  refine ⟨Measurable.of_eval hm, ?_⟩
  exact (hind.map_fun_eq_infinitePi_map hm).trans
    (congrArg Measure.infinitePi (funext hmarg))

/-- A measurable almost sure property of fair signs along a layer-zero path
also holds for the axial products along that same path. -/
public theorem axes_transfer {k : ℕ} (hk : 3 ≤ k) (u : ℕ → Lattice k)
    (hu : ∀ n, layer (u n) = 0) (P : (ℕ → ℝ) → Prop) (hP : MeasurableSet {a | P a})
    (h : ∀ᵐ D ∂fair (Lattice k), P (fun n => sign (D (u n)))) :
    ∀ᵐ D ∂StationaryWords.Fields.axesLaw k,
      P (fun n => StationaryWords.Fields.axialProduct D (u n)) := by
  let site (n : ℕ) : Fields.MovingStart k := ⟨u n, hu n⟩
  let read (D : Fields.MovingStart k → Bool) (n : ℕ) := sign (D (site n))
  have hm : Measurable read :=
    Measurable.of_eval fun n => (measurable_of_finite sign).comp (measurable_pi_apply (site n))
  let restrict (D : Field k) (v : Fields.MovingStart k) := D v.val
  have hr : Measurable restrict := Measurable.of_eval fun v => measurable_pi_apply v.val
  have hmap : (fair (Lattice k)).map restrict = fair (Fields.MovingStart k) :=
    Measure.infinitePi_map_restrict' (I := {v : Fields.Site k | Fields.layer v = 0})
      (fun _ => uniformOn (Set.univ : Set Bool))
  have hp : ∀ᵐ D ∂fair (Fields.MovingStart k), P (read D) := by
    rw [← hmap]
    exact (ae_map_iff (p := fun D => P (read D)) hr.aemeasurable (hm hP)).mpr h
  filter_upwards [(layer_law hk).quasiMeasurePreserving.ae hp] with D hD
  simpa only [read, site, sign_bit] using hD

end StationaryWords.Walks.Jumps
