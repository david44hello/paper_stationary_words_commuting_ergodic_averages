-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpGroup
public import StationaryWords.VisitsAll
public import StationaryWords.OddWalsh
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Walks.Jumps Suspension.Signs
open scoped Classical

namespace TowerJump

theorem exchange {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (η : Measure Y) (ξ : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    MeasurePreserving (fun p : (X × Y) × Z => ((p.1.1,p.2),p.1.2))
      ((μ.prod η).prod ξ) ((μ.prod ξ).prod η) := by
  have hs : MeasurePreserving Prod.swap (η.prod ξ) (ξ.prod η) :=
    Measure.measurePreserving_swap
  have he := (measurePreserving_prodAssoc μ ξ η).symm MeasurableEquiv.prodAssoc
  exact he.comp (((MeasurePreserving.id μ).prod hs).comp (measurePreserving_prodAssoc μ η ξ))

theorem pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {η : Measure Y} {u : Y → ℕ → ℝ} {π : X → Y}
    (hp : MeasurePreserving π μ η) (hj : JumpControl η u) : JumpControl μ (u ∘ π) := by
  obtain ⟨d,h⟩ := hj
  refine ⟨d,?_⟩
  filter_upwards [h] with s hs
  obtain ⟨J,hi,hc,hb⟩ := hs
  rw [← hp.map_eq] at hi hb
  exact ⟨J ∘ π, hi.comp_measurable hp.measurable, hp.quasiMeasurePreserving.ae hc,
    (integral_map hp.measurable.aemeasurable hi.aestronglyMeasurable).symm.trans_le hb⟩

variable {σ : Measure Residues} {b : Schedule} {g : Waves}
    {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
    {k : ℕ} {R : Fin k → Y ≃ᵐ Y} {f : Fin k → Y → ℝ}
    {a : Base → ℝ}

def path (b : Schedule) (g : Waves) (z : Base × Y) (n : ℕ) : ℤ :=
  Suspension.Signs.displacement b g n z.1

def multipliers (b : Schedule) (a : Base → ℝ) (R : Fin k → Y ≃ᵐ Y)
    (f : Fin k → Y → ℝ) (z : Base × Y) (n : ℕ) : ℝ :=
  a ((up b)^[n] z.1) * ∏ i, f i ((R i)^[n] z.2)

theorem multipliers_measurable (b : Schedule) (ha : Measurable a)
    (hc : Walks.Commuting η R) (hf : Walks.UnitInputs η f) (n : ℕ) :
    Measurable (fun z => multipliers b a R f z n) :=
  (ha.comp (((Suspension.measurable_up b).iterate n).comp measurable_fst)).mul
    (Finset.measurable_fun_prod _ fun i _ => (hf i).1.comp
      (((hc.1 i).iterate n).measurable.comp measurable_snd))

theorem multipliers_unit (b : Schedule) (ρ : Measure Base) [IsProbabilityMeasure ρ]
    (ha : ∀ x, |a x| ≤ 1) (hc : Walks.Commuting η R) (hf : Walks.UnitInputs η f) :
    ∀ᵐ z ∂ρ.prod η, ∀ n, 1 ≤ n → |multipliers b a R f z n| ≤ 1 := by
  have h : ∀ᵐ y ∂η, ∀ n : ℕ, ∀ i, |f i ((R i)^[n] y)| ≤ 1 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i =>
      ((hc.1 i).iterate n).quasiMeasurePreserving.ae (hf i).2
  have hp : MeasurePreserving Prod.snd (ρ.prod η) η := measurePreserving_snd
  filter_upwards [hp.quasiMeasurePreserving.ae h] with z hz n _
  rw [multipliers,abs_mul,Finset.abs_prod]
  exact mul_le_one₀ (ha _) (by positivity) (Finset.prod_le_one₀
    (fun _ _ => abs_nonneg _) fun i _ => hz n i)

private def obs (a : Base → ℝ) (f : Fin k → Y → ℝ) (i₀ i : Fin k) (x : State × Y) : ℝ :=
  (if i = i₀ then Walks.sign (x.1.2 0) * a x.1.1 else 1) * f i x.2

private theorem inputs (i₀ : Fin k) (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1)
    (hf : Walks.UnitInputs η f) (μ : Measure State) [IsProbabilityMeasure μ] :
    Walks.UnitInputs (μ.prod η) (obs a f i₀) := by
  intro i
  have h : Measurable Walks.sign := measurable_of_countable _
  have hi := (hf i).1
  have hp : MeasurePreserving Prod.snd (μ.prod η) η := measurePreserving_snd
  refine ⟨by unfold obs; fun_prop, ?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae (hf i).2] with z hz
  unfold obs
  split
  · simp only [abs_mul, Walks.abs_sign, one_mul]
    exact mul_le_one₀ (hb _) (abs_nonneg _) hz
  · simpa using hz

/-- All the product maps can use the same tower transformation because
only the distinguished observation reads the tower coordinate. -/
theorem control (hm : Model σ b g) (hj : GoelJumps.{0})
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) (hk : 3 ≤ k)
    (hc : Walks.Commuting η R) (hf : Walks.UnitInputs η f) :
    JumpControl (((towerLaw b σ).prod η).prod (Walks.fair ℤ))
      (fun x => sample (path b g x.1) (multipliers b a R f x.1) x.2) := by
  obtain ⟨hμ,hT,_⟩ := Suspension.automorphism b g hm.1
  have := hm.1.1
  have := Suspension.tower_probability b σ
  let i₀ : Fin k := ⟨0,by omega⟩
  let U (i : Fin k) := Prod.map (T b g) (R i)
  have hcomm (i j : Fin k) : Function.Commute (U i) (U j) :=
    fun z => Prod.ext rfl (hc.2 i j z.2)
  have h := hj _ ((law b σ).prod η) inferInstance k hk U (obs a f i₀)
    (fun i => hT.prod (hc.1 i)) hcomm (inputs i₀ ha hb hf _)
  have h' := pullback (exchange (towerLaw b σ) η (Walks.fair ℤ)) h
  convert h' using 1
  funext x
  apply congrArg Walks.mean
  funext n
  simp only [U,Prod.map_iterate,Prod.map_apply,obs,iterate_T,Finset.prod_mul_distrib,
    zero_add, Fintype.prod_ite_eq',signed,path,multipliers,mul_assoc]

end TowerJump

end StationaryWords.Shift
