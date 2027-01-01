-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SceneryErgodicMask
@[expose] public section

noncomputable section
namespace StationaryWords.Walks
open Set MeasureTheory Filter Topology
open scoped Classical

namespace Scenery

/-- By Fubini, the invariant event is unchanged by a fresh random mask.
For each fixed input, that mask produces a fresh copy of the whole scenery. -/
theorem invariant_base {μ : WalkLaw} (hp : CriticalPath 2 μ)
    {A : Set Sample} (hA : MeasurableSet A) (hi : skew ⁻¹' A = A) :
    ∃ B : Set (Increments ℤ), MeasurableSet B ∧
      Prod.fst ⁻¹' B =ᵐ[μ.prod (fair ℤ)] A := by
  have := hp.1
  let ρ := μ.prod (fair ℤ)
  have hm : Measurable (fun p : Name × Sample => changeSigns p.1 p.2) := by
    refine measurable_snd.fst.prodMk (Measurable.of_eval fun j => ?_)
    have hv : Measurable (fun p : Name × Sample => (p.2.2 j, p.1 j)) := by fun_prop
    exact (measurable_of_countable (fun b : Bool × Bool => b.1 ^^ b.2)).comp hv
  have hall : ∀ᵐ p ∂(fair ℤ).prod ρ, p.2 ∈ A ↔ changeSigns p.1 p.2 ∈ A := by
    refine (Measure.ae_prod_iff_ae_ae ((hA.preimage measurable_snd).iff
      (hA.preimage hm))).mpr ?_
    exact ae_of_all _ (invariant_mask hp hA hi)
  have hz : ∀ᵐ z ∂ρ, ∀ᵐ m ∂fair ℤ, z ∈ A ↔ changeSigns m z ∈ A :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hall)
  let B := {c : Increments ℤ | fair ℤ (Prod.mk c ⁻¹' A) = 1}
  have hB : MeasurableSet B := measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν := fair ℤ) hA) measurable_const
  refine ⟨B,hB,?_⟩
  filter_upwards [hz] with z h
  change fair ℤ (Prod.mk z.1 ⁻¹' A) = 1 ↔ z ∈ A
  have hj : Measurable (Prod.mk z.1 : Name → Sample) :=
    measurable_const.prodMk measurable_id
  have he : flipBy z.2 ⁻¹' (Prod.mk z.1 ⁻¹' A) = (fun m => changeSigns m z) ⁻¹' A := by
    ext m
    change (z.1,flipBy z.2 m) ∈ A ↔ (z.1,flipBy m z.2) ∈ A
    rw [show flipBy z.2 m = flipBy m z.2 by funext i; exact Bool.xor_comm _ _]
  rw [← (fair_flip z.2).measure_preimage (hA.preimage hj).nullMeasurableSet, he]
  by_cases hy : z ∈ A
  · have h1 : (fun m => changeSigns m z) ⁻¹' A =ᵐ[fair ℤ] univ :=
      h.mono fun _ ht => iff_of_true (ht.mp hy) (mem_univ _)
    rw [measure_congr h1, measure_univ]
    exact iff_of_true rfl hy
  · have h0 : (fun m => changeSigns m z) ⁻¹' A =ᵐ[fair ℤ] ∅ :=
      h.mono fun _ ht => iff_of_false (mt ht.mpr hy) (notMem_empty _)
    rw [measure_congr h0, measure_empty]
    exact iff_of_false zero_ne_one hy

/-- Ergodicity of the single skew product follows from the base zero-one law. -/
theorem skew_ergodic {μ : WalkLaw} (hp : CriticalPath 2 μ) :
    Ergodic skew (μ.prod (fair ℤ)) := by
  have := hp.1
  have hu := hp.2.1
  have hs := (scenery_action hu.toMeasurePreserving).1
  apply Ergodic.of_preimage_eq hs
  intro A hA hi
  obtain ⟨B,hB,hba⟩ := invariant_base hp hA hi
  have hf : MeasurePreserving Prod.fst (μ.prod (fair ℤ)) μ := measurePreserving_fst
  have hbi : shift ⁻¹' B =ᵐ[μ] B := by
    rw [← hf.map_eq]
    apply (ae_map_iff hf.measurable.aemeasurable ((hB.preimage hu.measurable).iff hB)).mpr
    filter_upwards [hs.quasiMeasurePreserving.ae hba, hba] with z h₁ h₂
    exact h₁.trans ((Set.ext_iff.mp hi z).trans h₂.symm)
  refine EventuallyEmptyOrUniv.congr ?_ hba
  have h := hu.aeconst_set hB.nullMeasurableSet hbi
  rw [eventuallyEmptyOrUniv_iff] at h ⊢
  exact h.imp (fun e => hf.quasiMeasurePreserving.ae e) (fun e => hf.quasiMeasurePreserving.ae e)

end Scenery

/-- Theorem 4.2, ergodicity of the two-sided sign process read along the walk. -/
theorem scenery_ergodic {μ : WalkLaw} (hp : CriticalPath 2 μ) :
    Ergodic shift (sceneryLaw μ) := by
  have := hp.1
  have hs := Scenery.skew_ergodic hp
  have he := (Scenery.scenery_action hp.2.1.toMeasurePreserving).2.1
  have hf : MeasurePreserving readScenery (μ.prod (fair ℤ)) (sceneryLaw μ) :=
    ⟨measurable_readScenery, rfl⟩
  have hm : Measurable (shift (A := Bool)) :=
    Measurable.of_eval fun i => measurable_pi_apply (1+i)
  have ht : MeasurePreserving shift (sceneryLaw μ) (sceneryLaw μ) := by
    refine ⟨hm, ?_⟩
    unfold sceneryLaw
    rw [Measure.map_map hm measurable_readScenery, ← he.comp_eq,
      ← Measure.map_map measurable_readScenery hs.measurable, hs.toMeasurePreserving.map_eq]
  refine ⟨ht,⟨?_⟩⟩
  intro A ha hi
  rw [← hf.aeconst_preimage ha]
  refine hs.aeconst_set (ha.preimage hf.quasiMeasurePreserving) ?_
  filter_upwards [hf.quasiMeasurePreserving.preimage_ae_eq hi] with x h
  change readScenery (Scenery.skew x) ∈ A ↔ readScenery x ∈ A
  rw [he x]
  exact h

end StationaryWords.Walks
