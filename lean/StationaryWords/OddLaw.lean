-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PeriodVisits
public import StationaryWords.NameOrbit
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

/-- Passing to a factor only needs equivariance almost everywhere.
This allows inverse identities in the name map to hold modulo null sets. -/
theorem factor_ergodic {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y} {f : X → Y}
    (he : Ergodic T μ) (hp : MeasurePreserving S ν ν) (hf : MeasurePreserving f μ ν)
    (h : ∀ᵐ x ∂μ, f (T x) = S (f x)) : Ergodic S ν := by
  refine ⟨hp,⟨?_⟩⟩
  intro A ha hi
  rw [← hf.aeconst_preimage ha]
  refine he.aeconst_set (ha.preimage hf.quasiMeasurePreserving) ?_
  filter_upwards [h, hf.quasiMeasurePreserving.preimage_ae_eq hi] with x hx heq
  change (f (T x) ∈ A) ↔ (f x ∈ A)
  rw [hx]
  exact heq

theorem flip_preserving (b : Schedule) (σ : Measure Residues) [IsProbabilityMeasure σ] :
    MeasurePreserving flip (law b σ) (law b σ) := by
  have := Suspension.tower_probability b σ
  have he : flip = Prod.map (@id Base) (Suspension.Signs.flipBy (fun _ => true)) := by
    funext p
    refine Prod.ext rfl ?_
    funext i
    change (!p.2 i) = (p.2 i ^^ true)
    cases p.2 i <;> rfl
  rw [he]
  exact (MeasurePreserving.id (towerLaw b σ)).prod (Suspension.Signs.fair_flip _)

theorem odd_centered {σ : Measure Residues} [IsProbabilityMeasure σ] {b : Schedule}
    {F : State → Bool} (hf : OddSign (law b σ) F) :
    (∫ p, sign (F p) ∂law b σ) = 0 := by
  let f := fun p => sign (F p)
  have hm : Measurable f := (measurable_of_countable sign).comp hf.1
  have he : (∫ p, f p ∂law b σ) = -(∫ p, f p ∂law b σ) := by
    calc
      _ = ∫ p, f (flip p) ∂law b σ := by
        rw [← integral_map (flip_preserving b σ).measurable.aemeasurable
          hm.aestronglyMeasurable, (flip_preserving b σ).map_eq]
      _ = ∫ p, -f p ∂law b σ := by
        refine integral_congr_ae ?_
        filter_upwards [hf.2] with p hp
        simp only [f, hp]
        cases F p <;> norm_num [sign]
      _ = _ := integral_neg _
  change (∫ p, f p ∂law b σ) = 0
  linarith

/-- The law in Theorem 5.2 is the law of the specified odd reading. -/
theorem odd_law {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hm : Model σ b g) {F : State → Bool} (hf : OddSign (law b σ) F) :
    ∃ ν : Law, (ν : Measure Word) = (law b σ).map (name b g F) ∧
      Stationary ν ∧ WeakMixing ν ∧ (∫ w, sign (w 0) ∂(ν : Measure Word)) = 0 := by
  obtain ⟨hμ,hp,hb,hi,he⟩ := construction.2 σ b g hm
  obtain ⟨hn,hse,hst⟩ := names_shift_ae hp hb (hi.mono fun _ h => h.1) hf.1
  have := hm.1.1
  let ν : Law := ⟨_, (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).mpr hμ⟩
  have hn' : MeasurePreserving (name b g F) (law b σ) (ν : Measure Word) := ⟨hn,rfl⟩
  refine ⟨ν,rfl,hst,?_,?_⟩
  · apply factor_ergodic he (hst.prod hst) (hn'.prod hn')
    have h1 : MeasurePreserving Prod.fst ((law b σ).prod (law b σ)) (law b σ) :=
      measurePreserving_fst
    have h2 : MeasurePreserving Prod.snd ((law b σ).prod (law b σ)) (law b σ) :=
      measurePreserving_snd
    filter_upwards [h1.quasiMeasurePreserving.ae hse,
      h2.quasiMeasurePreserving.ae hse] with p hp₁ hp₂
    exact Prod.ext hp₁ hp₂
  · have hm' : Measurable (fun w : Word => sign (w 0)) :=
      (measurable_of_countable sign).comp (measurable_pi_apply _)
    rw [← hn'.map_eq, integral_map hn.aemeasurable hm'.aestronglyMeasurable]
    simpa only [name, le_refl, ite_true, Int.toNat_zero, Function.iterate_zero_apply]
      using odd_centered hf

end StationaryWords.Shift
