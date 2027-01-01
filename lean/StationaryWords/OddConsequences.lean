-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Stages
public import StationaryWords.Tracking
public import StationaryWords.TrackEntropy
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

/-- The law and all three assertions for polynomial phases in Theorem 5.2.
The sole remaining conclusion concerns the product averages. -/
theorem odd_consequences {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hm : Model σ b g) {F : State → Bool} (hf : OddSign (law b σ) F) :
    ∃ ν : Law, (ν : Measure Word) = (law b σ).map (name b g F) ∧
      Stationary ν ∧ WeakMixing ν ∧ Walks.HasEntropy ν 0 ∧
      (∀ a, Walks.Generic a ν → Walks.PolyCancellation a) ∧
      (∀ a, UniformGeneric a ν → UniformPoly {a}) ∧ (UniqueInvariant ν → UniformPoly (K ν)) := by
  obtain ⟨ν,hν,hs,hw,hc⟩ := odd_law hm hf
  exact ⟨ν,hν,hs,hw,tracking_entropy tracking hm hf.1 hν hs,polynomial_cancellation hs hw hc⟩

theorem odd_tests_of_products
    (ht : ∀ σ b g, Model σ b g → ∀ F, OddSign (law b σ) F →
      TypicalProducts (law b σ) (T b g) F) : OddTests :=
  fun σ b g hm F hf => ⟨ht σ b g hm F hf,odd_consequences hm hf⟩

/-- The example in Theorem 5.4 follows as soon as the iterative tiling is built.
Use the law of the modified observation throughout. -/
theorem failure_from_stages (hbuild : BuildStages) : AllPointsFailure := by
  obtain ⟨σ,b,g,h⟩ := exists_model
  obtain ⟨F,hF,_,ν,hn,hν,hm,hu,w,hw,_⟩ :=
    support_match_of_stages hbuild σ b g h _ (initial_sign _) 1 one_pos
  obtain ⟨ρ,hr,_,hmix,hent,_,_,hpoly⟩ := odd_consequences h hF
  have e : ρ = ν := Subtype.ext (hr.trans hn.symm)
  subst ρ
  have he : (exceptional ν).Nonempty := ⟨w,hw⟩
  obtain ⟨hd,hg,hnull,_,ht⟩ := support_ergodic ν hν hmix hm hu he
  exact ⟨ν,hν,hm,hu,hmix,hent,hpoly hu,observation_continuous,ht,
    exceptional ν, he, fun _ ha => ha.1,hd,hg,hnull,fun _ ha => exceptional_diverges ha⟩

end StationaryWords.Shift
