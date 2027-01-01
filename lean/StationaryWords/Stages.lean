-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MatchLimit
public import StationaryWords.PieceData
public import StationaryWords.StageMaximal
public import StationaryWords.StageWindows
public import StationaryWords.StageChoice
public import StationaryWords.Suspension
public import StationaryWords.Failure
public import StationaryWords.Poly
public import StationaryWords.OddLaw
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

/-- The base of the construction exists independently of the remaining
matching and weak mixing arguments. -/
theorem all_points_of_match (ho : OddTests) (hm : SupportMatch) : AllPointsFailure :=
  failure_of_odd_match exists_model ho hm

/-- Data to be constructed inductively. Each finite stage supplies matches
of the old name, before the next change of the observation. -/
def TiledStages (μ : Measure State) (b : Schedule) (g : Waves) (F₀ : State → Bool)
    (ε : ℝ) : Prop :=
  ∃ (F : ℕ → State → Bool) (m : ℕ → ℕ) (families : ℕ → TileFamily)
    (W : ∀ j, Fin (m j) → Bool),
    F 0 = F₀ ∧ (∀ j, OddSign μ (F j)) ∧ ChangeBounds μ F (tileChangeBudget ε) ∧
    (∀ j, 1 ≤ j → 0 < m j) ∧ Tendsto m atTop atTop ∧
    (∀ j, 1 ≤ j → ∀ᶠ k in atTop, ∀ᵐ p ∂μ,
      name b g (F k) p ∈ tiledWords (m j) (families j)) ∧
    TileEstimates families m (tileTolerance ε) (fun j => μ.map (name b g (F j))) ∧
    NestedPrefixes m W ∧ ContainsPrefixes families m W ∧
    (∀ a : Word, (∀ j, wordWindow 1 (m j) a = W j) →
      ∀ᵐ x ∂μ, StageHit b g F ε a 1 x ∧ StageHit b g F ε a (-1) x) ∧
    ∀ a : Word, (∀ j, wordWindow 1 (m j) a = W j) → ∀ ν : Law,
      (ν : Measure Word) = μ.map (name b g (stabilizedSign F)) → fits ν a

/-- Existence of successive readings, including the piecewise prefix estimates. -/
def BuildStages : Prop :=
  ∀ σ b g, Model σ b g → ∀ F₀, OddSign (law b σ) F₀ → ∀ ε : ℝ, 0 < ε →
    TiledStages (law b σ) b g F₀ ε

/-- For the stationary weakly mixing name law, oddness gives centering.
Uniform genericity then gives polynomial cancellation for the chosen word. -/
theorem fit_of_stages (hbuild : BuildStages) : MatchConstruction fits := by
  intro σ b g h F₀ h₀ ε hε
  obtain ⟨F, m, families, W, hinit, hF, hch, hm, hmt, ht, he, hn, hc, hmatch,hfit⟩ :=
    hbuild σ b g h F₀ h₀ ε hε
  obtain ⟨hprob, hp, hb, hi⟩ := Suspension.automorphism b g h.1
  have : IsProbabilityMeasure (law b σ) := hprob
  have hodd := hch.oddSign (summable_tileChangeBudget ε) hF
  obtain ⟨ν, hlaw, hν, hw, hcent⟩ := odd_law h hodd
  have hup := (polynomial_cancellation hν hw hcent).2.1
  obtain ⟨_, herr, _, _, hmin, huniq, w, hw, hwg, hwpre⟩ :=
    support_of_tiled_readings hε hp hb hF hch hlaw hν hm hmt ht he hn hc
  rw [hinit] at herr
  refine ⟨_,hodd,herr,ν,hlaw,hν,hmin,huniq,w,⟨hw,?_⟩,hwg,hup w hwg,hfit w hwpre ν hlaw⟩
  have hx := (names_shift_ae hp hb (hi.mono fun _ hv => hv.1) hodd.1).1
  rw [hlaw, ae_map_iff hx.aemeasurable (measurable_matches w)]
  filter_upwards [hmatch w hwpre, eventual_stage_error hp (fun j => (hF j).1) hε hch] with x hh hh'
  exact ⟨stage_cluster hh.1 hh', stage_cluster hh.2 hh'⟩

theorem support_match_of_stages (hbuild : BuildStages) : SupportMatch := by
  intro σ b g hm F₀ h₀ ε hε
  obtain ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,hw,hg,hp,_⟩ :=
    fit_of_stages hbuild σ b g hm F₀ h₀ ε hε
  exact ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,hw,hg,hp,trivial⟩

theorem all_points_of_stages (hbuild : BuildStages) (htest : OddTests) : AllPointsFailure :=
  all_points_of_match htest (support_match_of_stages hbuild)

end StationaryWords.Shift
