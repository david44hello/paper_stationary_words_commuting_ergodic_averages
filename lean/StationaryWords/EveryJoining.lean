-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SupportMatch
public import StationaryWords.ListDensity
public import StationaryWords.ListPartner
public import StationaryWords.PieceLimit
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace Lists

/-- Convergence on equal pieces against all continuous tests, formulated
before making the generic choices of partners. -/
def EqualPieces : Prop :=
  ∀ {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {R : Y → Y}, Continuous R → ∀ {d : ℕ} (hd : 0 < d) {z : Fin d → Word}
      {a : Word} {y : Y} {θ : Fin d → ProbabilityMeasure (Word × Y)}
      {ρ : ProbabilityMeasure (Word × Y)},
    (∀ f : C(Word × Y,ℝ), values ρ f = (d:ℝ)⁻¹ * ∑ i, values (θ i) f) →
    (∀ i, Tendsto (orbit (joint R) (z i,y)) atTop (𝓝 (θ i))) →
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => pieceError hd a z (φ j)) atTop (𝓝 0)) →
    ρ ∈ limits R a y

variable {ν : Law} {a : Word}

/-- The same partner can be used in every piece. Each ergodic joining
projects a conull set of generic pairs with first coordinate in G. -/
theorem list_limit (h : EqualPieces) (ha : fits ν a)
    {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {R : Y → Y} (hR : Continuous R) {μ : ProbabilityMeasure Y}
    {ρ : ProbabilityMeasure (Word × Y)} (hρ : ρ ∈ uniformAverages (ergodicJoinings ν R μ)) :
    ∀ᵐ y ∂(μ : Measure Y), ρ ∈ limits R a y := by
  obtain ⟨d,hd,θ,hθ,hv⟩ := hρ
  obtain ⟨G,hG,hν,hf⟩ := ha
  have hp : ∀ᵐ y ∂(μ : Measure Y), ∀ i, ∃ z ∈ G, Tendsto (orbit (joint R) (z,y))
      atTop (𝓝 (θ i)) := by
    rw [ae_all_iff]
    exact fun i => partner_generic hR (hθ i).1 (hθ i).2 hG hν
  filter_upwards [hp] with y hy
  choose z hz ht using hy
  exact h hR hd hv ht (hf d hd z hz)

theorem every_joining (h : EqualPieces) (hν : Stationary ν) (hu : UniqueInvariant ν)
    (hs : Ergodic S (ν : Measure Word)) (ha : a ∈ K ν) (hf : fits ν a) :
    AllJoinings ν a := by
  intro Y _ _ _ _ R μ hμ
  have hall := simultaneous_limits R a μ (uniformAverages (ergodicJoinings ν R μ))
    (fun _ hρ => list_limit h hf R.continuous hρ)
  filter_upwards [hall,ae_orbit_generic (μ := μ) hμ] with y hy hy'
  refine Subset.antisymm (fun _ ht => limit_is_joining hν hu ha R.continuous hy' ht) ?_
  have hc : IsClosed (limits R a y) := by
    simp only [limits, mapClusterPt_atTop_iff_forall_mem_closure, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_closure
  exact (lists_dense R.continuous hμ hs).trans (closure_minimal hy hc)

theorem support_all_of_pieces (h : EqualPieces) : SupportAll := by
  intro σ b g hm F₀ h₀ ε hε
  obtain ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,he,hg,hp,hfit⟩ :=
    support_fit σ b g hm F₀ h₀ ε hε
  obtain ⟨ρ,hρ,herg,_⟩ := Staging.name_factor hm hF
  have heq : ρ = ν := Subtype.ext (hρ.trans hn.symm)
  subst ρ
  obtain ⟨τ,hτ,_,hmix,_⟩ := odd_law hm hF
  have heq : τ = ν := Subtype.ext (hτ.trans hn.symm)
  subst τ
  obtain ⟨hw,hs,hd,ho,hzero⟩ := properties hν hmin hmix he hfit
  exact ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,he,hg,hp,residual ν,hw,hs,hd,ho,hzero,
    fun _ hx => every_joining h hν hu herg hx.1.1 hx.2⟩

theorem equal_pieces : EqualPieces := by
  intro Y _ _ _ _ R hR d hd z a y θ ρ hρ hθ h
  exact piece_limit hR hd hρ hθ h

end Lists

/-- Theorem 5.5. The single distinguished name and null residual set
are fixed before choosing the partner system. -/
theorem support_all : SupportAll := Lists.support_all_of_pieces Lists.equal_pieces

end StationaryWords.Shift
