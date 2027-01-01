-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Reading
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace Staging

variable {σ : Measure Residues} {b : Schedule} {g : Waves}
  {i j : ℕ} {δ : ℝ} {ρ : Walks.Law} {R : BlockRules}

def replaced (a : Reading σ b g) (i : ℕ) (R : BlockRules) (p : State) :=
  tileRead (Markers.length b i) R (Markers.cuts b g i p)
    (name b g a.mark p) (name b g a.F p) 0

theorem replacement_name (hm : Model σ b g) (a : Reading σ b g) (i : ℕ) (R : BlockRules) :
    ∀ᵐ p ∂law b σ, name b g (replaced a i R) p =
      tileRead (Markers.length b i) R (Markers.cuts b g i p)
        (name b g a.mark p) (name b g a.F p) := by
  filter_upwards [translate_name hm a.obs.1, translate_name hm a.measurable,
    translate_name hm (Markers.tick_measurable (b.l i))] with p hf hh hc
  funext t
  rw [Markers.read_at, replaced, Markers.cuts, Markers.cuts]
  unfold Markers.atTime
  rw [funext (hc t), funext (hh t), funext (hf t), tileRead_translate, add_zero]

theorem replacement_odd (hm : Model σ b g) {a : Reading σ b g}
    (hr : ValidBlockRules a.tiles a.W j (Markers.length b i) ρ δ R) :
    OddSign (law b σ) (replaced a i R) := by
  have hl := (Markers.length_sq b i).1
  constructor
  · exact (measurable_pi_apply 0).comp
      (measurable_tileRead _ _ (Markers.cuts_measurable hm i)
        (measurable_sample_name b g a.measurable) (measurable_sample_name b g a.obs.1))
  filter_upwards [negate_name hm a.obs, Markers.tile_cuts hm i] with p hp hc
  have hn : name b g a.F (flip p) = negateSigns (name b g a.F p) := funext hp
  unfold replaced
  rw [Markers.flip_cuts,a.invariant,hn,hr.negate hl hc]
  rfl

theorem replacement_tiled (hm : Model σ b g) {a : Reading σ b g}
    (hr : ValidBlockRules a.tiles a.W j (Markers.length b i) ρ δ R)
    (hn : ∀ᵐ p ∂law b σ, ∀ t, Markers.cuts b g i p t = true → name b g a.mark p t = true) :
    ∀ᵐ p ∂law b σ, TileCuts (Markers.length b i)
      (nextTiles a.tiles a.W j (Markers.length b i) ρ δ)
      (name b g (replaced a i R) p) (Markers.cuts b g i p) := by
  filter_upwards [Markers.tile_cuts hm i, a.tiled, hn, replacement_name hm a i R]
    with p hc h hp he
  rw [he]
  exact hr.tileCuts (Markers.length_sq b i).1 hc h hp

theorem replacement_cost (hm : Model σ b g) {a : Reading σ b g}
    (hr : ValidBlockRules a.tiles a.W j (Markers.length b i) ρ δ R)
    (hcost : ((a.m^2+3*a.m : ℕ) : ℝ) ≤ δ^2 * Markers.length b i)
    {Z : Set State} (hZ : (law b σ).real Z ≤ δ^2)
    (hz : ∀ p ∉ Z, ∀ d : ℕ, Markers.length b i ≤ d → ∀ s : ℤ, s ≤ 0 → 0 < s+d →
      TileGood j ρ δ (wordWindow s d (name b g a.F p))) :
    (law b σ).real {p | replaced a i R p ≠ a.F p} ≤ 2*δ^2 := by
  have := (construction.2 σ b g hm).1
  let P := {p | front (a.m^2+3*a.m) (Markers.cuts b g i p)}
  have hl := (Markers.length_sq b i).1
  have hP : (law b σ).real P ≤ δ^2 :=
    (front_measure hm i _).trans ((div_le_iff₀ (by positivity)).mpr hcost)
  have hsub : {p | replaced a i R p ≠ a.F p} ≤ᵐ[law b σ] Z ∪ P := by
    filter_upwards [Markers.tile_cuts hm i] with p hc
    intro he
    by_cases hp : p ∈ Z
    · exact Or.inl hp
    obtain ⟨s,d,hs,ht,hd,hu,hc',ha⟩ := hc.cover hl 0
    have hn : tileRead (Markers.length b i) R (Markers.cuts b g i p)
        (name b g a.mark p) (name b g a.F p) 0 ≠ name b g a.F p 0 := by
      simpa only [replaced, name, le_refl, ite_true, Int.toNat_zero, Function.iterate_zero_apply]
        using (show replaced a i R p ≠ a.F p from he)
    have hlt := (hr.change hd hu hc' ha hs ht hn).resolve_left
      (not_not.mpr (hz p hp d hd s hs ht))
    exact Or.inr ⟨(-s).toNat,by omega,by rwa [show -(((-s).toNat : ℕ):ℤ) = s by omega]⟩
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)) ?_
  rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add hZ hP)

end Staging

end StationaryWords.Shift
