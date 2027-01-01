-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridStationary
public import StationaryWords.GridCompact
public import StationaryWords.GridOrder
public import StationaryWords.GridSupport
public import StationaryWords.GridCompatible
public import StationaryWords.GridMarginal
public import StationaryWords.WordsComplete
public import StationaryWords.GridCount
public import StationaryWords.GridTestLimits
public import StationaryWords.GridSqueeze
public import StationaryWords.GridExtend
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}
    {N : ℕ → ℕ} {B : Set Y} {γ : Measure (Word R)}

private theorem raw_compatible (h : Acts X V) (t : Choices k m) (B : Set Y) :
    ∀ᵐ z ∂gridLaw X V B t, Compatible z := by
  apply Measure.ae_smul_measure
  rw [ae_map_iff (measurable_aligned h t).aemeasurable isClosed_compatible.measurableSet]
  exact Eventually.of_forall (aligned_compatible h t)

private theorem realize_one (hfk : Recurrence.{u})
    (hk : 1 ≤ k) (hm : 2 ≤ m) (h : Acts X V) (hi : IntegratedAlong X B 1 N γ)
    (t : Choices k m) :
    ∃ κ : Measure (Grid k m R), Coupling γ κ ∧
      ∀ᵐ y ∂X.μ.restrict (event V B t), aligned X V t y ∈ κ.support := by
  have := gridLaw_finite V hi.2.1 t
  obtain ⟨φ,σ,hφ,hw⟩ := grid_compact (ν := gridLaw X V B t) hi.2.2.1
  have hn := hi.2.2.1.comp hφ.tendsto_atTop
  have hi' : IntegratedAlong X B 1 (N ∘ φ) γ :=
    ⟨hi.1,hi.2.1,hn,hi.2.2.2.1,fun f => (hi.2.2.2.2 f).comp hφ.tendsto_atTop⟩
  have hγ := Companion.stationary_direction X B _ _ _ hi'
  have := hγ.1
  have := hw.1
  have hc := grid_compatible (raw_compatible h t B) hn hw
  have hd (i : Vertex k m) : σ.map (fun z => z i) ≤ γ :=
    grid_order (marginal_le h hi' hw i)
  obtain ⟨κ,hκ,hac⟩ := complete_coupling hk hm hγ (grid_stationary hn hw) hc hd
  exact ⟨κ,hκ,(in_support hfk hk h hi.1 hi.2.1 hn hw).mono fun _ hy =>
    hac.support_mono hy⟩

/-- Countably many draws, one coupling. The forward integrated law
suffices here even when the second, backward law is also specified. -/
theorem realize_all (hfk : Recurrence.{u})
    (hk : 1 ≤ k) (hm : 2 ≤ m) (h : Acts X V) (hi : IntegratedAlong X B 1 N γ) :
    ∃ κ : Measure (Grid k m R), Coupling γ κ ∧ Realizations X V B κ := by
  choose κ hc hr using realize_one hfk hk hm h hi
  obtain ⟨ρ,hρ,hac⟩ := common_coupling κ hc
  exact ⟨ρ,hρ,fun t => (hr t).mono fun _ hy => (hac t).support_mono hy⟩

/-- Theorem 6.1, from the Furstenberg–Katznelson recurrence theorem. -/
theorem intlaw (hfk : Recurrence.{u}) : claimIntlaw.{u} := by
  rintro Y _ k m R X B γ hk hm ⟨N, hi⟩ hf
  obtain ⟨V,hV⟩ := acts_exists X
  obtain ⟨κ,hc,hr⟩ := realize_all hfk hk hm hV hi
  have hcount := count_bound hV hi.1 hm hf hc hr
  have hγ := Companion.stationary_direction X B _ _ _ hi
  have := hγ.1
  refine image_conclusions hk hm hi.1 hγ (fun C hC => ?_) (fun hg C hC => ?_)
  · exact squeeze_count hk hC inter_subset_right hi.1 hcount hi.2.2.1 (estimates_integrated hi)
  · exact squeeze_count hk hC (Subset.refl _) (starts_measurable X hi.1 hC) hcount hi.2.2.1
      (estimates_generic hi.2.2.1 hg inter_subset_right)

end StationaryWords.Words.Grids
