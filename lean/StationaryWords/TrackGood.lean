-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TrackIntervals
public import StationaryWords.TrackDensity
public import StationaryWords.TrackLarge
public import StationaryWords.TrackRecord
public import StationaryWords.TrackSize
public import StationaryWords.TrackSpeed
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical

namespace Track

variable {σ : Measure Residues} {b : Schedule} {g : Waves} {i B d : ℕ}
  {G A : Set State} {F : State → Fin d} {δ : ℝ}

theorem selected_tendsto (hb : Interleaved b) : Tendsto b.l atTop atTop := by
  apply StrictMono.tendsto_atTop
  apply strictMono_nat_of_lt_succ
  intro i
  have := hb i
  have := hb (i+1)
  omega

/-- Only the first i prefix lengths may fail the density requirement.
Taking i itself as threshold avoids a separate growth estimate here. -/
def retained (b : Schedule) (g : Waves) (δ : ℝ) (G : Set State) (i : ℕ) (p : State) : Prop :=
  clockGood b i p ∧ walkGood g (b.l i) p ∧ ∀ N ≥ i,
    ((misses (T b g) G p N).card : ℝ) ≤ δ/8 * N

theorem measurable_retained (b : Schedule) (g : Waves) (δ : ℝ)
    (hG : MeasurableSet G) (i : ℕ) :
    MeasurableSet {p | retained b g δ G i p} := by
  simp only [retained, ofPred_and, ofPred_forall]
  refine (measurableSet_clockGood b i).inter ((measurable_walk g (b.l i)).inter ?_)
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  simp only [misses, ← birkhoffSum_indicator_compl]
  exact measurableSet_le (Finset.measurable_fun_sum _ fun k _ =>
    (measurable_one.indicator hG.compl).comp ((Suspension.measurable_T b g).iterate k))
    measurable_const

theorem eventual_retained (hm : Model σ b g) (hG : MeasurableSet G)
    (hδ : (law b σ).real Gᶜ < δ / 8) :
    ∀ᵐ p ∂law b σ, ∀ᶠ i in atTop, retained b g δ G i p := by
  have := (construction.2 σ b g hm).1
  filter_upwards [tracking_clock hm, eventual_walk hm,
    tracking_density (model_ergodic hm) hG hδ] with p hp hw he
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  filter_upwards [hp, (selected_tendsto hm.2.1).eventually hw,
    eventually_ge_atTop k] with i hi hi' hi''
  exact ⟨hi, hi', fun n hn => hk n (hi''.trans hn)⟩

theorem large_retained (hm : Model σ b g) (hd : 0 < δ)
    (hA : ∀ᵐ p ∂law b σ, p ∈ A) (hG : MeasurableSet G)
    (hδ : (law b σ).real Gᶜ < δ / 8) :
    ∀ᶠ i in atTop, ∃ E : Set State, MeasurableSet E ∧ 1-δ ≤ (law b σ).real E ∧
      E ⊆ A ∧ ∀ p ∈ E, retained b g δ G i p := by
  have := (construction.2 σ b g hm).1
  let A' := (toMeasurable (law b σ) Aᶜ)ᶜ
  have hsub : A' ⊆ A := compl_subset_comm.mp (by
    simpa only [A', compl_compl] using (subset_toMeasurable (law b σ) Aᶜ))
  have ha : ∀ᵐ p ∂law b σ, p ∈ A' := by
    rw [ae_iff] at hA ⊢
    change (law b σ) A'ᶜ = 0
    rw [show A'ᶜ = toMeasurable (law b σ) Aᶜ from compl_compl _, measure_toMeasurable]
    exact hA
  let P (i : ℕ) (p : State) := p ∈ A' ∧ retained b g δ G i p
  have hp : ∀ᵐ p ∂law b σ, ∀ᶠ i in atTop, P i p := by
    filter_upwards [ha, eventual_retained hm hG hδ] with p h₁ h₂
    exact h₂.mono fun _ h => ⟨h₁,h⟩
  have hme (i) : MeasurableSet {p | P i p} :=
    (measurableSet_toMeasurable _ _).compl.inter (measurable_retained b g δ hG i)
  filter_upwards [tracking_large hme hp hd] with i hi
  obtain ⟨E,hE,hμ,hP⟩ := hi
  exact ⟨E,hE,hμ,fun x hx => hsub (hP x hx).1, fun x hx => (hP x hx).2⟩

end Track

end StationaryWords.Shift
