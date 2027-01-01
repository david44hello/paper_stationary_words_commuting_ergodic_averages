-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Joinings
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

/-- The coordinate of a sign sequence is a continuous observation. -/
def observation (z : Word) : ℝ := sign (z 0)

theorem observation_continuous : Continuous observation :=
  (continuous_of_discreteTopology (f := sign)).comp (continuous_apply 0)

/-- Averages of the same continuous observable on two points of the same shift. -/
def selfAverage (a z : Word) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, observation (S^[n] a) * observation (S^[n] z)

theorem corr_selfAverage (a z : Word) (n : ℕ) : corr a z n = selfAverage a z (n+1) := by
  rw [corr_eq, selfAverage]
  congr 1
  refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    simp [observation, S_iterate_apply]

theorem exceptional_diverges {ν : Law} {a : Word} (ha : a ∈ exceptional ν) :
    ∀ᵐ z ∂(ν : Measure Word), z ∈ K ν ∧
      ¬ ∃ c : ℝ, Tendsto (selfAverage a z) atTop (𝓝 c) := by
  have hK : ∀ᵐ z ∂(ν : Measure Word), z ∈ K ν := Measure.support_mem_ae
  filter_upwards [hK, ha.2] with z hz hm
  refine ⟨hz, ?_⟩
  rintro ⟨c,hc⟩
  apply hm.diverges c
  simpa only [Function.comp_def, ← corr_selfAverage] using hc.comp (tendsto_add_atTop_nat 1)

/-- For the counterexample, one source point works for almost every partner.
The excluded partner set may depend on the source point. -/
def AllPointsFailure : Prop :=
  ∃ ν : Law, Stationary ν ∧ Minimal ν ∧ UniqueInvariant ν ∧ WeakMixing ν ∧
    Walks.HasEntropy ν 0 ∧ UniformPoly (K ν) ∧
    Continuous observation ∧ TransitiveSquare ν ∧
    ∃ E : Set Word, E.Nonempty ∧ E ⊆ K ν ∧ closure E = K ν ∧ IsGδ E ∧
      (ν : Measure Word) E = 0 ∧
      ∀ a ∈ E, ∀ᵐ z ∂(ν : Measure Word), z ∈ K ν ∧
        ¬ ∃ c : ℝ, Tendsto (selfAverage a z) atTop (𝓝 c)

theorem initial_sign (μ : Measure State) : OddSign μ (fun p => p.2 0) := by
  refine ⟨(measurable_pi_apply 0).comp measurable_snd, ?_⟩
  exact Eventually.of_forall fun _ => rfl

/-- Deduction of the all-points failure from the model's existence and
Theorems 5.2 and 5.3. -/
theorem failure_of_odd_match (hex : ∃ σ b g, Model σ b g)
    (hodd : OddTests) (hmatch : SupportMatch) : AllPointsFailure := by
  obtain ⟨σ,b,g,h⟩ := hex
  obtain ⟨F,hF,_,ν,hn,hν,hm,hu,w,hw,_⟩ :=
    hmatch σ b g h _ (initial_sign _) 1 one_pos
  obtain ⟨ρ,hr,_,hmix,hent,_,_,hpoly⟩ := (hodd σ b g h F hF).2
  have e : ρ = ν := Subtype.ext (hr.trans hn.symm)
  subst ρ
  have he : (exceptional ν).Nonempty := ⟨w,hw⟩
  obtain ⟨hd,hg,hnull,_,ht⟩ := support_ergodic ν hν hmix hm hu he
  exact ⟨ν,hν,hm,hu,hmix,hent,hpoly hu,observation_continuous,ht,
    exceptional ν, he, fun _ ha => ha.1,hd,hg,hnull,fun _ ha => exceptional_diverges ha⟩

theorem supportAll_of_timeLimits (h : TimeLimits) : SupportAll := by
  intro σ b g hm F₀ h₀ ε hε
  obtain ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,hw,hg,hp,E,hE,hs,hd,ho,hnull,ha⟩ :=
    h σ b g hm F₀ h₀ ε hε
  exact ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,hw,hg,hp,E,hE,hs,hd,ho,hnull,fun a he => (ha a he).1⟩

theorem supportMatch_of_supportAll (h : SupportAll) : SupportMatch := by
  intro σ b g hm F₀ h₀ ε hε
  obtain ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,hw,hg,hp,_⟩ := h σ b g hm F₀ h₀ ε hε
  exact ⟨F,hF,hδ,ν,hn,hν,hmin,hu,w,hw,hg,hp,trivial⟩

end StationaryWords.Shift
