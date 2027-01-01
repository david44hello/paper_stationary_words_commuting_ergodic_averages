-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

abbrev Word := ℤ → Bool

def S : Word → Word := SymbolicDynamics.FullShift.shift 1

def sign (b : Bool) : ℝ := if b then 1 else -1

def productSign (p : Word × Word) : ℝ := sign (p.1 0) * sign (p.2 0)

def square : Word × Word → Word × Word := Prod.map S S

def corr (a z : Word) (n : ℕ) : ℝ :=
  birkhoffAverage ℝ square productSign (n+1) (S a, S z)

def Matches (a z : Word) : Prop :=
  MapClusterPt (1 : ℝ) atTop (corr a z) ∧ MapClusterPt (-1 : ℝ) atTop (corr a z)

abbrev Law := ProbabilityMeasure Word

def K (ν : Law) : Set Word := (ν : Measure Word).support

def exceptional (ν : Law) : Set Word := {a | a ∈ K ν ∧ ∀ᵐ z ∂(ν : Measure Word), Matches a z}

def Stationary (ν : Law) : Prop := MeasurePreserving S ν ν

def WeakMixing (ν : Law) : Prop :=
  Ergodic square ((ν : Measure Word).prod ν)

def Minimal (ν : Law) : Prop :=
  ∀ a ∈ K ν, K ν ⊆ closure (range fun n : ℕ => S^[n] a)

def UniqueInvariant (ν : Law) : Prop :=
  ∀ ρ : Law, Stationary ρ → (∀ᵐ x ∂(ρ : Measure Word), x ∈ K ν) → ρ = ν

def TransitiveSquare (ν : Law) : Prop :=
  ∀ U V : Set (Word × Word), IsOpen U → IsOpen V →
    (U ∩ (K ν ×ˢ K ν)).Nonempty → (V ∩ (K ν ×ˢ K ν)).Nonempty →
    ∀ M : ℕ, ∃ x ∈ U ∩ (K ν ×ˢ K ν), ∃ n ≥ M, square^[n] x ∈ V ∩ (K ν ×ˢ K ν)

def orbit {X : Type*} [MeasurableSpace X] (T : X → X) (x : X) (n : ℕ) :
    ProbabilityMeasure X := ⟨empiricalMeasure T (T x) n, inferInstance⟩

variable {Y : Type*} [MeasurableSpace Y]

def joint (R : Y → Y) : Word × Y → Word × Y := Prod.map S R

def Joining (ν : Law) (R : Y → Y) (μ : ProbabilityMeasure Y)
    (θ : ProbabilityMeasure (Word × Y)) : Prop :=
  MeasurePreserving (joint R) θ θ ∧ MeasurePreserving Prod.fst (θ : Measure (Word × Y)) (ν : Measure Word) ∧
    MeasurePreserving Prod.snd (θ : Measure (Word × Y)) (μ : Measure Y)

variable [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

def limits (R : Y → Y) (a : Word) (y : Y) : Set (ProbabilityMeasure (Word × Y)) :=
  {θ | MapClusterPt θ atTop (orbit (joint R) (a, y))}

def RealizesErgodic (ν : Law) (a : Word) (R : Y → Y) (μ : ProbabilityMeasure Y) : Prop :=
  ∀ᵐ y ∂(μ : Measure Y), {θ | Joining ν R μ θ ∧ Ergodic (joint R) θ} ⊆ limits R a y ∧
    limits R a y ⊆ {θ | Joining ν R μ θ}

def SupportErgodic : Prop :=
  ∀ ν : Law, Stationary ν → WeakMixing ν → Minimal ν → UniqueInvariant ν →
    (exceptional ν).Nonempty →
    closure (exceptional ν) = K ν ∧ IsGδ (exceptional ν) ∧
    (ν : Measure Word) (exceptional ν) = 0 ∧
    (∀ a ∈ exceptional ν, ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z]
      [MeasurableSpace Z] [BorelSpace Z] (R : Z ≃ₜ Z) (μ : ProbabilityMeasure Z),
        Ergodic R μ → RealizesErgodic ν a R μ) ∧ TransitiveSquare ν
end StationaryWords.Shift

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped unitInterval
open Polynomial

def pathValue (a z : Word) (N : ℕ) (t : I) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 ⌊(t : ℝ) * N⌋₊, sign (a (j : ℤ)) * sign (z (j : ℤ))

def PathLimit (a z : Word) (f : I → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformly (fun i => pathValue a z (φ i)) f atTop

def AllPaths (a z : Word) : Prop :=
  ∀ f : I → ℝ, PathLimit a z f ↔ f 0 = 0 ∧ LipschitzWith 1 f

def stamp (n N : ℕ) : I :=
  ⟨(min n N : ℕ) / (N : ℝ), by
    constructor
    · positivity
    · by_cases h : N = 0
      · simp [h]
      rw [div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast min_le_right n N⟩

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

def TimeLimit (R : Y → Y) (a : Word) (y : Y) (ρ : ProbabilityMeasure (I × Word × Y)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f : C(I × Word × Y, ℝ),
    Tendsto (fun i => (φ i : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (φ i),
      f (stamp j (φ i), S^[j] a, R^[j] y)) atTop (𝓝 (∫ x, f x ∂(ρ : Measure (I × Word × Y))))

def JoiningPath (ν : Law) (R : Y → Y) (μ : ProbabilityMeasure Y)
    (ρ : ProbabilityMeasure (I × Word × Y)) : Prop :=
  ∃ θ : I → ProbabilityMeasure (Word × Y), Measurable θ ∧
    (∀ t, Joining ν R μ (θ t)) ∧ ∀ f : C(I × Word × Y, ℝ),
    (∫ p, f p ∂(ρ : Measure (I × Word × Y))) =
      ∫ t : I, ∫ p, f (t,p) ∂(θ t : Measure (Word × Y))

def AllJoinings (ν : Law) (a : Word) : Prop :=
  ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (R : Z ≃ₜ Z) (μ : ProbabilityMeasure Z), Ergodic R μ →
      ∀ᵐ y ∂(μ : Measure Z), limits R a y = {θ | Joining ν R μ θ}

def AllTimeLimits (ν : Law) (a : Word) : Prop :=
  (∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (R : Z ≃ₜ Z) (μ : ProbabilityMeasure Z), Ergodic R μ →
      ∀ᵐ y ∂(μ : Measure Z), ∀ ρ, TimeLimit R a y ρ ↔ JoiningPath ν R μ ρ) ∧
    ∀ᵐ z ∂(ν : Measure Word), AllPaths a z

def UniversalSet (ν : Law) (w : Word) : Prop :=
  ∃ E : Set Word, w ∈ E ∧ E ⊆ exceptional ν ∧ closure E = K ν ∧
    IsGδ E ∧ (ν : Measure Word) E = 0 ∧ ∀ a ∈ E, AllJoinings ν a ∧ AllTimeLimits ν a

def AtomicSpectrum (ν : Law) (ε : ℝ) : Prop :=
  ∃ ρ : ProbabilityMeasure Circle, (∃ D : Set Circle, D.Countable ∧
    ∀ᵐ t ∂(ρ : Measure Circle), t ∈ D) ∧
    (ρ : Measure Circle).real {(-1 : Circle)} > 1 - ε ∧
    ∀ j : ℤ, (∫ t : Circle, (t : ℂ) ^ j ∂(ρ : Measure Circle)) =
      ∫ x : Word, (sign (x 0) : ℂ) * (sign (x j) : ℂ) ∂(ν : Measure Word)

def CancelsL1 (a : Word) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (R : Z ≃ᵐ Z), MeasurePreserving R μ μ →
    ∀ g : Z → ℂ, Integrable g μ → ∀ᵐ y ∂μ,
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, (sign (a n) : ℂ) * g (R^[n] y)) atTop (𝓝 0)

def Atomic : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ ν : Law, Stationary ν ∧ Minimal ν ∧
    UniqueInvariant ν ∧ AtomicSpectrum ν ε ∧ ∃ a ∈ K ν, CancelsL1 a
end StationaryWords.Shift
