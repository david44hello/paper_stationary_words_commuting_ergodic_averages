-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section

namespace StationaryWords.Walks
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

abbrev Word := ℕ → Bool
abbrev Name := ℤ → Bool
abbrev Law := Measure Name
abbrev Increments (G : Type*) := ℤ → G
abbrev WalkLaw := Measure (Increments ℤ)

def sign (b : Bool) : ℝ := if b then 1 else -1

def forward (z : Name) : Word := fun n => z n

def complexWord (a : Word) : ℕ → ℂ := fun n => (sign (a n) : ℂ)

def shift {A : Type*} (x : ℤ → A) : ℤ → A :=
  SymbolicDynamics.FullShift.shift 1 x

def fair (I : Type*) : Measure (I → Bool) :=
  Measure.infinitePi (fun _ : I => uniformOn (Set.univ : Set Bool))

instance fair_probability (I : Type*) : IsProbabilityMeasure (fair I) := by
  unfold fair
  infer_instance

def position {G : Type*} [AddCommGroup G] (c : Increments G) (n : ℕ) : G :=
  ∑ j ∈ Finset.range n, c (j : ℤ)

def positionZ {G : Type*} [AddCommGroup G] (c : Increments G) : ℤ → G
  | .ofNat n => position c n
  | .negSucc n => -(∑ j ∈ Finset.range (n+1), c (Int.negSucc j))

def readScenery (x : Increments ℤ × (ℤ → Bool)) : Name :=
  fun t => x.2 (positionZ x.1 t)

def sceneryLaw (μ : WalkLaw) : Law :=
  (μ.prod (fair ℤ)).map readScenery

instance scenery_probability (μ : WalkLaw) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sceneryLaw μ) := by
  unfold sceneryLaw
  infer_instance

open scoped Classical in
def visits {G : Type*} [AddCommGroup G] (c : Increments G) (a : G) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n => position c n = a).card

def scaledVisits (c : Increments ℤ) (a : ℤ) (N : ℕ) : ℝ :=
  visits c a N * Real.log (Real.log N) / N

def CriticalRate (c : Increments ℤ) : Prop :=
  let lo := limsup (fun N => (scaledVisits c 0 N : EReal)) atTop
  let hi := limsup (fun N => ⨆ a : ℤ, (scaledVisits c a N : EReal)) atTop
  0 < lo ∧ lo ≤ hi ∧ hi < ⊤

def period (p j : ℕ) : ℕ := p ^ (2 ^ (2 ^ (j+4) : ℕ) : ℕ)

def periodicWindow (v : Word) (P M : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n + P ≤ M → v (n+P) = v n

def mismatches (a b : Word) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n => a n ≠ b n).card

def Approximation (p : ℕ) (μ : WalkLaw) : Prop :=
  ∃ (W : ℕ → Finset Word) (η : ℕ → ℝ),
    (∀ j, period p j ∣ period p (j+1)) ∧
    (∀ j, (W j).card ≤ 2 ^ (2^j + 2*j^2 : ℕ) ∧
      ∀ w ∈ W j, Function.Periodic w (period p j)) ∧
    (∀ j, 0 ≤ η j) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ᵐ c ∂μ, ∀ᶠ j in atTop, ∀ D : ℤ → Bool,
      let v : Word := fun n => D (position c n)
      periodicWindow v (period p j) (Nat.sqrt (period p (j+1))) ∧
      ∃ w ∈ W j, (mismatches v w (period p j) : ℝ) ≤ η j * period p j

def CriticalPath (p : ℕ) (μ : WalkLaw) : Prop :=
  IsProbabilityMeasure μ ∧ Ergodic shift μ ∧
  (∀ᵐ c ∂μ, (∀ j, c j ∈ Set.Icc (-1) 1) ∧ CriticalRate c) ∧
  Approximation p μ

def claimCriticalPath : Prop := ∃ μ, CriticalPath 2 μ

def mean (v : ℕ → ℝ) (N : ℕ) : ℝ := (∑ n ∈ Finset.Icc 1 N, v n) / N

def complexMean (v : ℕ → ℂ) (N : ℕ) : ℂ := (∑ n ∈ Finset.Icc 1 N, v n) / N

def block (a : Word) (n l : ℕ) : Fin l → Bool := fun i => a (n+i.val)

def patternProb (ν : Law) {l : ℕ} (u : Fin l → Bool) : ℝ :=
  ν.real {z | block (forward z) 1 l = u}

def Generic (a : Word) (ν : Law) : Prop :=
  ∀ l : ℕ, ∀ u : Fin l → Bool,
    Tendsto (mean fun n => if block a n l = u then 1 else 0) atTop (𝓝 (patternProb ν u))

def correlation (a : Word) (z : Name) : ℕ → ℝ :=
  mean fun n => sign (a n) * sign (z n)

def Extremes (v : ℕ → ℝ) (b : ℝ) : Prop :=
  limsup v atTop = b ∧ liminf v atTop = -b

def phase (P : Polynomial ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.ofReal (P.eval (n : ℝ)))

def PolyCancellation (a : Word) : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ P : Polynomial ℝ,
    P.natDegree ≤ d → ‖complexMean (fun n => complexWord a n * phase P n) N‖ < ε

def tested (b : ℕ → ℂ) (z : Name) : ℕ → ℂ :=
  complexMean fun n => b n * (sign (z n) : ℂ)

def UniformMeanSquare (ν : Law) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ b : ℕ → ℂ, (∀ n, 1 ≤ n → ‖b n‖ ≤ 1) →
    (∫ z, ‖tested b z N‖ ^ 2 ∂ν) < ε

def CriticalWeight (ν : Law) : Prop :=
  IsProbabilityMeasure ν ∧ Ergodic shift ν ∧
  (∃ w : Word, Generic w ν ∧ (∀ᵐ z ∂ν, Extremes (correlation w z) 1)) ∧
  UniformMeanSquare ν ∧ (∀ w, Generic w ν → PolyCancellation w)

def claimCriticalWeight : Prop :=
  ∃ μ, CriticalPath 2 μ ∧ CriticalWeight (sceneryLaw μ)

def blockEntropy (ν : Law) (l : ℕ) : ℝ :=
  ∑ u : Fin l → Bool, Real.negMulLog (patternProb ν u)

def HasEntropy (ν : Law) (h : ℝ) : Prop :=
  Tendsto (fun l : ℕ => blockEntropy ν l / l) atTop (𝓝 h)

def entropyRange := Set.Icc (0 : ℝ) (Real.log 2)

theorem halfEntropy_exists {h : ℝ} (hh : h ∈ entropyRange) :
    ∃ x ∈ Set.Icc (0 : ℝ) 2⁻¹, Real.binEntropy x = h := by
  apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    Real.binEntropy_continuous.continuousOn
  simpa [entropyRange] using hh

open scoped Classical in
def halfEntropyInverse (h : ℝ) : ℝ :=
  if hh : h ∈ entropyRange then (halfEntropy_exists hh).choose else 0

def rho (h : ℝ) : ℝ := 1 - 2 * halfEntropyInverse h

def Stationary (ν : Law) : Prop := IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν

def GenericAt (a : Word) (σ : Law) (h : ℝ) : Prop :=
  Stationary σ ∧ Generic a σ ∧ HasEntropy σ h

def progression (q r : ℕ) (a : Word) (z : Name) : ℕ → ℝ :=
  mean fun n => if n % q = r % q then sign (a n) * sign (z n) else 0

def ExtremeWord (ν : Law) (h : ℝ) (a : Word) (σ : Law) : Prop :=
  GenericAt a σ h ∧ Ergodic shift σ ∧ PolyCancellation a ∧
  ∀ᵐ z ∂ν, Extremes (correlation a z) (rho h) ∧
    ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ, Extremes (progression q r a z) (rho h / q)

def GenericEntropy (ν : Law) : Prop :=
  (∀ᵐ z ∂ν, ∀ h ∈ entropyRange, ∀ (a : Word) (σ : Law), GenericAt a σ h →
    limsup (fun N => |correlation a z N|) atTop ≤ rho h) ∧
  ∀ h ∈ entropyRange, ∃ a σ, ExtremeWord ν h a σ

def claimGenericEntropy : Prop :=
  ∃ μ, CriticalPath 2 μ ∧ CriticalWeight (sceneryLaw μ) ∧ GenericEntropy (sceneryLaw μ)
end StationaryWords.Walks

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

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

/-- A residue sequence. The predicate `coherent` fixes index 0 and imposes compatibility. -/
abbrev Residues := ℕ → ℕ
abbrev Base := Residues × ℕ
abbrev State := Base × Word

def period (j : ℕ) : ℕ := 2 ^ (2 ^ ((j+1) * 2^(j+4)) : ℕ)

def coherent (s : Residues) : Prop :=
  s 0 = 0 ∧ ∀ j : ℕ, 1 ≤ j → s j < period j ∧ s (j+1) % period j = s j

def Odometer (σ : Measure Residues) : Prop :=
  IsProbabilityMeasure σ ∧ (∀ᵐ s ∂σ, coherent s) ∧
  ∀ j : ℕ, 1 ≤ j → ∀ t < period j, σ {s | s j = t} = (period j : ℝ≥0∞)⁻¹

def rotate (s : Residues) : Residues := fun j =>
  if j = 0 then 0 else (s j + 1) % period j

def back (s : Residues) : Residues := fun j =>
  if j = 0 then 0 else (s j + period j - 1) % period j

/-- The two sequences start at index zero. `Interleaved` requires positive values. -/
structure Schedule where
  r : ℕ → ℕ
  l : ℕ → ℕ

def Interleaved (b : Schedule) : Prop :=
  ∀ i, 1 ≤ b.r i ∧ b.r i + 1 < b.l i ∧ b.l i < b.r (i+1) ∧
    Nat.log 2 (period (b.r i + 1)) ≤ 2 ^ b.l i

def extra (s : Residues) (r : ℕ) : Prop :=
  s r = period r - 1 ∧ s (r+1) < period (r+1) / 2

def height (b : Schedule) (s : Residues) : ℕ :=
  if ∃ i, extra s (b.r i) then 2 else 1

def up (b : Schedule) (x : Base) : Base :=
  if x.2 + 1 < height b x.1 then (x.1, x.2+1) else (rotate x.1, 0)

def down (b : Schedule) (x : Base) : Base :=
  if x.2 = 0 then (back x.1, height b (back x.1) - 1) else (x.1, x.2-1)

/-- Wave heights by scale and position. `usable` counts edges on which earlier waves are still. -/
abbrev Waves := ℕ → ℕ → ℕ

def increment (g : Waves) (j t : ℕ) : ℤ :=
  (g j ((t+1) % period j) : ℤ) - g j (t % period j)

def usable (g : Waves) (j start stop : ℕ) : ℕ :=
  ((Finset.Ico start stop).filter fun t =>
    ∀ r ∈ Finset.Ico 1 j, increment g r t = 0).card

/-- On either half of the cycle use the first available edges to ramp by
one unit at a time, stopping after the full amplitude has been traversed. -/
def Ramps (g : Waves) : Prop :=
  ∀ j, 1 ≤ j → ∀ t < period j, g j t =
    if t < period j / 2 then 2 ^ (j-1) - usable g j 0 t
    else min (2 ^ (j-1)) (usable g j (period j / 2) t)

def jump (g : Waves) (s : Residues) : ℤ :=
  ∑' j : ℕ, if j = 0 then 0 else increment g j (s j)

def clock (b : Schedule) (g : Waves) (x : Base) : ℤ :=
  if x.2 + 1 = height b x.1 then jump g x.1 else 0

def T (b : Schedule) (g : Waves) (p : State) : State :=
  (up b p.1, fun j => p.2 (j + clock b g p.1))

def Tback (b : Schedule) (g : Waves) (p : State) : State :=
  (down b p.1, fun j => p.2 (j - clock b g (down b p.1)))

def law (b : Schedule) (σ : Measure Residues) : Measure State :=
  let raw := (σ.prod Measure.count).restrict {x : Base | x.2 < height b x.1}
  ((raw Set.univ)⁻¹ • raw).prod (Walks.fair ℤ)

def Model (σ : Measure Residues) (b : Schedule) (g : Waves) : Prop :=
  Odometer σ ∧ Interleaved b ∧ Ramps g

/- Auxiliary tower predicate. It is neither a premise nor a separate comparison target. -/
def Construction : Prop :=
  (∃ σ b g, Model σ b g) ∧ ∀ σ b g, Model σ b g →
    let μ := law b σ
    IsProbabilityMeasure μ ∧ MeasurePreserving (T b g) μ μ ∧
    MeasurePreserving (Tback b g) μ μ ∧
    (∀ᵐ p ∂μ, Tback b g (T b g p) = p ∧ T b g (Tback b g p) = p) ∧
    Ergodic (Prod.map (T b g) (T b g)) (μ.prod μ)

def flip (p : State) : State := (p.1, fun j => !(p.2 j))

def OddSign (μ : Measure State) (F : State → Bool) : Prop :=
  Measurable F ∧ ∀ᵐ p ∂μ, F (flip p) = !(F p)

def name (b : Schedule) (g : Waves) (F : State → Bool) (x : State) : Word :=
  fun j => if 0 ≤ j then F ((T b g)^[j.toNat] x) else F ((Tback b g)^[(-j).toNat] x)

def UniformGeneric (a : Word) (ν : Law) : Prop :=
  ∀ l : ℕ, ∀ u : Fin l → Bool, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N in atTop, ∀ h : ℤ, |Walks.mean (fun n =>
      if (fun i : Fin l => a (h+n+i.val)) = u then 1 else 0) N -
        Walks.patternProb ν u| < ε

def PolyMean (a : Word) (h : ℤ) (P : Polynomial ℝ) (N : ℕ) : ℂ :=
  Walks.complexMean (fun n => (sign (a (h+n)) : ℂ) * Walks.phase P n) N

def UniformPoly (A : Set Word) : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    ∀ a ∈ A, ∀ h : ℤ, ∀ P : Polynomial ℝ, P.natDegree ≤ d → ‖PolyMean a h P N‖ < ε

def MatchConstruction (extraConclusion : Law → Word → Prop) : Prop :=
  ∀ σ b g, Model σ b g → ∀ F₀, OddSign (law b σ) F₀ → ∀ ε : ℝ, 0 < ε →
    ∃ F, OddSign (law b σ) F ∧ (law b σ).real {p | F p ≠ F₀ p} < ε ∧
    ∃ ν : Law, (ν : Measure Word) = (law b σ).map (name b g F) ∧
      Stationary ν ∧ Minimal ν ∧ UniqueInvariant ν ∧
      ∃ w ∈ exceptional ν, UniformGeneric w ν ∧ UniformPoly {w} ∧ extraConclusion ν w

def TimeLimits : Prop := MatchConstruction UniversalSet

end StationaryWords.Shift

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

def observation (z : Word) : ℝ := sign (z 0)

def selfAverage (a z : Word) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, observation (S^[n] a) * observation (S^[n] z)
end StationaryWords.Shift

namespace StationaryWords.Walks
open Set MeasureTheory Filter Topology
universe u v

theorem generic_entropy : claimGenericEntropy := by sorry

end StationaryWords.Walks

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

theorem atomic : Atomic := by sorry

theorem time_limits : TimeLimits := by sorry

theorem support_ergodic : SupportErgodic := by sorry

theorem all_points_and_paths :
    ∃ ν : Law, Stationary ν ∧ Minimal ν ∧ UniqueInvariant ν ∧ WeakMixing ν ∧
      Walks.HasEntropy ν 0 ∧ UniformPoly (K ν) ∧
      Continuous observation ∧ TransitiveSquare ν ∧
      ∃ E : Set Word, E.Nonempty ∧ E ⊆ K ν ∧ closure E = K ν ∧ IsGδ E ∧
        (ν : Measure Word) E = 0 ∧
        ∀ a ∈ E, AllJoinings ν a ∧ AllTimeLimits ν a ∧
          ∀ᵐ z ∂(ν : Measure Word), z ∈ K ν ∧ Matches a z ∧
            ¬ ∃ c : ℝ, Tendsto (selfAverage a z) atTop (𝓝 c) := by sorry

end StationaryWords.Shift
