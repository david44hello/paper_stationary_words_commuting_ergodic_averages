-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
public import StationaryWords.Walks
@[expose] public section

noncomputable section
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

def Construction : Prop :=
  (∃ σ b g, Model σ b g) ∧ ∀ σ b g, Model σ b g →
    let μ := law b σ
    IsProbabilityMeasure μ ∧ MeasurePreserving (T b g) μ μ ∧
    MeasurePreserving (Tback b g) μ μ ∧
    (∀ᵐ p ∂μ, Tback b g (T b g p) = p ∧ T b g (Tback b g p) = p) ∧
    Ergodic (Prod.map (T b g) (T b g)) (μ.prod μ)

/-- Lemma 5.1, simultaneously over all intervals within the indicated window. -/
def Tracking : Prop :=
  ∀ σ b g, Model σ b g → ∀ (d : ℕ) (F : State → Fin d), Measurable F →
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ A : Set State, (∀ᵐ p ∂law b σ, p ∈ A) →
    ∀ᶠ i in atTop, let j := b.l i
    ∃ D : Finset State, (↑D : Set State) ⊆ A ∧ D.card ≤ 2 ^ (4 * 2 ^ j) ∧
      ∃ E : Set State, MeasurableSet E ∧ 1 - δ ≤ (law b σ).real E ∧
        ∀ x ∈ E, ∃ z ∈ D, ∀ L M : ℕ, period j ^ 2 ≤ L → 2*L ≤ M → M ^ 2 ≤ period (j+1) →
          (((Finset.Icc L M).filter fun n =>
            F ((T b g)^[n] x) ≠ F ((T b g)^[n] z)).card : ℝ) ≤ δ * (M-L+1 : ℕ)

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

def TypicalProducts (μ : Measure State) (U : State → State) (F : State → Bool) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (η : Measure Y) [IsProbabilityMeasure η]
    (k : ℕ) (R : Fin k → Y ≃ᵐ Y) (f : Fin k → Y → ℂ),
    (∀ i, MeasurePreserving (R i) η η) →
    (∀ i j, Function.Commute (R i) (R j)) →
    (∀ i, Measurable (f i) ∧ ∃ C, ∀ y, ‖f i y‖ ≤ C) →
    ∀ᵐ p ∂μ.prod η, Tendsto (Walks.complexMean fun n =>
      (sign (F (U^[n] p.1)) : ℂ) * ∏ i, f i ((R i)^[n] p.2)) atTop (𝓝 0)

/-- Theorem 5.2. -/
def OddTests : Prop :=
  ∀ σ b g, Model σ b g → ∀ F, OddSign (law b σ) F →
    TypicalProducts (law b σ) (T b g) F ∧
    ∃ ν : Law, (ν : Measure Word) = (law b σ).map (name b g F) ∧
      Stationary ν ∧ WeakMixing ν ∧ Walks.HasEntropy ν 0 ∧
      (∀ a, Walks.Generic a ν → Walks.PolyCancellation a) ∧
      (∀ a, UniformGeneric a ν → UniformPoly {a}) ∧ (UniqueInvariant ν → UniformPoly (K ν))

/-- The common approximation conclusion of Theorems 5.3 and 5.5. -/
def MatchConstruction (extraConclusion : Law → Word → Prop) : Prop :=
  ∀ σ b g, Model σ b g → ∀ F₀, OddSign (law b σ) F₀ → ∀ ε : ℝ, 0 < ε →
    ∃ F, OddSign (law b σ) F ∧ (law b σ).real {p | F p ≠ F₀ p} < ε ∧
    ∃ ν : Law, (ν : Measure Word) = (law b σ).map (name b g F) ∧
      Stationary ν ∧ Minimal ν ∧ UniqueInvariant ν ∧
      ∃ w ∈ exceptional ν, UniformGeneric w ν ∧ UniformPoly {w} ∧ extraConclusion ν w

def SupportMatch : Prop := MatchConstruction (fun _ _ => True)
def SupportAll : Prop := MatchConstruction (fun ν w => ∃ E : Set Word, w ∈ E ∧
  E ⊆ exceptional ν ∧ closure E = K ν ∧ IsGδ E ∧ (ν : Measure Word) E = 0 ∧
  ∀ a ∈ E, AllJoinings ν a)
def TimeLimits : Prop := MatchConstruction UniversalSet

end StationaryWords.Shift
