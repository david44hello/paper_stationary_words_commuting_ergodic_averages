-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
namespace StationaryWords.Walks

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ## Two-sided processes and one-sided observations

The letter true reads +1. Deterministic words have an unused entry at zero.
All averages start at 1 and all partial sums of increments start at time 0.
-/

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

theorem fair_marginal {I : Type*} (i : I) :
    (fair I).map (fun d => d i) = uniformOn Set.univ :=
  Measure.infinitePi_map_eval (fun _ : I => uniformOn (Set.univ : Set Bool)) i

def position {G : Type*} [AddCommGroup G] (c : Increments G) (n : ℕ) : G :=
  ∑ j ∈ Finset.range n, c (j : ℤ)

def positionZ {G : Type*} [AddCommGroup G] (c : Increments G) : ℤ → G
  | .ofNat n => position c n
  | .negSucc n => -(∑ j ∈ Finset.range (n+1), c (Int.negSucc j))

@[simp] theorem position_zero {G : Type*} [AddCommGroup G] (c : Increments G) :
    position c 0 = 0 := by simp [position]

theorem position_succ {G : Type*} [AddCommGroup G] (c : Increments G) (n : ℕ) :
    position c (n+1) = position c n + c n := by
  simp [position, Finset.sum_range_succ]

def readScenery (x : Increments ℤ × (ℤ → Bool)) : Name :=
  fun t => x.2 (positionZ x.1 t)

theorem measurable_readScenery : Measurable readScenery := by
  have he : Measurable (fun p : (ℤ → Bool) × ℤ => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  apply Measurable.of_eval
  intro t
  have hp : Measurable (fun c : Increments ℤ => positionZ c t) := by
    cases t <;> simp only [positionZ, position] <;> fun_prop
  exact he.comp (measurable_snd.prodMk (hp.comp measurable_fst))

def sceneryLaw (μ : WalkLaw) : Law :=
  (μ.prod (fair ℤ)).map readScenery

instance scenery_probability (μ : WalkLaw) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sceneryLaw μ) := by
  unfold sceneryLaw
  infer_instance

/-! ## Lemma criticalpath -/

open scoped Classical in
def visits {G : Type*} [AddCommGroup G] (c : Increments G) (a : G) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n => position c n = a).card

def scaledVisits (c : Increments ℤ) (a : ℤ) (N : ℕ) : ℝ :=
  visits c a N * Real.log (Real.log N) / N

/-- Extended real upper limits retain the finiteness assertion. The supremum
is a maximum since only finitely many sites have nonzero counts. -/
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

/-- Lemma criticalpath, including the uniformity over all scenery tables. -/
def claimCriticalPath : Prop := ∃ μ, CriticalPath 2 μ

/-! ## Patterns, correlations and Theorem criticalweight -/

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

/-- The uniform inequality is equivalent to convergence of the supremum. -/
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

/-! ## Entropy and simultaneous residue profiles -/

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

theorem halfEntropy_spec {h : ℝ} (hh : h ∈ entropyRange) :
    halfEntropyInverse h ∈ Set.Icc (0 : ℝ) 2⁻¹ ∧ Real.binEntropy (halfEntropyInverse h) = h := by
  rw [halfEntropyInverse, dite_eq_left hh]
  exact (halfEntropy_exists hh).choose_spec

theorem rho_of_binEntropy {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2⁻¹) :
    rho (Real.binEntropy x) = 1 - 2*x := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by norm_num
  have h1 : (2 : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 2⁻¹ := by norm_num
  have hr : Real.binEntropy x ∈ entropyRange := by
    constructor
    · simpa using Real.binEntropy_strictMonoOn.monotoneOn h0 hx hx.1
    · simpa using Real.binEntropy_strictMonoOn.monotoneOn hx h1 hx.2
  obtain ⟨hm, he⟩ := halfEntropy_spec hr
  rw [rho, Real.binEntropy_strictMonoOn.injOn hm hx he]

@[simp] theorem rho_zero : rho 0 = 1 := by
  simpa using rho_of_binEntropy (x := 0) (by norm_num)

@[simp] theorem rho_log_two : rho (Real.log 2) = 0 := by
  simpa using rho_of_binEntropy (x := 2⁻¹) (by norm_num)

def Stationary (ν : Law) : Prop := IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν

def GenericAt (a : Word) (σ : Law) (h : ℝ) : Prop :=
  Stationary σ ∧ Generic a σ ∧ HasEntropy σ h

/-- The denominator is N, even on one arithmetic progression. -/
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

def profile (q : ℕ) (a : Word) (z : Name) (N : ℕ) : Fin q → ℝ :=
  fun i => q * progression q (i.val+1) a z N

/-- One strictly increasing sequence of lengths works for the whole vector. -/
def IsLimitProfile {q : ℕ} (a : Word) (z : Name) (u : Fin q → ℝ) : Prop :=
  ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun j => profile q a z (s j)) atTop (𝓝 u)

def Admissible {q : ℕ} (h : ℝ) (u : Fin q → ℝ) : Prop :=
  (∀ i, u i ∈ Set.Icc (-1) 1) ∧
  q * h ≤ ∑ i, Real.binEntropy ((1 - u i) / 2)

def Attainment (ν : Law) (q : ℕ) : Prop :=
  ∀ h ∈ entropyRange, ∀ u : Fin q → ℝ, Admissible h u →
    ∃ (a : Word) (σ : Law), GenericAt a σ h ∧ Ergodic shift σ ∧ PolyCancellation a ∧
      ∀ᵐ z ∂ν, IsLimitProfile a z u ∧ IsLimitProfile a z (-u)

def ProfileBound (ν : Law) : Prop :=
  ∀ᵐ z ∂ν, ∀ q : ℕ, 1 ≤ q → ∀ h ∈ entropyRange, ∀ (a : Word) (σ : Law),
    GenericAt a σ h → ∀ u : Fin q → ℝ, IsLimitProfile a z u → Admissible h u

def ResidueProfile (ν : Law) : Prop :=
  ProfileBound ν ∧ ∀ q : ℕ, 1 ≤ q → Odd q → Attainment ν q

def claimResidueProfile : Prop :=
  ∃ μ, CriticalPath 2 μ ∧ CriticalWeight (sceneryLaw μ) ∧
    GenericEntropy (sceneryLaw μ) ∧ ResidueProfile (sceneryLaw μ)

/-- The variant following the theorem uses a different walk for a prescribed
modulus. The prime may be any prime coprime to that modulus. -/
def claimAdaptedPeriods : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ p : ℕ, p.Prime → p.Coprime q →
    ∃ μ, CriticalPath p μ ∧ CriticalWeight (sceneryLaw μ) ∧
      GenericEntropy (sceneryLaw μ) ∧ ProfileBound (sceneryLaw μ) ∧ Attainment (sceneryLaw μ) q

/-! ## Commuting systems and Theorem weightdistance -/

universe u v

def Commuting {X : Type*} [MeasurableSpace X] {k : ℕ} (m : Measure X)
    (S : Fin k → X ≃ᵐ X) : Prop :=
  (∀ i, MeasurePreserving (S i) m m) ∧
  ∀ i j, Function.Commute (S i) (S j)

def BoundedInputs {X : Type*} [MeasurableSpace X] {k : ℕ} (m : Measure X)
    (f : Fin k → X → ℂ) : Prop :=
  ∀ i, Measurable (f i) ∧ ∃ C : ℝ, ∀ᵐ x ∂m, ‖f i x‖ ≤ C

def trajectory {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ) (x : X) (n : ℕ) : ℂ :=
  ∏ i, f i ((S i)^[n] x)

def BoundedWord (b : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ n, 1 ≤ n → ‖b n‖ ≤ C

/-- The class G uses a separate conull set for each fixed b.
The limit is allowed to depend on the scenery sample. -/
def Good (ν : Law) (b : ℕ → ℂ) : Prop :=
  BoundedWord b ∧ ∀ᵐ z ∂ν, ∃ L : ℂ, Tendsto (tested b z) atTop (𝓝 L)

def dOne (a b : ℕ → ℂ) : ℝ :=
  limsup (mean fun n => ‖a n - b n‖) atTop

def dPower (p : ℝ) (a b : ℕ → ℂ) : ℝ :=
  limsup (fun N => (mean (fun n => ‖a n - b n‖ ^ p) N) ^ (1 / p)) atTop

def dSup (a b : ℕ → ℂ) : ℝ := ⨆ n : ℕ, ‖a (n+1) - b (n+1)‖

def PhaseSum (b : ℕ → ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (P : Fin m → Polynomial ℝ),
    ∀ n, 1 ≤ n → b n = ∑ i, c i * phase (P i) n

def TrajectoriesSatisfy (Q : (ℕ → ℂ) → Prop) : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (m : Measure X), IsProbabilityMeasure m →
    ∀ (k : ℕ) (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ),
      Commuting m S → BoundedInputs m f → ∀ᵐ x ∂m, Q (trajectory S f x)

def GoodClass (ν : Law) : Prop :=
  TrajectoriesSatisfy.{u} (Good ν) ∧
  (∀ P, Good ν (phase P)) ∧ (∀ b, PhaseSum b → Good ν b) ∧
  ∀ b, BoundedWord b → ∀ bs : ℕ → ℕ → ℂ, (∀ j, PhaseSum (bs j)) →
    Tendsto (fun j => dOne b (bs j)) atTop (𝓝 0) → Good ν b

def Separated (a : Word) (h : ℝ) (b : ℕ → ℂ) : Prop :=
  rho h ≤ dOne (complexWord a) b ∧ rho h ≤ dSup (complexWord a) b ∧
  ∀ p : ℝ, 1 ≤ p → rho h ≤ dPower p (complexWord a) b

/-- The two minimizers may differ. One bounded real sequence attains all
the power distances and the supremum distance simultaneously. -/
def DistanceWord (ν : Law) (h : ℝ) (a : Word) (σ : Law) : Prop :=
  ExtremeWord ν h a σ ∧
  (∀ b, Good ν b → Separated a h b) ∧
  (∃ w : Word, Generic w (fair ℤ) ∧ Good ν (complexWord w) ∧
    dOne (complexWord a) (complexWord w) = rho h) ∧
  (∃ b : ℕ → ℝ,
    let c : ℕ → ℂ := fun n => b n
    Good ν c ∧ dSup (complexWord a) c = rho h ∧
      ∀ p : ℝ, 1 ≤ p → dPower p (complexWord a) c = rho h) ∧
  (h < Real.log 2 → TrajectoriesSatisfy.{u} (Separated a h)) ∧
  (∀ᵐ z ∂σ, Good ν (complexWord (forward z)))

def WeightDistance (ν : Law) : Prop :=
  GoodClass.{u} ν ∧ ∀ h ∈ entropyRange, ∃ a σ, DistanceWord.{u} ν h a σ

def claimWeightDistance : Prop :=
  ∃ μ, CriticalPath 2 μ ∧ CriticalWeight (sceneryLaw μ) ∧
    GenericEntropy (sceneryLaw μ) ∧ WeightDistance.{u} (sceneryLaw μ)

/-! ## Theorem jumpreturns, general group part -/

/-- Specifying the action law on maps also specifies the inverse V(-g). -/
def PreservingAction {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (m : Measure X) (V : G → X → X) : Prop :=
  V 0 = id ∧ (∀ g h, V (g+h) = V g ∘ V h) ∧
  ∀ g, MeasurePreserving (V g) m m

def UnitInputs {X : Type*} [MeasurableSpace X] {k : ℕ} (m : Measure X)
    (f : Fin k → X → ℝ) : Prop :=
  ∀ i, Measurable (f i) ∧ ∀ᵐ x ∂m, |f i x| ≤ 1

def ThirdLog {G : Type*} [AddCommGroup G] (c : Increments G) : Prop :=
  Tendsto (fun N : ℕ => (visits c 0 N : ℝ) * Real.log (Real.log (Real.log N)) / N)
    atTop (𝓝 0)

def jumpAverage {G X : Type*} [AddCommGroup G] [MeasurableSpace X] {k : ℕ}
    (V : G → X → X) (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (q r : ℕ) (c : Increments G) (z : X) (D : G → Bool) : ℕ → ℝ :=
  mean fun n =>
    if n % q = r % q then
      sign (D (position c n)) * ∏ i, f i ((T i)^[n] (V (position c n) z))
    else 0

def JumpGroup : Prop :=
  ∀ (G : Type v) [AddCommGroup G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (μ : Measure (Increments G)),
    IsProbabilityMeasure μ → MeasurePreserving shift μ μ → (∀ᵐ c ∂μ, ThirdLog c) →
    ∀ (X : Type u) [MeasurableSpace X] (m : Measure X), IsProbabilityMeasure m →
      ∀ (V : G → X → X) (k : ℕ), 3 ≤ k →
        ∀ (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ),
          PreservingAction m V → Commuting m T → (∀ i g, Function.Commute (T i) (V g)) →
          UnitInputs m f → ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ,
          ∀ᵐ x ∂μ.prod (m.prod (fair G)),
            Tendsto (jumpAverage V T f q r x.1 x.2.1 x.2.2) atTop (𝓝 0)

/-! ## The external sign construction in both applications

GoelFlat, Theorem 4.1, version 3. We use representatives of the cosets
as indices of iid arrays. Unused indices do not affect the pushforward.
Slot a in Fin k represents the printed slot a.val + 1.
-/

abbrev Lattice (k : ℕ) := Fin k → ℤ
abbrev Field (k : ℕ) := Lattice k → Bool

def axis {k : ℕ} (i : Fin k) : Lattice k := fun j => if j = i then 1 else 0

def layer {k : ℕ} (t : Lattice k) : ℤ := ∑ i, t i

def colorOffset {k : ℕ} (t : Lattice k) : ℤ :=
  ∑ i, ((i.val : ℤ) + 1) * t i

def slot {k q : ℕ} (hk : 0 < k) (c : Fin q) (t : Lattice k) : Fin k :=
  let p := (((c.val : ℤ) + colorOffset t - 1) % (q : ℤ)).toNat
  if p < q / k * k then ⟨p % k, Nat.mod_lt _ hk⟩ else ⟨k-1, by omega⟩

def axialKey {k : ℕ} (a : Fin k) (t : Lattice k) : Fin k × Lattice k :=
  (a, Function.update t a 0)

/-- For distinct indices and positive q, sort the pair, reduce the lower-index
coordinate modulo q and preserve the sum of the two coordinates. -/
def pairKey {k : ℕ} (q : ℕ) (a b : Fin k) (t : Lattice k) :
    Fin k × Fin k × Lattice k :=
  let i := min a b
  let j := max a b
  let r := t i % (q : ℤ)
  (i, j, Function.update (Function.update t i r) j (t i + t j - r))

abbrev Noise (k q : ℕ) :=
  (ℤ → Fin q) × (Fin k × Lattice k → Bool) × (Fin k × Fin k × Lattice k → Bool) ×
  (ℤ × ℤ → unitInterval) × (ℤ → Bool) × Field k

def selectionProb (h₀ : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (1 - h₀ / Real.log 2)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

def noiseLaw (k q : ℕ) (h₀ : ℝ) : Measure (Noise k q) :=
  (Measure.infinitePi (fun _ : ℤ => uniformOn (Set.univ : Set (Fin q)))).prod
    ((fair (Fin k × Lattice k)).prod
      ((fair (Fin k × Fin k × Lattice k)).prod
        ((Measure.infinitePi (fun _ : ℤ × ℤ => (volume : Measure unitInterval))).prod
          ((Measure.infinitePi (fun _ : ℤ =>
            bernoulliMeasure true false (selectionProb h₀))).prod (fair (Lattice k))))))

instance noise_probability (k q : ℕ) [NeZero q] (h₀ : ℝ) :
    IsProbabilityMeasure (noiseLaw k q h₀) := by
  unfold noiseLaw
  infer_instance

def mask {k q : ℕ} (ω : Noise k q) (a : Fin k) (t : Lattice k) : ℝ :=
  sign (ω.2.1 (axialKey a t)) *
    ∏ b ∈ Finset.univ.erase a, sign (ω.2.2.1 (pairKey q a b (t - axis a)))

/-- When T is a lattice action, the translated reading implements
g_a(T^t z) with g_a = f_a composed with the (r-1)-st iterate of T_a. -/
def flatField {k q : ℕ} {X : Type*} (hk : 0 < k) (r : ℕ)
    (T : Lattice k → X → X) (f : Fin k → X → ℝ) (x : X × Noise k q) : Field k :=
  fun t =>
    let ω := x.2
    let a := slot hk (ω.1 (layer t)) t
    let g := f a (T ((r-1) • axis a) (T t x.1))
    let U := (ω.2.2.2.1 (layer t, colorOffset t) : ℝ)
    if ω.2.2.2.2.1 (layer t) then
      if U ≤ (1 + g)/2 then (if 0 < mask ω a t then true else false)
      else (if mask ω a t < 0 then true else false)
    else ω.2.2.2.2.2 t

def flatLaw {k : ℕ} {X : Type*} [MeasurableSpace X] (hk : 0 < k) (q r : ℕ)
    (h₀ : ℝ) (m : Measure X) (T : Lattice k → X → X) (f : Fin k → X → ℝ) :
    Measure (Field k) :=
  (m.prod (noiseLaw k q h₀)).map (flatField hk r T f)

def onePointLaw {k : ℕ} (hk : 0 < k) (q : ℕ) (h₀ : ℝ) : Measure (Field k) :=
  flatLaw hk q 1 h₀ (Measure.dirac ()) (fun _ => id) (fun _ _ => 1)

def corner {k : ℕ} (y : Field k) (u : Lattice k) (n : ℕ) : ℝ :=
  ∏ i : Fin k, sign (y (u + n • axis i))

/-- This conclusion uses only the explicit construction. It also covers
bases with positive spatial entropy, since no entropy conclusion is required. -/
def JumpCorners : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k) (q : ℕ), k ≤ q → ∀ r ∈ Finset.Icc 1 q,
    ∀ h₀ ∈ Set.Ico (0 : ℝ) (Real.log 2),
    ∀ (X : Type u) [MeasurableSpace X] (m : Measure X), IsProbabilityMeasure m →
      ∀ (T : Lattice k → X → X) (f : Fin k → X → ℝ),
        PreservingAction m T → UnitInputs m f →
        ∀ μ : Measure (Increments (Lattice k)), IsProbabilityMeasure μ →
          MeasurePreserving shift μ μ → (∀ᵐ c ∂μ, (∀ i, layer (c i) = 0) ∧ ThirdLog c) →
          ∀ᵐ x ∂μ.prod (flatLaw (by omega : 0 < k) q r h₀ m T f),
            Tendsto (mean fun n => corner x.2 (position x.1 n) n) atTop (𝓝 0)

/-- Both assertions of Theorem jumpreturns. -/
def claimJumpReturns : Prop := JumpGroup.{v,u} ∧ JumpCorners.{u}

/-! ## Theorem applythreshold -/

def translate {k : ℕ} (u : Lattice k) (y : Field k) : Field k := fun t => y (t + u)

def FreeErgodicField {k : ℕ} (ν : Measure (Field k)) : Prop :=
  IsProbabilityMeasure ν ∧
  (∀ t, MeasurePreserving (translate t) ν ν) ∧
  (∀ᵐ y ∂ν, ∀ t, translate t y = y → t = 0) ∧
  ∀ E : Set (Field k), MeasurableSet E →
    (∀ t, translate t ⁻¹' E =ᵐ[ν] E) → ν E = 0 ∨ ν E = 1

abbrev Cube (k R : ℕ) := Fin k → Fin (2*R+1)

def cubeReading {k : ℕ} (R : ℕ) (y : Field k) (s : Cube k R) : Bool :=
  y (fun i => ((s i).val : ℤ) - R)

def cubeEntropy {k : ℕ} (ν : Measure (Field k)) (R : ℕ) : ℝ :=
  ∑ w : Cube k R → Bool, Real.negMulLog (ν.real {y | cubeReading R y = w})

def SiteEntropy {k : ℕ} (ν : Measure (Field k)) (h₀ : ℝ) : Prop :=
  Tendsto (fun R : ℕ => cubeEntropy ν R / (2*(R : ℝ)+1)^k) atTop (𝓝 h₀)

def direction {k : ℕ} (hk : 3 ≤ k) : Lattice k :=
  axis ⟨1, by omega⟩ - axis ⟨0, by omega⟩

def amplitude (k q : ℕ) (h₀ : ℝ) : ℝ :=
  (1 - h₀ / Real.log 2) * ((q / k : ℕ) : ℝ) / q

abbrev Start (k : ℕ) := Increments ℤ × Field k

def repeated {k : ℕ} (hk : 3 ≤ k) (x : Start k) (n : ℕ) : ℝ :=
  corner x.2 (position x.1 n • direction hk) n

def weighted {k : ℕ} (hk : 3 ≤ k) (a : Word) (x : Start k) : ℕ → ℝ :=
  mean fun n => sign (a n) * repeated hk x n

def move {k : ℕ} (hk : 3 ≤ k) (i : Fin k) (x : Start k) : Start k :=
  (shift x.1, translate (axis i + x.1 0 • direction hk) x.2)

def observation {k : ℕ} (x : Start k) : ℝ := sign (x.2 0)

/-- A common start, one observation, and explicitly specified maps. -/
def RepeatedObservation {k : ℕ} (hk : 3 ≤ k) (m : Measure (Start k)) : Prop :=
  ∃ S : Fin k → Start k ≃ᵐ Start k, Commuting m S ∧
    (∀ i x, S i x = move hk i x) ∧
    ∀ x n, repeated hk x n = ∏ i : Fin k, observation ((S i)^[n] x)

def ThresholdProducts (μ : WalkLaw) (a : Word) (h : ℝ) : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k) (q : ℕ), k ≤ q → ∀ h₀ ∈ Set.Ico (0 : ℝ) (Real.log 2),
    let ν := onePointLaw (by omega : 0 < k) q h₀
    let m := μ.prod ν
    FreeErgodicField ν ∧ SiteEntropy ν h₀ ∧ RepeatedObservation hk m ∧
    (∀ᵐ x ∂m, Tendsto (mean (repeated hk x)) atTop (𝓝 0) ∧
      Extremes (weighted hk a x) (amplitude k q h₀ * rho h / q)) ∧
    Tendsto (fun N => ∫ x, (weighted hk a x N)^2 ∂m) atTop (𝓝 0)

/-- The choices of walk and word precede sampling. The same walk also
witnesses the residue-profile theorem, with the same scenery law. -/
def claimApplyThreshold : Prop :=
  ∃ μ, CriticalPath 2 μ ∧
    CriticalWeight (sceneryLaw μ) ∧ GenericEntropy (sceneryLaw μ) ∧
    ResidueProfile (sceneryLaw μ) ∧ WeightDistance.{u} (sceneryLaw μ) ∧
    ∀ h ∈ Set.Ico (0 : ℝ) (Real.log 2), ∃ a σ,
      DistanceWord.{u} (sceneryLaw μ) h a σ ∧ ThresholdProducts μ a h

/-! ## Checks on the distance definitions and a lower bound

The lower bound uses both extremes, so convergence alone suffices. It does
not require an auxiliary theorem identifying the almost sure limit. -/

@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

@[simp] theorem norm_complexWord (a : Word) (n : ℕ) : ‖complexWord a n‖ = 1 := by
  simp [complexWord]

theorem mean_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    mean (fun _ => c) N = c := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  simp [mean, Nat.card_Icc, mul_div_cancel_left₀ _ hn]

theorem mean_mono {v w : ℕ → ℝ} (h : ∀ n, 1 ≤ n → v n ≤ w n) (N : ℕ) :
    mean v N ≤ mean w N := by
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i hi => h i (Finset.mem_Icc.mp hi).1) (by positivity)

theorem abs_mean_le (v : ℕ → ℝ) (N : ℕ) :
    |mean v N| ≤ mean (fun n => |v n|) N := by
  rw [mean, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem correlation_bound (a : Word) (z : Name) {N : ℕ} (hN : 0 < N) :
    |correlation a z N| ≤ 1 := by
  apply (abs_mean_le _ _).trans
  simp only [abs_mul, abs_sign, one_mul, mean_const hN, le_refl]

theorem correlation_gap (a : Word) (b : ℕ → ℂ) (z : Name) (N : ℕ) :
    |correlation a z N - (tested b z N).re| ≤ mean (fun n => ‖complexWord a n - b n‖) N := by
  simp only [correlation, tested, complexMean, Complex.div_natCast_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mean,
    ← sub_div, ← Finset.sum_sub_distrib]
  rw [abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ?_)) (by positivity)
  intro n _
  rw [← sub_mul, abs_mul, abs_sign, mul_one]
  simpa [complexWord] using Complex.abs_re_le_norm (complexWord a n - b n)

/-- A concrete member of G at distance one from every sign word. -/
theorem zero_witness (ν : Law) (a : Word) :
    Good ν 0 ∧ dOne (complexWord a) 0 = 1 := by
  constructor
  · refine ⟨⟨0, by simp⟩, Eventually.of_forall fun z => ⟨0, ?_⟩⟩
    unfold tested complexMean
    simp
  · apply Tendsto.limsup_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [mean_const hN]

theorem dOne_lower {ν : Law} [IsProbabilityMeasure ν] {a : Word} {r : ℝ}
    (ha : ∀ᵐ z ∂ν, Extremes (correlation a z) r) {b : ℕ → ℂ} (hb : Good ν b) :
    r ≤ dOne (complexWord a) b := by
  obtain ⟨z, ⟨hhi, hlo⟩, L, hL⟩ := (ha.and hb.2).exists
  obtain ⟨C, hC⟩ := hb.1
  apply le_limsup_of_le
  · refine ⟨1+C, ?_⟩
    change ∀ᶠ N : ℕ in atTop, mean (fun n => ‖complexWord a n - b n‖) N ≤ 1+C
    filter_upwards [eventually_gt_atTop 0] with N hN
    calc
      _ ≤ mean (fun _ => 1+C) N := mean_mono (fun n hn =>
        (norm_sub_le _ _).trans (add_le_add (norm_complexWord a n).le (hC n hn))) N
      _ = _ := mean_const hN _
  intro B hB
  have hre : Tendsto (fun n => (tested b z n).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto _).comp hL
  have hh : ∀ᶠ n in atTop, |correlation a z n| ≤ 1 :=
    (eventually_gt_atTop 0).mono fun _ hn => correlation_bound a z hn
  have up : limsup (correlation a z) atTop ≤ L.re + B := by
    have ht := hre.add_const B
    rw [← ht.limsup_eq]
    refine limsup_le_limsup ?_
      (isCoboundedUnder_le_of_eventually_le _ (hh.mono fun _ h => (abs_le.mp h).1))
      ht.isBoundedUnder_le
    filter_upwards [hB] with n hn
    have h := (abs_le.mp ((correlation_gap a b z n).trans hn)).2
    linarith
  have lo : L.re - B ≤ liminf (correlation a z) atTop := by
    have ht := hre.sub_const B
    rw [← ht.liminf_eq]
    refine liminf_le_liminf ?_ ht.isBoundedUnder_ge
      (isCoboundedUnder_ge_of_eventually_le _ (hh.mono fun _ h => (abs_le.mp h).2))
    filter_upwards [hB] with n hn
    have h := (abs_le.mp ((correlation_gap a b z n).trans hn)).1
    linarith
  linarith

/-- At the full oscillation threshold, zero attains the minimum. -/
theorem full_oscillation_minimum {ν : Law} [IsProbabilityMeasure ν] {a : Word}
    (ha : ∀ᵐ z ∂ν, Extremes (correlation a z) 1) :
    IsLeast (dOne (complexWord a) '' {b | Good ν b}) 1 := by
  obtain ⟨hg, hd⟩ := zero_witness ν a
  refine ⟨⟨0, hg, hd⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact dOne_lower ha hb

/-! ## Checks on the field distribution -/

theorem selectionProb_val {h₀ : ℝ} (hh : h₀ ∈ entropyRange) :
    (selectionProb h₀ : ℝ) = 1 - h₀ / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := div_nonneg hh.1 hl.le
  have h2 := (div_le_one hl).mpr hh.2
  exact (max_eq_right (le_min zero_le_one (by linarith : 0 ≤ 1 - h₀ / Real.log 2))).trans
    (min_eq_right (by linarith))

theorem mask_abs {k q : ℕ} (ω : Noise k q) (a : Fin k) (t : Lattice k) :
    |mask ω a t| = 1 := by simp [mask, abs_mul, Finset.abs_prod]

theorem measurable_mask {k q : ℕ} (a : Fin k) (t : Lattice k) :
    Measurable (fun ω : Noise k q => mask ω a t) := by
  have hs : Measurable sign := measurable_of_countable _
  unfold mask
  fun_prop

theorem measurable_flatField {k q : ℕ} {X : Type*} [MeasurableSpace X] (hk : 0 < k)
    (r : ℕ) {T : Lattice k → X → X} {f : Fin k → X → ℝ}
    (hT : ∀ t, Measurable (T t)) (hf : ∀ a, Measurable (f a)) :
    Measurable (flatField (q := q) hk r T f) := by
  apply Measurable.of_eval
  intro t
  let g := fun (x : X × Noise k q) (a : Fin k) =>
    f a (T ((r-1) • axis a) (T t x.1))
  let read := fun p : (X × Noise k q) × Fin k =>
    if (p.1.2.2.2.2.1 (layer t, colorOffset t) : ℝ) ≤ (1 + g p.1 p.2) / 2 then
      (if 0 < mask p.1.2 p.2 t then true else false)
    else (if mask p.1.2 p.2 t < 0 then true else false)
  have hr : Measurable read := by
    apply measurable_from_prod_countable_left
    intro a
    have hm : Measurable (fun x : X × Noise k q => mask x.2 a t) :=
      (measurable_mask a t).comp measurable_snd
    have hg : Measurable (fun x => g x a) :=
      (hf a).comp ((hT _).comp ((hT t).comp measurable_fst))
    have hv : Measurable (fun x => (1 + g x a) / 2) :=
      (measurable_const.add hg).div_const 2
    exact Measurable.ite (measurableSet_le (by fun_prop) hv)
      (Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const)
      (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const)
  have ha : Measurable (fun x : X × Noise k q => slot hk (x.2.1 (layer t)) t) :=
    (measurable_of_countable (fun c : Fin q => slot hk c t)).comp
      (by fun_prop : Measurable fun x : X × Noise k q => x.2.1 (layer t))
  have hs : Measurable (fun x : X × Noise k q => x.2.2.2.2.2.1 (layer t)) := by fun_prop
  exact Measurable.ite (hs (measurableSet_singleton true))
    (hr.comp (measurable_id.prodMk ha)) (by fun_prop)

theorem pairKey_comm {k : ℕ} (q : ℕ) (a b : Fin k) (t : Lattice k) :
    pairKey q a b t = pairKey q b a t := by
  simp only [pairKey, min_comm a b, max_comm a b]

theorem axialKey_add {k : ℕ} (a : Fin k) (t : Lattice k) (n : ℤ) :
    axialKey a (t + n • axis a) = axialKey a t := by
  unfold axialKey
  congr 1
  funext j
  by_cases h : j = a <;> simp [h, axis]

/-- A nonconstant profile saturating the entropy inequality at positive entropy. -/
theorem three_residue_witness :
    Admissible (Real.log 2 / 3) ![1, 0, -1] ∧
    (∑ i : Fin 3, Real.binEntropy ((1 - (![1, 0, -1] : Fin 3 → ℝ) i) / 2)) = Real.log 2 := by
  have he : (∑ i : Fin 3, Real.binEntropy ((1 - (![1, 0, -1] : Fin 3 → ℝ) i) / 2)) =
      Real.log 2 := by
    rw [Fin.sum_univ_three]
    norm_num
    rw [one_div, Real.binEntropy_two_inv]
  refine ⟨⟨?_, ?_⟩, he⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [he]
    push_cast
    linarith

/-! ## Realization by commuting automorphisms -/

section Dynamics

variable {k : ℕ}

@[simp] theorem translate_zero (y : Field k) : translate 0 y = y := by
  funext t
  simp [translate]

theorem measurable_displace (j : ℤ) (f : ℤ → Lattice k) :
    Measurable (fun x : Start k => translate (f (x.1 j)) x.2) := by
  have he : Measurable (fun p : Field k × ℤ => translate (f p.2) p.1) :=
    measurable_from_prod_countable_left fun d =>
      Measurable.of_eval fun t => measurable_pi_apply (t + f d)
  exact he.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))

def undoMove (hk : 3 ≤ k) (i : Fin k) (x : Start k) : Start k :=
  (fun t => x.1 (-1 + t), translate (-(axis i + x.1 (-1) • direction hk)) x.2)

def moveEquiv (hk : 3 ≤ k) (i : Fin k) : Start k ≃ᵐ Start k where
  toFun := move hk i
  invFun := undoMove hk i
  left_inv := by
    intro x
    apply Prod.ext
    · funext t
      simp [undoMove, move, shift, SymbolicDynamics.FullShift.shift, ← add_assoc]
    · funext t
      simp [undoMove, move, shift, SymbolicDynamics.FullShift.shift, translate]
      apply congrArg x.2
      abel
  right_inv := by
    intro x
    apply Prod.ext
    · funext t
      simp [undoMove, move, shift, SymbolicDynamics.FullShift.shift, ← add_assoc]
    · funext t
      simp [undoMove, move, shift, translate]
      apply congrArg x.2
      abel
  measurable_toFun := by
    exact (Measurable.of_eval (fun t : ℤ =>
      (measurable_pi_apply (1 + t)).comp measurable_fst)).prodMk
      (measurable_displace 0 (fun d => axis i + d • direction hk))
  measurable_invFun := by
    exact (Measurable.of_eval (fun t : ℤ =>
      (measurable_pi_apply (-1 + t)).comp measurable_fst)).prodMk
      (measurable_displace (-1) (fun d => -(axis i + d • direction hk)))

theorem move_commute (hk : 3 ≤ k) (i j : Fin k) :
    Function.Commute (move hk i) (move hk j) := by
  intro x
  refine Prod.ext rfl ?_
  funext t
  simp only [move, translate]
  apply congrArg x.2
  abel

theorem move_iterate (hk : 3 ≤ k) (i : Fin k) (x : Start k) (n : ℕ) :
    (move hk i)^[n] x =
      ((fun t => x.1 ((n : ℤ) + t)), translate (position x.1 n • direction hk + n • axis i) x.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Prod.ext
    · funext t
      simp [move, shift, SymbolicDynamics.FullShift.shift, add_assoc]
    · funext t
      simp only [move, translate, position_succ, add_zero, add_smul, one_nsmul]
      apply congrArg x.2
      abel

/-- The whole commuting-realization clause uses only invariance of the
two marginal laws, with no mixing or return hypotheses. -/
theorem repeatedObservation_of_invariance (hk : 3 ≤ k)
    {μ : WalkLaw} [IsProbabilityMeasure μ] {ν : Measure (Field k)} [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving shift μ μ) (hν : ∀ t, MeasurePreserving (translate t) ν ν) :
    RepeatedObservation hk (μ.prod ν) := by
  refine ⟨moveEquiv hk, ⟨?_, move_commute hk⟩, fun _ _ => rfl, ?_⟩
  · intro i
    apply hμ.skew_product (g := fun c => translate (axis i + c 0 • direction hk))
      (measurable_displace 0 (fun d => axis i + d • direction hk))
    exact Eventually.of_forall fun c => (hν _).map_eq
  · intro x n
    change repeated hk x n = ∏ i, observation ((move hk i)^[n] x)
    simp [repeated, corner, observation, move_iterate, translate]

end Dynamics

/-! ## Comparison with every power mean and the supremum -/

theorem mean_le_power (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n)
    {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 ≤ p) :
    mean v N ≤ (mean (fun n => v n ^ p) N) ^ (1/p) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hw : ∑ _i ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ = 1 := by
    simp [Nat.card_Icc, hn]
  simpa only [mean, div_eq_inv_mul, Finset.mul_sum] using
    Real.arith_mean_le_rpow_mean (Finset.Icc 1 N) (fun _ => (N : ℝ)⁻¹) v
      (fun _ _ => by positivity) hw (fun i _ => hv i) hp

theorem distance_comparison {a b : ℕ → ℂ} (ha : BoundedWord a) (hb : BoundedWord b) :
    dOne a b ≤ dSup a b ∧ ∀ p : ℝ, 1 ≤ p → dOne a b ≤ dPower p a b := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  let v := fun n => ‖a n - b n‖
  have hv (n : ℕ) : 0 ≤ v n := norm_nonneg _
  have hu (n : ℕ) (hn : 1 ≤ n) : v n ≤ A + B :=
    (norm_sub_le _ _).trans (add_le_add (ha n hn) (hb n hn))
  have hc : atTop.IsCoboundedUnder (· ≤ ·) (mean v) :=
    isCoboundedUnder_le_of_le _ (x := 0) fun N =>
      div_nonneg (Finset.sum_nonneg fun i _ => hv i) (Nat.cast_nonneg _)
  constructor
  · have hba : BddAbove (Set.range fun n => v (n+1)) :=
      ⟨A + B, by rintro _ ⟨n, rfl⟩; exact hu _ (by omega)⟩
    apply limsup_le_of_le hc
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hmax : ∀ n, 1 ≤ n → v n ≤ dSup a b := by
      rintro (_ | n) hn
      · omega
      · exact le_ciSup hba n
    exact (mean_mono hmax N).trans_eq (mean_const hN _)
  · intro p hp
    refine limsup_le_limsup ?_ hc ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact mean_le_power v hv hN hp
    · refine ⟨((A+B)^p) ^ (1/p), ?_⟩
      change ∀ᶠ N : ℕ in atTop, (mean (fun n => v n ^ p) N) ^ (1/p) ≤ ((A+B)^p) ^ (1/p)
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hp0 : 0 ≤ p := by linarith
      have hpow (n : ℕ) (hn : 1 ≤ n) : v n ^ p ≤ (A+B) ^ p :=
        Real.rpow_le_rpow (hv n) (hu n hn) hp0
      exact Real.rpow_le_rpow
        (div_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hv i) _) (Nat.cast_nonneg _))
        ((mean_mono hpow N).trans_eq (mean_const hN _)) (by positivity)

/-- All three lower bounds for G, for an arbitrary law with the stated
extremal correlations. -/
theorem separated_of_extremes {ν : Law} [IsProbabilityMeasure ν] {a : Word} {h : ℝ}
    (ha : ∀ᵐ z ∂ν, Extremes (correlation a z) (rho h)) {b : ℕ → ℂ} (hb : Good ν b) :
    Separated a h b := by
  have hl := dOne_lower ha hb
  have hbd : BoundedWord (complexWord a) := ⟨1, by simp⟩
  obtain ⟨hs, hp⟩ := distance_comparison hbd hb.1
  exact ⟨hl, hl.trans hs, fun p h₁ => hl.trans (hp p h₁)⟩
