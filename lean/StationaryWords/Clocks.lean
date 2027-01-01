-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import Mathlib

@[expose] public section
noncomputable section
namespace StationaryWords.Clocks

/-! Section 8. Version 1.0, 2027-01-01. Clock models for entire aligned arrays. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal BoundedContinuousFunction

universe u

abbrev V (k : ℕ) := Fin k → ℤ
abbrev Other {k : ℕ} (j : Fin k) := {l : Fin k // l ≠ j}
abbrev LineIndex {k : ℕ} (j : Fin k) := Other j → ℤ
abbrev Field {k : ℕ} (j : Fin k) := LineIndex j → ℤ → ℂ
abbrev Fields (k : ℕ) := ∀ j : Fin k, Field j
abbrev Grid (k : ℕ) := V k → ℤ → ℂ
abbrev GridLaw (k : ℕ) := ProbabilityMeasure (Grid k)

variable {k : ℕ}

def total (h : V k) : ℤ := ∑ j, h j
def axis (j : Fin k) (n : ℤ) : V k := fun l => if l = j then n else 0
def dropAxis (j : Fin k) (h : V k) : LineIndex j := fun l => h l.val
def insertZero (j : Fin k) (v : LineIndex j) : V k :=
  fun l => if h : l = j then 0 else v ⟨l, h⟩

/-- The unique w with π_j w = v and s(w) = t. -/
def fill (j : Fin k) (v : LineIndex j) (t : ℤ) : V k :=
  insertZero j v + axis j (t - total (insertZero j v))

theorem dropAxis_fill (j : Fin k) (v : LineIndex j) (t : ℤ) : dropAxis j (fill j v t) = v := by
  funext l
  simp [fill, dropAxis, insertZero, axis, l.property]

theorem total_axis (j : Fin k) (n : ℤ) : total (axis j n) = n := by
  simp [total, axis]

theorem total_add (v w : V k) : total (v + w) = total v + total w := by
  simp [total, Finset.sum_add_distrib]

theorem total_fill (j : Fin k) (v : LineIndex j) (t : ℤ) : total (fill j v t) = t := by
  rw [fill, total_add, total_axis]
  ring

theorem fill_dropAxis (j : Fin k) (h : V k) (t : ℤ) :
    fill j (dropAxis j h) t = h + axis j (t - total h) := by
  have eh : insertZero j (dropAxis j h) + axis j (h j) = h := by
    funext l
    by_cases hl : l = j <;> simp [insertZero, dropAxis, axis, hl]
  have hs := congrArg total eh
  rw [total_add, total_axis] at hs
  funext l
  by_cases hl : l = j
  · subst l
    simp only [fill, Pi.add_apply, insertZero, dite_eq_left, axis, ite_true]
    omega
  · simp [fill, insertZero, dropAxis, axis, hl]

theorem fill_unique (j : Fin k) (h : V k) (v : LineIndex j) (t : ℤ)
    (ho : dropAxis j h = v) (ht : total h = t) : fill j v t = h := by
  subst v t
  rw [fill_dropAxis, sub_self]
  funext i
  simp [axis]

/-- Commuting invertible probability automorphisms encoded by the lattice action.
The action at -h is the measurable inverse of the action at h. -/
structure Action (k : ℕ) where
  Y : Type u
  space : MeasurableSpace Y
  μ : @Measure Y space
  prob : letI := space
         IsProbabilityMeasure μ
  T : V k → Y → Y
  zero : ∀ y, T 0 y = y
  add : ∀ v w y, T (v + w) y = T v (T w y)
  preserves : letI := space
              ∀ v, MeasurePreserving (T v) μ μ

attribute [instance] Action.space Action.prob

abbrev Observations (d : Action k) := Fin k → d.Y → ℂ

def Sign (a : ℂ) : Prop := a = 1 ∨ a = -1

def SignInputs (d : Action k) (g : Observations d) : Prop :=
  ∀ j, Measurable (g j) ∧ ∀ y, Sign (g j y)

def BoundedInputs (d : Action k) (g : Observations d) : Prop :=
  ∀ j, Measurable (g j) ∧ ∃ b : ℝ, ∀ y, ‖g j y‖ ≤ b

def slot (d : Action k) (g : Observations d) (y : d.Y) : Fields k :=
  fun j v t => g j (d.T (fill j v t) y)

def combine (f : Fields k) : Grid k := fun v t => ∏ j, f j (dropAxis j v) t

def aligned (d : Action k) (g : Observations d) (y : d.Y) : Grid k := combine (slot d g y)

def ordinary (d : Action k) (g : Observations d) (y : d.Y) (n : ℤ) : ℂ :=
  ∏ j, g j (d.T (axis j n) y)

theorem aligned_eq (d : Action k) (g : Observations d) (y : d.Y) (v : V k) (t : ℤ) :
    aligned d g y v t = ∏ j, g j (d.T (axis j (t - total v)) (d.T v y)) := by
  unfold aligned combine
  apply Finset.prod_congr rfl
  intro j _
  rw [← d.add, add_comm]
  simp [slot, fill_dropAxis]

theorem origin_eq (d : Action k) (g : Observations d) (y : d.Y) (t : ℤ) :
    aligned d g y 0 t = ordinary d g y t := by
  simp [aligned_eq, Action.zero, total, ordinary]

def mixed {j : Fin k} (f : Field j) : Field j :=
  fun v t => ∏ J : Finset (Other j), f (fun l => v l + if l ∈ J then 1 else 0) t

def shift (n : ℤ) (z : Grid k) : Grid k := fun v t => z v (t + n)

def avg (b : ℕ → ℂ) (N : ℕ) : ℂ := (∑ n ∈ Finset.range N, b (n + 1)) / N
def avgR (b : ℕ → ℝ) (N : ℕ) : ℝ := (∑ n ∈ Finset.range N, b (n + 1)) / N

def ScalarLimit (d : Action k) (g : Observations d) (y : d.Y) (a : ℂ) : Prop :=
  Tendsto (avg (fun n => ordinary d g y n)) atTop (𝓝 a)

def ScalarConvergence (d : Action k) (g : Observations d) : Prop :=
  ∀ᵐ y ∂d.μ, ∃ a, ScalarLimit d g y a

def Pointwise (r : ℕ) : Prop :=
  ∀ (d : Action.{u} r) (g : Observations d), BoundedInputs d g → ScalarConvergence d g

/-! The standard clock and its two-sided integer cocycle. -/

def Recurrent (C : Clock) : Prop := ∀ᵐ x ∂C.μ, C.Returns x
def Transient (C : Clock) : Prop := ∀ᵐ x ∂C.μ, C.FiniteVisits x

def SparseZero (C : Clock) : Prop :=
  ∀ᵐ x ∂C.μ, Tendsto (avgR (fun n => if C.site n x = 0 then 1 else 0)) atTop (𝓝 0)

/-! One independent fair sign at every site and spatial index, independently
for every direction in the model law. -/

def coin : Measure ℂ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)

instance coin_prob : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ENNReal.inv_two_add_inv_two]

def fairField (j : Fin k) : Measure (Field j) :=
  Measure.infinitePi (fun _ : LineIndex j => Measure.infinitePi (fun _ : ℤ => coin))

instance fairField_prob (j : Fin k) : IsProbabilityMeasure (fairField j) := by
  unfold fairField
  infer_instance

def fairFields (k : ℕ) : Measure (Fields k) := Measure.pi (fun j : Fin k => fairField j)

instance fairFields_prob (k : ℕ) : IsProbabilityMeasure (fairFields k) := by
  unfold fairFields
  infer_instance

/-- Equation clockmodel. -/
def model (k : ℕ) (C : Clock) (p : C.X × Fields k) : Grid k :=
  fun v t => ∏ j, p.2 j (dropAxis j v) (C.site t p.1)

def κ (k : ℕ) (C : Clock) : Measure (Grid k) := (C.μ.prod (fairFields k)).map (model k C)

/-- Equation clocklimit, tested against every bounded continuous function
on the space of full grids. The subsequence is chosen before the test. -/
def ClockLimit (d : Action k) (g : Observations d) (C : Clock) : Prop :=
  ∃ N : ℕ → ℕ, (∀ b, 0 < N b) ∧ Tendsto N atTop atTop ∧
    ∀ f : Grid k →ᵇ ℝ, Tendsto (fun b =>
      avgR (fun n => ∫ y, f (shift n (aligned d g y)) ∂d.μ) (N b)) atTop
        (𝓝 (∫ z, f z ∂κ k C))

/-! The extension and the masks. No joint independence across directions is
assumed in the extension. -/

structure Extension (d : Action.{u} k) where
  upstairs : Action.{u} k
  down : upstairs.Y → d.Y
  preserves : MeasurePreserving down upstairs.μ d.μ
  equivariant : ∀ᵐ z ∂upstairs.μ, ∀ h, down (upstairs.T h z) = d.T h (down z)

structure LiftData (d : Action.{u} k) (C : Clock) where
  e : Extension d
  x : e.upstairs.Y → C.X
  A : e.upstairs.Y → Fields k

namespace LiftData

variable {d : Action.{u} k} {C : Clock}

def masks (L : LiftData d C) (g : Observations d) (z : L.e.upstairs.Y) : Fields k :=
  fun j v t => slot d g (L.e.down z) j v t * L.A z j v (C.site t (L.x z))

def base (L : LiftData d C) (g : Observations d) (z : L.e.upstairs.Y) : C.X × Fields k :=
  (L.x z, L.masks g z)

/-- Equation maskrepeat is imposed on the product of masks. An individual
mask need not repeat at two visits to the same site. -/
def Repeats (L : LiftData d C) (g : Observations d) (z : L.e.upstairs.Y) : Prop :=
  ∀ (u : V k) (t t' : ℤ), C.site t (L.x z) = C.site t' (L.x z) →
    aligned d g (L.e.down z) u t = aligned d g (L.e.down z) u t' ∧
    combine (L.masks g z) u t = combine (L.masks g z) u t'

def Transforms (L : LiftData d C) (g : Observations d) (z : L.e.upstairs.Y) : Prop :=
  ∀ h : V k,
    L.x (L.e.upstairs.T h z) = C.U (total h) (L.x z) ∧
    (∀ j v a, L.A (L.e.upstairs.T h z) j v a =
      L.A z j (v + dropAxis j h) (a + C.site (total h) (L.x z))) ∧
    (∀ j v t, L.masks g (L.e.upstairs.T h z) j v t =
      L.masks g z j (v + dropAxis j h) (t + total h))

/-- The properties of one specific lift. No existence is postulated. -/
def IsLift (L : LiftData d C) (g : Observations d) : Prop :=
  MeasurePreserving L.x L.e.upstairs.μ C.μ ∧ Measurable L.A ∧ Measurable (L.masks g) ∧
  (∀ j, MeasurePreserving (fun z => L.A z j) L.e.upstairs.μ (fairField j) ∧
    IndepFun (fun z => L.A z j) L.x L.e.upstairs.μ) ∧
  ∀ᵐ z ∂L.e.upstairs.μ, L.Transforms g z ∧ L.Repeats g z ∧
    (∀ j v a, Sign (L.A z j v a)) ∧ (∀ j v t, mixed (L.masks g z j) v t = 1)

end LiftData

/-- Theorem clocklift. -/
def claimClocklift : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (d : Action.{u} k) (g : Observations d), SignInputs d g →
    ∀ C : Clock, ClockLimit d g C → ∃ L : LiftData d C, L.IsLift g

/-- Lemma maskind. The base variable contains the clock and all masks. -/
def claimMaskind : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (d : Action.{u} k) (g : Observations d), SignInputs d g →
    ∀ (C : Clock) (L : LiftData d C), L.IsLift g →
      ∀ i, IndepFun (fun z => L.A z i) (L.base g) L.e.upstairs.μ

/-- Lemma jointind. The fields are mutually independent and their entire
tuple is independent of the base. -/
def claimJointind : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (d : Action.{u} k) (g : Observations d), SignInputs d g →
    ∀ (C : Clock) (L : LiftData d C), L.IsLift g → Recurrent C →
      iIndepFun (fun i z => L.A z i) L.e.upstairs.μ ∧
      IndepFun L.A (L.base g) L.e.upstairs.μ

def ScalarZero (d : Action k) (g : Observations d) : Prop :=
  ∀ᵐ y ∂d.μ, ScalarLimit d g y 0

/-- Theorem clockrigid. Equality is before any time averaging. -/
def claimClockrigid : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (d : Action.{u} k) (g : Observations d), SignInputs d g →
    ∀ C : Clock, ClockLimit d g C → Recurrent C →
      d.μ.map (aligned d g) = κ k C ∧ ScalarConvergence d g ∧
      (SparseZero C → ScalarZero d g)

/-! The relative Pinsker factor in the transient lemma. Work on the pullback
of the joint standard factor to the extension. In particular, finite readings
of unrelated extra coordinates of the extension are excluded. -/

open scoped Classical in
def atomMass {Y : Type*} [m : MeasurableSpace Y] {R : Type} (μ : Measure Y)
    (B : MeasurableSpace Y) (p : Y → R) (a : R) : Y → ℝ :=
  letI := m
  μ[(fun y => if p y = a then (1 : ℝ) else 0) | B]

def conditionalEntropy {Y : Type*} [m : MeasurableSpace Y] {R : Type} [Fintype R]
    (μ : Measure Y) (B : MeasurableSpace Y) (p : Y → R) : ℝ :=
  letI := m
  ∫ y, -(∑ a : R, atomMass μ B p a y * Real.log (atomMass μ B p a y)) ∂μ

def nameOnCube (d : Action k) {r : ℕ} (p : d.Y → Fin r) (H : ℕ)
    (z : d.Y) (v : Fin k → Fin H) : Fin r :=
  p (d.T (fun i => (v i).val) z)

def RelativeZero (d : Action k) (B : MeasurableSpace d.Y) {r : ℕ} (p : d.Y → Fin r) : Prop :=
  letI := d.space
  Tendsto (fun H : ℕ => conditionalEntropy d.μ B (nameOnCube d p H) / (H : ℝ) ^ k)
    atTop (𝓝 0)

/-- The sigma algebra generated by the atoms of all finite readings on
the retained factor with zero relative entropy per lattice point. -/
@[instance_reducible] def pinsker (d : Action k) (B retained : MeasurableSpace d.Y) :
    MeasurableSpace d.Y :=
  MeasurableSpace.generateFrom {E | ∃ (r : ℕ) (p : d.Y → Fin r) (a : Fin r),
    Measurable[retained] p ∧ RelativeZero d B p ∧ E = {z | p z = a}}

namespace LiftData

variable {d : Action.{u} k} {C : Clock}

@[instance_reducible] def baseSigma (L : LiftData d C) (g : Observations d) :
    MeasurableSpace L.e.upstairs.Y :=
  MeasurableSpace.comap (L.base g) inferInstance

@[instance_reducible] def retainedSigma (L : LiftData d C) (g : Observations d) :
    MeasurableSpace L.e.upstairs.Y :=
  MeasurableSpace.comap (fun z => (L.base g z, L.A z, slot d g (L.e.down z))) inferInstance

@[instance_reducible] def relativePinsker (L : LiftData d C) (g : Observations d) :
    MeasurableSpace L.e.upstairs.Y :=
  pinsker L.e.upstairs (L.baseSigma g) (L.retainedSigma g)

open scoped Classical in
def reading (L : LiftData d C) (g : Observations d) (j : Fin k) {r : ℕ}
    (v : Fin r → LineIndex j) (t : Fin r → ℤ) (z : L.e.upstairs.Y) (l : Fin r) : Bool :=
  decide (slot d g (L.e.down z) j (v l) (t l) = 1)

end LiftData

/-- Lemma transient. Equality of conditional probabilities of all sign
patterns for each finite tuple. Bits record the positive symbol. -/
def claimTransient : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (d : Action.{u} k) (g : Observations d), SignInputs d g →
    ∀ (C : Clock) (L : LiftData d C), L.IsLift g → Transient C →
      ∀ (j : Fin k) (r : ℕ) (v : Fin r → LineIndex j) (t : Fin r → ℤ) (b : Fin r → Bool),
        atomMass L.e.upstairs.μ (L.relativePinsker g) (L.reading g j v t) b =ᵐ[L.e.upstairs.μ]
        atomMass L.e.upstairs.μ (L.baseSigma g) (L.reading g j v t) b

/-! Empirical laws and the ergodic decomposition. For positive N, Mathlib's
length parameter N-1 starts at the already shifted point. -/

def empirical (z : Grid k) (N : ℕ) : GridLaw k :=
  ⟨empiricalMeasure (shift 1) (shift 1 z) (N - 1), inferInstance⟩

def EmpiricalLimit (d : Action k) (g : Observations d) (η : d.Y → GridLaw k) : Prop :=
  Measurable η ∧ ∀ᵐ y ∂d.μ, Tendsto (empirical (aligned d g y)) atTop (𝓝 (η y))

/-- A probability on ergodic probabilities with the specified barycenter. -/
def ErgodicDecomposition (ν : Measure (Grid k)) (ξ : Measure (GridLaw k)) : Prop :=
  IsProbabilityMeasure ξ ∧
  (∀ᵐ η : GridLaw k ∂ξ, Ergodic (shift 1) (η : Measure (Grid k))) ∧
  ∀ E : Set (Grid k), MeasurableSet E → (∫⁻ η : GridLaw k, (η : Measure (Grid k)) E ∂ξ) = ν E

def FullConclusion (d : Action k) (g : Observations d) (C : Clock) : Prop :=
  (∃ η, EmpiricalLimit d g η ∧ ErgodicDecomposition (κ k C) (d.μ.map η)) ∧
  ScalarConvergence d g ∧ (SparseZero C → ScalarZero d g)

/-- Theorem fullclock, without a recurrence hypothesis. -/
def claimFullclock : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (d : Action.{u} k) (g : Observations d), SignInputs d g →
    ∀ C : Clock, ClockLimit d g C → FullConclusion d g C

def SignRealization (d : Action k) (g : Observations d) : Prop :=
  ∃ (e : Extension d) (b : Observations e.upstairs), SignInputs e.upstairs b ∧
    ∀ᵐ z ∂e.upstairs.μ, ∀ v t, aligned e.upstairs b z v t = aligned d g (e.down z) v t

/-- Theorem complexclock. The original complex grid is the one whose empirical
probabilities converge, with the same sign model as in the sign case. -/
def claimComplexclock : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (d : Action.{u} k) (g : Observations d), BoundedInputs d g →
    ∀ C : Clock, ClockLimit d g C → SignRealization d g ∧ FullConclusion d g C

/-! Separate marginal assumptions on the derivative fields. -/

def sampled (j : Fin k) (C : Clock) (p : C.X × Field j) : Field j :=
  fun v t => p.2 v (C.site t p.1)

/-- Equation separateclock. No joint law of the different clocks is specified. -/
def Separate (d : Action k) (g : Observations d) (C : Fin k → Clock) : Prop :=
  ∀ j, d.μ.map (fun y => mixed (slot d g y j)) =
    ((C j).μ.prod (fairField j)).map (sampled j (C j))

def SeparateConclusion (d : Action k) (g : Observations d) (C : Fin k → Clock) : Prop :=
  (∃ η, EmpiricalLimit d g η) ∧ ScalarConvergence d g ∧
  ((∃ j, SparseZero (C j)) → ScalarZero d g)

/-- Theorem separateclocks, including the unconditional k = 2 and k = 3 cases. -/
def claimSeparateclocks : Prop :=
  ∀ k : ℕ, 2 ≤ k → (Pointwise.{u} (k - 1) ∨ k ≤ 3) →
    ∀ (d : Action.{u} k) (g : Observations d), SignInputs d g →
      ∀ C : Fin k → Clock, Separate d g C → SeparateConclusion d g C

/-! Checks on the action, the clock and the two probability laws. -/

theorem Action.inverse_apply (d : Action k) (v : V k) (y : d.Y) :
    d.T (-v) (d.T v y) = y := by
  rw [← d.add, neg_add_cancel, d.zero]

theorem Action.commuting (d : Action k) (v w : V k) :
    Function.Commute (d.T v) (d.T w) := by
  intro y
  rw [← d.add, ← d.add, add_comm v w]

theorem slot_translate (d : Action k) (g : Observations d) (y : d.Y)
    (h : V k) (j : Fin k) (v : LineIndex j) (t : ℤ) :
    slot d g (d.T h y) j v t = slot d g y j (v + dropAxis j h) (t + total h) := by
  have hf : fill j (v + dropAxis j h) (t + total h) = fill j v t + h := by
    apply fill_unique
    · change dropAxis j (fill j v t) + dropAxis j h = _
      rw [dropAxis_fill]
    · rw [total_add, total_fill]
  unfold slot
  rw [hf, d.add]

theorem aligned_translate (d : Action k) (g : Observations d) (y : d.Y)
    (h v : V k) (t : ℤ) :
    aligned d g (d.T h y) v t = aligned d g y (v + h) (t + total h) := by
  unfold aligned combine
  apply Finset.prod_congr rfl
  intro j _
  exact slot_translate d g y h j (dropAxis j v) t

@[simp] theorem Clock.site_zero (C : Clock) (x : C.X) : C.site 0 x = 0 := by
  change (∑ j ∈ Finset.range 0, C.c (C.U j x)) = 0
  simp

theorem Clock.site_succ (C : Clock) (n : ℤ) (x : C.X) :
    C.site (n + 1) x = C.site n x + C.c (C.U n x) := by
  cases n with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n + 1) from rfl]
    simp only [Clock.site, Finset.sum_range_succ]
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by omega, Clock.site_zero]
      simp [Clock.site, show Int.negSucc 0 = -1 from rfl]
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      simp only [Clock.site]
      rw [Finset.sum_range_succ _ (m + 1)]
      rw [show -((↑(m + 1) : ℤ) + 1) = Int.negSucc (m + 1) by omega]
      ring

theorem Clock.site_add (C : Clock) (n t : ℤ) (x : C.X) :
    C.site (n + t) x = C.site n x + C.site t (C.U n x) := by
  induction t using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, C.site_succ, ih, C.site_succ, add_assoc, add_comm n (m : ℤ), C.add]
  | pred m ih =>
    have h₁ := C.site_succ (n + (-(m : ℤ) - 1)) x
    have h₂ := C.site_succ (-(m : ℤ) - 1) (C.U n x)
    rw [add_assoc n, sub_add_cancel, add_comm n (-(m : ℤ) - 1), C.add] at h₁
    rw [sub_add_cancel] at h₂
    rw [add_comm n (-(m : ℤ) - 1)]
    omega

theorem Clock.site_measurable (C : Clock) (n : ℤ) : Measurable (C.site n) := by
  have hm (j : ℤ) : Measurable (fun x => C.c (C.U j x)) :=
    C.measurable.comp (C.preserves j).measurable
  cases n <;> unfold Clock.site <;> fun_prop

theorem slot_measurable (d : Action k) {g : Observations d} (hg : ∀ j, Measurable (g j)) :
    Measurable (slot d g) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro v
  apply Measurable.of_eval
  intro t
  exact (hg j).comp (d.preserves (fill j v t)).measurable

theorem aligned_measurable (d : Action k) {g : Observations d} (hg : ∀ j, Measurable (g j)) :
    Measurable (aligned d g) := by
  have hm := slot_measurable d hg
  unfold aligned combine
  fun_prop

theorem measurable_lookup {Y : Type*} [MeasurableSpace Y] {u : Y → ℤ} (hu : Measurable u)
    (b : ℤ → Y → ℂ) (hb : ∀ n, Measurable (b n)) :
    Measurable (fun y => b (u y) y) := by
  intro E hE
  have he : (fun y => b (u y) y) ⁻¹' E = ⋃ n : ℤ, (u ⁻¹' {n}) ∩ (b n ⁻¹' E) := by
    ext y
    simp
  rw [he]
  exact MeasurableSet.iUnion (fun n => (hu (measurableSet_singleton n)).inter (hb n hE))

theorem sampled_measurable (j : Fin k) (C : Clock) : Measurable (sampled j C) := by
  apply Measurable.of_eval
  intro v
  apply Measurable.of_eval
  intro t
  exact measurable_lookup ((C.site_measurable t).comp measurable_fst)
    (fun n (p : C.X × Field j) => p.2 v n) (by intro n; fun_prop)

theorem model_measurable (k : ℕ) (C : Clock) : Measurable (model k C) := by
  have hm (j : Fin k) : Measurable (fun p : C.X × Fields k => sampled j C (p.1, p.2 j)) :=
    (sampled_measurable j C).comp (by fun_prop)
  change Measurable (fun p : C.X × Fields k => fun v t =>
    ∏ j, sampled j C (p.1, p.2 j) (dropAxis j v) t)
  fun_prop

instance model_prob (k : ℕ) (C : Clock) : IsProbabilityMeasure (κ k C) := by
  constructor
  rw [κ, Measure.map_apply (model_measurable k C) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-! Concrete examples on a one-point base. The two-sided formulas give a
clock frozen at zero and a clock with unit drift, respectively. -/

def constantClock (a : ℤ) : Clock where
  X := Unit
  space := inferInstance
  standard := inferInstance
  μ := Measure.dirac ()
  prob := inferInstance
  U _ := id
  zero _ := rfl
  add _ _ _ := rfl
  preserves _ := MeasurePreserving.id _
  c _ := a
  measurable := measurable_const

theorem constantClock_site (a n : ℤ) (x : (constantClock a).X) :
    (constantClock a).site n x = n * a := by
  cases n <;> simp [Clock.site, constantClock, Int.negSucc_eq]
  ring

theorem frozen_recurrent : Recurrent (constantClock 0) := by
  apply Eventually.of_forall
  intro x
  exact ⟨1, by decide, by simp [constantClock_site]⟩

theorem drift_transient : Transient (constantClock 1) := by
  apply Eventually.of_forall
  intro x a
  apply (Set.finite_singleton a.toNat).subset
  intro n hn
  change (constantClock 1).site n x = a at hn
  simp only [constantClock_site, mul_one] at hn
  simp [← hn]

theorem drift_sparse : SparseZero (constantClock 1) := by
  apply Eventually.of_forall
  intro x
  have hz : avgR (fun n => if (constantClock 1).site n x = 0 then 1 else 0) =
      fun _ => 0 := by
    funext N
    simp [avgR, constantClock_site]
    left
    intro j _
    omega
  rw [hz]
  exact tendsto_const_nhds

/-! Checks for the relative conditional laws. In particular the conditioning
sigma algebras really are below the ambient measurable space. -/

theorem pinsker_le_retained (d : Action k) (B retained : MeasurableSpace d.Y) :
    pinsker d B retained ≤ retained := by
  apply MeasurableSpace.generateFrom_le
  rintro E ⟨r, p, a, hp, _, rfl⟩
  exact hp (measurableSet_singleton a)

namespace LiftData

variable {d : Action.{u} k} {C : Clock} {g : Observations d} {L : LiftData d C}

theorem IsLift.base_measurable (h : L.IsLift g) : Measurable (L.base g) :=
  h.1.measurable.prodMk h.2.2.1

theorem IsLift.base_le (h : L.IsLift g) : L.baseSigma g ≤ L.e.upstairs.space :=
  h.base_measurable.comap_le

theorem IsLift.retained_le (h : L.IsLift g) (hg : SignInputs d g) :
    L.retainedSigma g ≤ L.e.upstairs.space := by
  have hs := (slot_measurable d (g := g) (fun j => (hg j).1)).comp L.e.preserves.measurable
  exact (h.base_measurable.prodMk (h.2.1.prodMk hs)).comap_le

theorem IsLift.pinsker_le (h : L.IsLift g) (hg : SignInputs d g) :
    L.relativePinsker g ≤ L.e.upstairs.space :=
  le_trans (pinsker_le_retained _ _ _) (h.retained_le hg)

theorem masks_product (L : LiftData d C) (g : Observations d) (z : L.e.upstairs.Y)
    (u : V k) (t : ℤ) :
    combine (L.masks g z) u t =
      aligned d g (L.e.down z) u t * ∏ j, L.A z j (dropAxis j u) (C.site t (L.x z)) := by
  simp [combine, masks, aligned, Finset.prod_mul_distrib]

theorem repeats_of_aligned (L : LiftData d C) (g : Observations d) (z : L.e.upstairs.Y)
    (h : ∀ u t t', C.site t (L.x z) = C.site t' (L.x z) →
      aligned d g (L.e.down z) u t = aligned d g (L.e.down z) u t') :
    L.Repeats g z := by
  intro u t t' ht
  refine ⟨h u t t' ht, ?_⟩
  rw [masks_product, masks_product, h u t t' ht, ht]

end LiftData

theorem mixed_mul {j : Fin k} (f g : Field j) : mixed (f * g) = mixed f * mixed g := by
  funext v t
  simp [mixed, Finset.prod_mul_distrib]

/-! Unnumbered assertions surrounding the nine results. -/

def claimModelStationary : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ C : Clock, MeasurePreserving (shift 1) (κ k C) (κ k C)

def rangeCount (C : Clock) (x : C.X) (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).image (fun n : ℕ => C.site n x)).card

def noReturnThrough (C : Clock) (j : ℕ) : Set C.X :=
  {x | ∀ n : ℕ, 0 < n → n ≤ j → C.site n x ≠ 0}

def SublinearRange (C : Clock) : Prop :=
  ∀ᵐ x ∂C.μ, Tendsto (fun N : ℕ => (rangeCount C x N : ℝ) / (N + 1 : ℝ)) atTop (𝓝 0)

/-- Last-visit formula and recurrence criterion after Theorem clockrigid. -/
def claimRangeCriterion : Prop :=
  ∀ C : Clock, (∀ N : ℕ, (∫ x, (rangeCount C x N : ℝ) ∂C.μ) =
      ∑ j ∈ Finset.range (N + 1), C.μ.real (noReturnThrough C j)) ∧
    (SublinearRange C → Recurrent C)

/-- Matching the individual derivative laws in the common-clock case. -/
def claimCommonDerivatives : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (d : Action.{u} k) (g : Observations d), SignInputs d g →
    ∀ C : Clock, ClockLimit d g C → Separate d g (fun _ => C)

/-! A two-dimensional sign plane, as in the example after complexclock. -/

abbrev Plane := V 2 → Bool

def fairBit : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp [fairBit, ENNReal.inv_two_add_inv_two]

def planeLaw : Measure Plane := Measure.infinitePi (fun _ : V 2 => fairBit)

instance planeLaw_prob : IsProbabilityMeasure planeLaw := by
  unfold planeLaw
  infer_instance

def translatePlane (h : V 2) (y : Plane) : Plane := fun v => y (v + h)
def symbol (b : Bool) : ℂ := if b then 1 else -1

def planeGrid (y : Plane) : Grid 2 :=
  fun v t => symbol (y ![t - v 1, v 1]) * symbol (y ![v 0, t - v 0])

theorem plane_origin (y : Plane) : planeGrid y 0 0 = 1 := by
  simp [planeGrid, symbol]
  split <;> simp

theorem plane_aligned (y : Plane) (v : V 2) (t : ℤ) :
    planeGrid y v t = ∏ j : Fin 2,
      symbol (translatePlane (axis j (t - total v)) (translatePlane v y) 0) := by
  have h₀ : axis 0 (t - total v) + v = ![t - v 1, v 1] := by
    funext j
    fin_cases j <;> simp [axis, total, Fin.sum_univ_two]
    ring
  have h₁ : axis 1 (t - total v) + v = ![v 0, t - v 0] := by
    funext j
    fin_cases j <;> simp [axis, total, Fin.sum_univ_two]
    ring
  simp [Fin.prod_univ_two, translatePlane, h₀, h₁, planeGrid]

/-- The time-shifted laws converge even without Cesàro averaging, although
the law at the starting point differs from the unit-drift model. -/
def claimTransientExample : Prop :=
  (∀ h, MeasurePreserving (translatePlane h) planeLaw planeLaw) ∧
  (∀ f : Grid 2 →ᵇ ℝ,
    Tendsto (fun n : ℕ => ∫ y, f (shift n (planeGrid y)) ∂planeLaw) atTop
      (𝓝 (∫ z, f z ∂κ 2 (constantClock 1)))) ∧
  (κ 2 (constantClock 1)).map (fun z => z 0 0) = coin ∧
  planeLaw.map planeGrid ≠ κ 2 (constantClock 1) ∧
  (∀ᵐ y ∂planeLaw, ∃ η, Tendsto (empirical (planeGrid y)) atTop (𝓝 η))

/-! Spatial derivative extraction, the first step of clocklift. -/

theorem Sign.square {z : ℂ} (hz : Sign z) : z * z = 1 := by
  rcases hz with h | h <;> simp [h]

theorem cancel_ignored_bit {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι)
    (f : Finset ι → ℂ) (hs : ∀ J, Sign (f J)) (hi : ∀ J, f (insert a J) = f J) :
    (∏ J, f J) = 1 := by
  have hp : (∏ J : Finset ι with a ∉ J, f J) = (∏ J : Finset ι with a ∈ J, f J) := by
    apply Finset.prod_bij (fun J _ => insert a J)
    · intro J _
      simp
    · intro J hJ K hK he
      have hj := (Finset.mem_filter.mp hJ).2
      have hk := (Finset.mem_filter.mp hK).2
      have hr := congrArg (fun H : Finset ι => H.erase a) he
      simpa [hj, hk] using hr
    · intro J hJ
      have hj := (Finset.mem_filter.mp hJ).2
      exact ⟨J.erase a, by simp, Finset.insert_erase hj⟩
    · intro J _
      exact (hi J).symm
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (fun J => a ∈ J) f,
    hp, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun J _ => (hs J).square)

def corner (j : Fin k) (v : LineIndex j) (b : ℤ) (J : Finset (Other j)) : V k :=
  fun l => if h : l = j then b else v ⟨l, h⟩ + if (⟨l, h⟩ : Other j) ∈ J then 1 else 0

/-- The mixed derivative of a slot is a finite reading of the grid, at any
choice b of the unused spatial coordinate. -/
theorem mixed_from_grid (f : Fields k) (hs : ∀ j v t, Sign (f j v t))
    (j : Fin k) (v : LineIndex j) (b t : ℤ) :
    (∏ J : Finset (Other j), combine f (corner j v b J) t) = mixed (f j) v t := by
  unfold combine
  rw [Finset.prod_comm, Finset.prod_eq_single j]
  · apply Finset.prod_congr rfl
    intro J _
    apply congrArg (fun w => f j w t)
    funext l
    simp [dropAxis, corner, l.property]
  · intro i _ hij
    apply cancel_ignored_bit (⟨i, hij⟩ : Other j)
    · intro J
      exact hs i _ _
    · intro J
      apply congrArg (fun w => f i w t)
      funext l
      by_cases h : l.val = j
      · simp [dropAxis, corner, h]
      · have hne : (⟨l.val, h⟩ : Other j) ≠ ⟨i, hij⟩ := by
          intro he
          exact l.property (congrArg Subtype.val he)
        simp [dropAxis, corner, h, hne]
  · simp

theorem slot_derivative (d : Action k) {g : Observations d} (hg : SignInputs d g) (y : d.Y)
    (j : Fin k) (v : LineIndex j) (b t : ℤ) :
    (∏ J : Finset (Other j), aligned d g y (corner j v b J) t) = mixed (slot d g y j) v t :=
  mixed_from_grid (slot d g y) (fun i _ _ => (hg i).2 _) j v b t

def extract (j : Fin k) (b : ℤ) (z : Grid k) : Field j :=
  fun v t => ∏ J : Finset (Other j), z (corner j v b J) t

theorem extract_continuous (j : Fin k) (b : ℤ) : Continuous (extract j b) := by
  unfold extract
  fun_prop

theorem dropAxis_axis (j : Fin k) (n : ℤ) : dropAxis j (axis j n) = 0 := by
  funext l
  simp [dropAxis, axis, l.property]

/-- A time shift of the reading comes from a single generator on Y. -/
theorem extract_shift (d : Action k) {g : Observations d} (hg : SignInputs d g)
    (j : Fin k) (b n : ℤ) (y : d.Y) :
    extract j b (shift n (aligned d g y)) = mixed (slot d g (d.T (axis j n) y) j) := by
  funext v t
  change (∏ J : Finset (Other j), aligned d g y (corner j v b J) (t + n)) = _
  rw [slot_derivative d hg]
  unfold mixed
  apply Finset.prod_congr rfl
  intro J _
  rw [slot_translate, dropAxis_axis, total_axis, add_zero]

theorem extract_aligned (d : Action k) {g : Observations d} (hg : SignInputs d g)
    (j : Fin k) (b : ℤ) (y : d.Y) :
    extract j b (aligned d g y) = mixed (slot d g y j) := by
  funext v t
  exact slot_derivative d hg y j v b t

theorem derivative_measurable (d : Action k) {g : Observations d} (hg : SignInputs d g)
    (j : Fin k) : Measurable (fun y => mixed (slot d g y j)) := by
  have hm := (extract_continuous j 0).measurable.comp
    (aligned_measurable d (g := g) (fun j => (hg j).1))
  simpa only [Function.comp_def, extract_aligned d hg] using hm

theorem avgR_constant (a : ℝ) (N : ℕ) (hN : 0 < N) : avgR (fun _ => a) N = a := by
  simp [avgR, nsmul_eq_mul]
  field_simp

/-- The first law identification in clocklift, in bounded continuous tests.
The original derivative on the left has no time average. -/
theorem derivative_tests (d : Action k) {g : Observations d} (hg : SignInputs d g)
    {C : Clock} (h : ClockLimit d g C) (j : Fin k) (b : ℤ) (f : Field j →ᵇ ℝ) :
    (∫ y, f (mixed (slot d g y j)) ∂d.μ) =
      ∫ z, f (extract j b z) ∂κ k C := by
  obtain ⟨N, hN, _, hweak⟩ := h
  let F := f.compContinuous ⟨extract j b, extract_continuous j b⟩
  have ht (n : ℕ) :
      (∫ y, F (shift n (aligned d g y)) ∂d.μ) = ∫ y, f (mixed (slot d g y j)) ∂d.μ := by
    change (∫ y, f (extract j b (shift n (aligned d g y))) ∂d.μ) = _
    simp_rw [extract_shift d hg]
    have hm := (f.continuous.measurable.comp (derivative_measurable d hg j)).aestronglyMeasurable
      (μ := d.μ.map (d.T (axis j n)))
    have hmap := integral_map (d.preserves (axis j n)).measurable.aemeasurable hm
    rw [(d.preserves (axis j n)).map_eq] at hmap
    exact hmap.symm
  have hl := hweak F
  simp_rw [ht, avgR_constant _ _ (hN _)] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

theorem iterate_shift (z : Grid k) (n : ℕ) : (shift 1)^[n] z = shift n z := by
  induction n with
  | zero =>
    funext v t
    simp [shift]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext v t
    unfold shift
    congr 1
    omega

theorem empirical_integral (z : Grid k) (f : Grid k → ℝ) (N : ℕ) (hN : 0 < N) :
    (∫ x, f x ∂(empirical z N : Measure (Grid k))) = avgR (fun n => f (shift n z)) N := by
  change (∫ x, f x ∂empiricalMeasure (shift 1) (shift 1 z) (N - 1)) = _
  rw [integral_empiricalMeasure_eq_birkhoffaverage, Nat.sub_add_cancel hN]
  have hi (n : ℕ) : (shift 1)^[n] (shift 1 z) = shift (↑(n + 1) : ℤ) z := by
    rw [← Function.iterate_succ_apply, iterate_shift]
  simp [avgR, birkhoffAverage, birkhoffSum, hi, div_eq_inv_mul, NNReal.smul_def, smul_eq_mul]

end StationaryWords.Clocks
