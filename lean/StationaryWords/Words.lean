-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import Mathlib

@[expose] public section
noncomputable section

namespace StationaryWords.Words

open Filter MeasureTheory
open scoped Topology ENNReal

universe u v

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}

theorem measurable_power (T : Y ≃ᵐ Y) (n : ℤ) : Measurable (power T n) := by
  cases n with
  | ofNat n => exact T.measurable.iterate n
  | negSucc n => exact T.symm.measurable.iterate (n + 1)

theorem System.measurable_product (X : System k Y) (n : ℤ) :
    Measurable (fun y => X.product y n) := by
  have hg := X.meas
  have ht := measurable_power (Y := Y)
  unfold System.product
  fun_prop

theorem Model.measurable_word (X : Model k R Y) : Measurable X.word :=
  measurable_pi_iff.mpr fun n => (X.measurable_product n).subtype_mk

@[simp] theorem Model.raw_word (X : Model k R Y) (y : Y) :
    raw (X.word y) = X.product y := rfl

@[simp] theorem coord_product (X : Model k R Y) (y : Y) :
    testSeq (coord R) (X.word y) = X.product y := by
  funext n
  change X.product y (n + 0) = _
  rw [add_zero]

open scoped Manifold ContDiff

theorem signEmbedding_injective (hR : 1 ≤ R) : Function.Injective (signEmbedding hR) := by
  intro a b hab
  funext n
  have e : sign (a n) = sign (b n) := congrArg Subtype.val (congrFun hab n)
  cases ha : a n <;> cases hb : b n <;> simp [ha, hb, sign] at e ⊢ <;> norm_num at e

theorem gap_empty (b : Seq) : gap b ∅ = ⊤ := by
  simp [gap]

/-- Universal convergence P(r), with the probability space unrestricted. -/
def P (r : ℕ) : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] (X : System r Y), ∀ᵐ y ∂X.μ, Converges (X.product y)

def ExcludesFixedLaw (k : ℕ) : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] (X : System k Y) (ν : Measure Signs),
    MixingSignLaw ν → ∀ᵐ y ∂X.μ, 0 < gap (X.product y) (matching ν)

/-- Theorem 6.11, thm:productexclusion. Includes the unconditional through-three case. -/
def claimProductexclusion : Prop :=
  (∀ k, 2 ≤ k → P.{u} (k - 1) → ExcludesFixedLaw.{u} k) ∧
  (∀ k, 1 ≤ k → k ≤ 3 → ExcludesFixedLaw.{u} k)

def allMatching : Set Signs := {a | ∃ ν, MixingSignLaw ν ∧ a ∈ matching ν}

def restrictedMatching (δ : ℝ) : Set Signs :=
  {a | ∃ ν, MixingSignLaw ν ∧ ‖signMean ν‖ ≤ 1 - δ ∧ a ∈ matching ν}

/-- Theorem 6.12, thm:allmatch. One exceptional set, even for the uncountable
union over laws and for every tolerance simultaneously. -/
def claimAllmatch : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → P.{u} (k - 1) →
    ∀ {Y : Type u} [MeasurableSpace Y] (X : System k Y), ∀ᵐ y ∂X.μ,
      (gap (X.product y) allMatching = 0 ↔
        min (upperDistance (X.product y) (fun _ => 1))
            (upperDistance (X.product y) (fun _ => -1)) = 0) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < gap (X.product y) (restrictedMatching δ)) ∧
      ∀ ν, MixingSignLaw ν → ∀ a ∈ matching ν, 0 < upperDistance (X.product y) (signs a)

/-! The residual class. Fin d is a discrete alphabet of size d. The Vietoris
topology on nonempty compact sets agrees here with the Hausdorff metric topology. -/

abbrev Full (d : ℕ) := ℤ → Fin d

abbrev Subshifts (d : ℕ) :=
  {K : TopologicalSpace.NonemptyCompacts (Full d) //
    ∀ (t : ℤ) (z : Full d), z ∈ K → shift t z ∈ K}

variable {d : ℕ}

abbrev Points (K : Subshifts d) := {z : Full d // z ∈ K.val}

def advance (K : Subshifts d) (t : ℤ) (a : Points K) : Points K :=
  ⟨shift t a.val, K.property t a.val a.property⟩

theorem advance_add (K : Subshifts d) (s t : ℤ) (a : Points K) :
    advance K s (advance K t a) = advance K (s + t) a := by
  apply Subtype.ext
  funext n
  change a.val (t + (s + n)) = a.val (s + t + n)
  rw [← add_assoc, add_comm t s]

theorem continuous_advance (K : Subshifts d) (t : ℤ) : Continuous (advance K t) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (continuous_apply (t + n)).comp continuous_subtypeVal

def TotallyTransitive (K : Subshifts d) : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ U V : Set (Points K), IsOpen U → IsOpen V →
    U.Nonempty → V.Nonempty → ∃ (n : ℕ) (a : Points K), a ∈ U ∧ advance K (p * n : ℕ) a ∈ V

def residualClass (d : ℕ) : Set (Subshifts d) :=
  closure {K | Infinite (Points K) ∧ TotallyTransitive K}

def Minimal (K : Subshifts d) : Prop :=
  ∀ a : Points K, Dense (Set.range (fun t : ℤ => advance K t a))

def UniqueLaw {Z : Type*} [MeasurableSpace Z] (S : Z → Z) (ν : Measure Z) : Prop :=
  Stationary S ν ∧ ∀ μ, Stationary S μ → μ = ν

/-- Block entropy of the generating alphabet partition. Real.log 0 = 0. -/
def blockEntropy (K : Subshifts d) (ν : Measure (Points K)) (N : ℕ) : ℝ :=
  ∑ w : Fin N → Fin d,
    let p := ν.real {a | ∀ j : Fin N, a.val j.val = w j}
    p * (-Real.log p)

def ZeroEntropy (K : Subshifts d) (ν : Measure (Points K)) : Prop :=
  Tendsto (fun N => blockEntropy K ν N / N) atTop (𝓝 0)

def Nonconstant {A B : Type*} (f : A → B) : Prop := ∃ a b, f a ≠ f b

abbrev Time := ↥(Set.Icc (0 : ℝ) 1)

def toTime : ℝ → Time := Set.projIcc (0 : ℝ) 1 zero_le_one

def dt : Measure Time :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map toTime

def joiningSample {Z : Type*} [MeasurableSpace Z] (K : Subshifts d)
    (a : Points K) (R : Z → Z) (y : Z) (N : ℕ) : Measure (Time × Points K × Z) :=
  (N : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Icc 1 N,
    Measure.dirac (toTime ((n : ℝ) / N), advance K n a, R^[n] y)

def Joining {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (S : A → A) (R : Z → Z) (ν : Measure A) (μ : Measure Z) (θ : Measure (A × Z)) : Prop :=
  Stationary (Prod.map S R) θ ∧ θ.map Prod.fst = ν ∧ θ.map Prod.snd = μ

/-- Measurability of the family is tested on every Borel event.
The equation specifies the measure on all Borel subsets, including time. -/
def JoiningPath {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (S : A → A) (R : Z → Z) (ν : Measure A) (μ : Measure Z)
    (ξ : Measure (Time × A × Z)) : Prop :=
  ∃ θ : Time → Measure (A × Z),
    (∀ t, Joining S R ν μ (θ t)) ∧
    (∀ E, MeasurableSet E → Measurable (fun t => θ t E)) ∧
    ∀ E, MeasurableSet E → ξ E = ∫⁻ t, θ t {p | (t, p) ∈ E} ∂dt

def RealizesJoinings (K : Subshifts d) (ν : Measure (Points K)) (a : Points K) : Prop :=
  ∀ {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (R : Z ≃ₜ Z) (μ : Measure Z), IsProbabilityMeasure μ → Ergodic R μ →
    ∀ᵐ y ∂μ, ∀ ξ : Measure (Time × Points K × Z),
      (∃ N : ℕ → ℕ, StrictMono N ∧ WeakLimit (fun j => joiningSample K a R y (N j)) ξ) ↔
      JoiningPath (advance K 1) R ν μ ξ

def DivergentCorrelations (K : Subshifts d) (ν : Measure (Points K)) (a : Points K) : Prop :=
  ∀ᵐ z ∂ν, ∀ f : C(Points K, ℂ), Nonconstant f →
    ¬ Converges (fun n => f (advance K n a) * star (f (advance K n z)))

/-- Theorem 6.8, thm:genericshifts. The dense null set precedes the choice of partner. -/
def claimGenericshifts : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ᶠ K' in residual ↥(residualClass d),
    let K := K'.val
    Minimal K ∧ ∃ ν : Measure (Points K), UniqueLaw (advance K 1) ν ∧
      WeakMixing (advance K 1) ν ∧ ZeroEntropy K ν ∧
      ∃ G : Set (Points K), Dense G ∧ IsGδ G ∧ ν G = 0 ∧
        ∀ a ∈ G, RealizesJoinings.{v} K ν a ∧ DivergentCorrelations K ν a

def coding (K : Subshifts d) (f : C(Points K, Bool)) (z : Points K) : Signs :=
  fun n => f (advance K n z)

def NoSignRelations (K : Subshifts d) (f : C(Points K, Bool)) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ z : Fin b → Points K, Function.Injective z →
    Nonconstant (fun n : ℤ => ∏ i, signs (coding K f (z i)) n)

/-- Theorem 6.9, thm:parity. -/
def claimParity : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ᶠ K' in residual ↥(residualClass d),
    let K := K'.val
    ∀ f : C(Points K, Bool), Nonconstant f →
      NoSignRelations K f ∧ Function.Injective (coding K f)

/-! Simultaneous windows. -/

variable {K : Type v} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def signOrbit (S : K ≃ₜ K) (v : C(K, Bool)) (a : K) : Seq
  | .ofNat n => sign (v ((S : K → K)^[n] a))
  | .negSucc n => sign (v ((S.symm : K → K)^[n+1] a))

def observationMean (ν : Measure K) (v : C(K, Bool)) : ℂ := ∫ a, sign (v a) ∂ν

def Windows (L U : ℕ → ℕ) : Prop :=
  (∀ j, 1 ≤ L j ∧ L j ≤ U j) ∧ Tendsto L atTop atTop ∧
    Tendsto (fun j => (U j : ℝ) / L j) atTop atTop

def WindowLimit (S : K ≃ₜ K) (a : K) (L U : ℕ → ℕ) (f : C(K, ℂ)) (x : Seq) : Prop :=
  Tendsto (fun j => ⨆ N : Set.Icc (L j) (U j),
    ‖(∑ n ∈ Finset.Icc 1 N.val, f ((S : K → K)^[n] a) * x n) / (N.val : ℂ)‖)
    atTop (𝓝 0)

def SharpAtConstants (S : K ≃ₜ K) (ν : Measure K) : Prop :=
  ∀ v : C(K, Bool), Nonconstant v → ∃ σ : Bool,
    ν {a | v a = !σ} ≤ ν {a | v a = σ} ∧
    ∀ a, upperDistance (fun _ => sign σ) (signOrbit S v a) = 1 - ‖observationMean ν v‖

/-- Theorem 6.10, thm:windows. G and both endpoint functions are chosen before
the commuting system. Quantification over a and f is inside the conull event. -/
def claimWindows : Prop :=
  ∀ {K : Type v} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (S : K ≃ₜ K) (ν : Measure K), UniqueLaw S ν → WeakMixing S ν →
    SharpAtConstants S ν ∧
    ∃ (G : Set K) (L U : K → ℕ → ℕ), Dense G ∧ IsGδ G ∧
      (∀ a ∈ G, Windows (L a) (U a)) ∧
      ∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} (X : System k Y), 1 ≤ k →
        ∀ᵐ y ∂X.μ, ∀ a ∈ G,
          (∀ f : C(K, ℂ), (∫ z, f z ∂ν) = 0 → WindowLimit S a (L a) (U a) f (X.product y)) ∧
          (∀ v : C(K, Bool), Nonconstant v →
            1 - ‖observationMean ν v‖ ≤ upperDistance (X.product y) (signOrbit S v a))

/-! Checks on the definitions, independent of every claim above. -/

theorem power_step (T : Y ≃ᵐ Y) (n : ℤ) (y : Y) :
    power T n (T y) = power T (1 + n) y := by
  rw [add_comm]
  cases n with
  | ofNat j =>
    change (T : Y → Y)^[j] (T y) = (T : Y → Y)^[j+1] y
    rw [Function.iterate_succ_apply]
  | negSucc j =>
    change (T.symm : Y → Y)^[j+1] (T y) = _
    rw [Function.iterate_succ_apply, T.symm_apply_apply]
    cases j <;> rfl

theorem Model.word_step (X : Model 1 R Y) (i : Fin 1) (y : Y) :
    X.word (X.T i y) = shift 1 (X.word y) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  funext n
  apply Subtype.ext
  change X.product (X.T 0 y) n = X.product y (1 + n)
  simp [System.product, power_step]

/-- For one axis the explicit singleton bundle meets every requirement of (6.5)
for arbitrary B. In particular the tail event is empty pointwise. -/
theorem Model.oneAxis_fibers (X : Model 1 R Y) (B : Set Y) (r : ℕ) :
    Fibers X B r (fun _ _ y => {X.word y}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i M hM
    refine ⟨?_, fun y => ⟨Set.finite_singleton _, by simpa using hM, ?_⟩⟩
    · refine ⟨fun _ => Set.univ, fun _ y => X.word y.val,
        fun _ => ⟨MeasurableSet.univ, X.measurable_word.comp measurable_subtypeVal⟩, ?_⟩
      intro y z
      constructor
      · intro hz
        exact ⟨⟨0, hM⟩, Set.mem_univ _, Eq.symm hz⟩
      · rintro ⟨_, _, he⟩
        exact Eq.symm he
    · simp only [Set.image_singleton, X.word_step]
  · exact Eventually.of_forall fun y => ⟨0, 1, le_rfl, rfl⟩
  · intro M _
    have hempty : {y | y ∈ B ∧ ∀ _ : Fin 1, X.word y ∉ ({X.word y} : Set (Word R))} =
        ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.2 0 rfl
    rw [hempty, measureReal_empty]
    positivity

theorem Model.word_nat (X : Model 1 R Y) (i : Fin 1) (n : ℕ) (y : Y) :
    X.word ((X.T i : Y → Y)^[n] y) = shift n (X.word y) := by
  induction n with
  | zero =>
    funext t
    change X.word y t = X.word y (0 + t)
    rw [zero_add]
  | succ n ih =>
    rw [Function.iterate_succ_apply', X.word_step, ih]
    funext t
    simp [shift, add_assoc]

/-- For the full starting set every strictly positive time is an exact return in arity one. -/
theorem Model.oneAxis_returns (X : Model 1 R Y) (i : Fin 1) (y : Y) :
    ReturnDensity X Set.univ i y := by
  refine ⟨1, zero_lt_one, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn (n : ℕ) : X.word (power (X.T i) n y) = shift n (X.word y) :=
    X.word_nat i n y
  simp [ravg, Set.indicator, hn, Nat.card_Icc, hN.ne']

theorem oneAxis_repeat (z : Grid 1 2 R) (hz : Compatible z) : Repeated z := by
  let e : Bool ↪ Fin 2 :=
    ⟨fun b => if b then 1 else 0, by
      intro a b
      cases a <;> cases b <;> simp⟩
  have hf (w : Fin 1 → Bool) : w = fun _ => w 0 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  have he : (Finset.univ.filter fun w : Fin 1 → Bool => evenCorner w) =
      {fun _ => false} := by
    ext w
    rw [hf w]
    cases w 0 <;> simp [evenCorner, funext_iff]
  have ho : (Finset.univ.filter fun w : Fin 1 → Bool => ¬ evenCorner w) =
      {fun _ => true} := by
    ext w
    rw [hf w]
    cases w 0 <;> simp [evenCorner, funext_iff]
  refine ⟨fun _ => e false, fun _ => e true, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (e.injective (congrFun h 0))
  · funext n
    apply Subtype.ext
    have ht := hz (fun _ => e) n
    rw [he, ho, Finset.prod_singleton, Finset.prod_singleton] at ht
    exact ht

theorem oneAxis_forcesRepeat (γ : Measure (Word R)) : ForcesRepeat 1 2 γ := by
  intro κ hκ
  exact hκ.2.2.mono fun z hz => oneAxis_repeat z hz

theorem measurable_shift {A : Type*} [MeasurableSpace A] (n : ℤ) :
    Measurable (shift (A := A) n) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (n + j)

theorem Model.oneAxis_map (X : Model 1 R Y) (n : ℕ) :
    (X.imageLaw Set.univ).map (shift n) = X.imageLaw Set.univ := by
  unfold Model.imageLaw
  rw [Measure.restrict_univ, Measure.map_map (measurable_shift _) X.measurable_word]
  have h : shift (A := Disk R) (n : ℤ) ∘ X.word =
      X.word ∘ (X.T 0 : Y → Y)^[n] :=
    funext fun y => (X.word_nat 0 n y).symm
  rw [h, ← Measure.map_map X.measurable_word ((X.T 0).measurable.iterate n),
    ((X.preserves 0).iterate n).map_eq]

theorem Model.oneAxis_law (X : Model 1 R Y) (N : ℕ) (hN : 0 < N) :
    orbitLaw (X.imageLaw Set.univ) (X.μ Set.univ) 1 N = X.imageLaw Set.univ := by
  let _ := X.prob
  simp only [orbitLaw, one_mul, X.oneAxis_map, measure_univ, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel (by positivity)
    (by simp), one_smul]

/-- The law on the whole base is already an integrated limit in arity one. -/
theorem Model.oneAxis_integrated (X : Model 1 R Y) :
    Integrated X Set.univ (X.imageLaw Set.univ) := by
  let _ := X.prob
  refine ⟨id, MeasurableSet.univ, by simp, tendsto_id, ?_, ?_⟩
  · unfold Model.imageLaw
    infer_instance
  · intro f
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [id, X.oneAxis_law j hj]

namespace Alternating

/-- A nonconstant periodic example with both starting phases of mass one half. -/
def flip : Bool ≃ᵐ Bool where
  toFun b := !b
  invFun b := !b
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

def fair : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

theorem fair_prob : IsProbabilityMeasure fair := by
  constructor
  simp only [fair, smul_apply, smul_eq_mul, add_apply, measure_univ,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem flip_preserves : MeasurePreserving flip fair fair := by
  refine ⟨flip.measurable, ?_⟩
  unfold fair
  rw [Measure.map_smul, Measure.map_add _ _ flip.measurable,
    Measure.map_dirac' flip.measurable, Measure.map_dirac' flip.measurable, add_comm]
  · rfl
  · exact flip.measurable.aemeasurable

def model : Model 1 1 Bool where
  μ := fair
  prob := fair_prob
  T := fun _ => flip
  preserves := fun _ => flip_preserves
  commutes := fun _ _ _ => rfl
  g := fun _ => sign
  meas := fun _ => measurable_of_countable _
  bounded := fun _ => ⟨1, fun y => (norm_sign y).le⟩
  inside := by
    intro y n
    simp [System.product, Metric.mem_closedBall]

theorem different_samples : model.product true 0 ≠ model.product true 1 := by
  have h0 : model.product true 0 = 1 := by
    simp [model, System.product, power, sign]
  have h1 : model.product true 1 = -1 := by
    simp [model, System.product, power, sign, flip]
  rw [h0, h1]
  norm_num

/-- This example realizes both hypotheses of 6.1, and its extension and return
density assertions are checked directly, without appealing to either grid theorem. -/
theorem witness :
    let γ := model.imageLaw Set.univ
    model.product true 0 ≠ model.product true 1 ∧
    Integrated model Set.univ γ ∧ ForcesRepeat 1 2 γ ∧
    Fibers model Set.univ 2 (fun _ _ y => {model.word y}) ∧
    ∀ y, ReturnDensity model Set.univ 0 y :=
  ⟨different_samples, model.oneAxis_integrated, oneAxis_forcesRepeat _,
    model.oneAxis_fibers _ _, model.oneAxis_returns 0⟩

end Alternating

/-! Further numbered formulas used inside proofs. -/

/-- (6.4), eq:countgrid, retaining B₀ on the right. -/
def claimCountgrid : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)), 1 ≤ k → 2 ≤ m →
    Integrated X B γ → ForcesRepeat k m γ →
    ∀ C : Set (Word R), IsCompact C → ∀ H : ℕ, 1 ≤ H →
    let B₀ := B ∩ X.word ⁻¹' C
    let r := m ^ k
    X.μ.real B₀ ^ r ≤ ((r * (r - 1) : ℕ) : ℝ) *
      ∫ y in B₀, (∑ d ∈ Finset.Icc 0 (k * H),
        C.indicator (fun _ => (1 : ℝ)) (shift d (X.word y))) / H ∂X.μ

def graphMean (X : Model k R Y) (B : Set Y) (i : Fin k) (y : Y) (H : ℕ) : ℝ :=
  let visits := {t : ℕ | power (X.T i) t y ∈ B ∧
    X.word (power (X.T i) t y) = shift t (X.word y)}
  (∑ t ∈ Finset.range H, visits.indicator (fun _ => (1 : ℝ)) t) / H

/-- Specify the restriction of the mean ergodic projection to the graph over B
by its L² limit there. This determines p almost everywhere on B. -/
def GraphWeight (X : Model k R Y) (B : Set Y) (i : Fin k) (p : Y → ℝ) : Prop :=
  Measurable p ∧ (∀ᵐ y ∂X.μ.restrict B, p y ∈ Set.Icc (0 : ℝ) 1) ∧
  Tendsto (fun H => ∫ y in B, (graphMean X B i y H - p y) ^ 2 ∂X.μ) atTop (𝓝 0)

/-- (6.6), eq:gridmass. The weights are chosen before C. A finite maximum
dominates the threshold exactly when one of the terms does. -/
def claimGridmass : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)), 1 ≤ k → 2 ≤ m →
    Integrated X B γ → ForcesRepeat k m γ →
    ∃ p : Fin k → Y → ℝ, (∀ i, GraphWeight X B i (p i)) ∧
      ∀ C, MeasurableSet C → C ⊆ B → ∃ i,
        X.μ.real C ^ (m ^ k) ≤ ((m ^ k).choose 2 : ℝ) * ∫ y in C, p i y ∂X.μ

/-- (6.11), eq:grid_piecefit, with absolute time n in each piece. -/
def PieceFit {b : ℕ} (a : Full d) (z : Fin b → Full d) : Prop :=
  liminf (fun N : ℕ =>
    let bad := (Finset.Icc 1 N).filter fun n =>
      ∃ i : Fin b, i.val * N / b < n ∧ n ≤ (i.val + 1) * N / b ∧ a n ≠ z i n
    (bad.card : ℝ) / N) atTop = 0

def claimPieceFit : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ᶠ K' in residual ↥(residualClass d),
    let K := K'.val
    ∃ ν : Measure (Points K), UniqueLaw (advance K 1) ν ∧
    ∃ G : Set (Points K), Dense G ∧ IsGδ G ∧ ∀ a ∈ G,
      ∀ b : ℕ, 1 ≤ b → ∀ θ : Measure (Fin b → Points K), IsProbabilityMeasure θ →
        (∀ i, θ.map (fun z => z i) = ν) →
        ∀ᵐ z ∂θ, PieceFit a.val (fun i => (z i).val)

def unitPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / ‖z‖

def phaseProduct (X : System k Y) (y : Y) : Seq :=
  fun n => ∏ i, unitPhase (X.g i (power (X.T i) n y))

def momentWord (X : System k Y) (D : Finset ℤ) (y : Y) : Seq :=
  fun n => ∏ r ∈ D, phaseProduct X y (n + r)

def characterWord (D : Finset ℤ) (z : Signs) : Seq :=
  fun n => ∏ r ∈ D, signs z (n + r)

def moment (D : Finset ℤ) (ν : Measure Signs) : ℂ := ∫ z, characterWord D z 0 ∂ν

/-- (6.13). For nonnegative distances a zero essential infimum means positive
mass of partners at every positive tolerance. -/
def matchSet (X : System k Y) (D : Finset ℤ) (ν : Measure Signs) : Set Y :=
  {y | Tendsto (avg (momentWord X D y)) atTop (𝓝 (moment D ν)) ∧
    ∀ ε : ℝ, 0 < ε → 0 < ν {z | lowerDistance (momentWord X D y) (characterWord D z) < ε}}

def claimMatchset : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} (X : System k Y) (ν : Measure Signs)
    (D : Finset ℤ), 2 ≤ k → MixingSignLaw ν → D.Nonempty →
    0 < ‖moment D ν‖ → ‖moment D ν‖ < 1 →
    MeasurableSet (matchSet X D ν) ∧
    ∀ y, gap (X.product y) (matching ν) = 0 → y ∈ matchSet X D ν

/-- R_h, with i playing the role of the first map in the chosen ordering. -/
def ratioWord (X : System k Y) (D : Finset ℤ) (i : Fin k) (h : ℤ) (y : Y) : Seq :=
  fun n => momentWord X D (power (X.T i) h y) (n - h) * star (momentWord X D y n)

def shortTest (X : System k Y) (D : Finset ℤ) (i : Fin k) (h : ℤ) (y : Y) (z : Signs) : Seq :=
  fun n => ratioWord X D i h y n * characterWord D z n

/-- (6.14), including constancy of the limit in the partner variable. -/
def claimShortmatch : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → P.{u} (k - 1) →
    ∀ {Y : Type u} [MeasurableSpace Y] (X : System k Y) (ν : Measure Signs)
      (D : Finset ℤ) (i : Fin k) (h : ℤ), MixingSignLaw ν → D.Nonempty → 1 ≤ h →
    (∀ᵐ p ∂X.μ.prod ν, Converges (shortTest X D i h p.1 p.2)) ∧
    ∀ᵐ y ∂X.μ, ∃ c : ℂ, (∀ᵐ z ∂ν, Tendsto (avg (shortTest X D i h y z)) atTop (𝓝 c)) ∧
      (y ∈ matchSet X D ν → power (X.T i) h y ∈ matchSet X D ν → c = moment D ν)

/-- (6.15), including the universal tests preceding the return identity.
Neither a sequence of approximants nor a selection function is an input. -/
def claimAllreturn : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → P.{u} (k - 1) →
    ∀ {Y : Type u} [MeasurableSpace Y] (X : System k Y) (i : Fin k), ∀ᵐ y ∂X.μ,
      ∀ D : Finset ℤ, D.Nonempty → ∃ r : ℤ → ℂ,
        (∀ h, h ≠ 0 → Tendsto (avg (ratioWord X D i h y)) atTop (𝓝 (r h)) ∧
          ∀ ν, MixingSignLaw ν → ∀ᵐ z ∂ν,
            Tendsto (avg (shortTest X D i h y z)) atTop (𝓝 (r h * moment D ν))) ∧
        (gap (X.product y) allMatching = 0 →
          ∃ m : ℝ, Tendsto (avg (momentWord X D y)) atTop (𝓝 (m : ℂ)) ∧
            ∀ h, h ≠ 0 → ∀ m' : ℂ,
              Tendsto (avg (momentWord X D (power (X.T i) h y))) atTop (𝓝 m') →
              m' = r h * m)

/-- Combined consequence following Theorem 6.9. Embedding plus intertwining
expresses conjugacy onto the image. The gap is asserted separately for each product. -/
def claimResidualCodes : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ᶠ K' in residual ↥(residualClass d),
    let K := K'.val
    ∃ ν : Measure (Points K), UniqueLaw (advance K 1) ν ∧
      ∀ f : C(Points K, Bool), Nonconstant f →
        let ν' := ν.map (coding K f)
        Topology.IsEmbedding (coding K f) ∧
        Function.Semiconj (coding K f) (advance K 1) (shift 1) ∧
        MixingSignLaw ν' ∧ (∀ k : ℕ, 1 ≤ k → ParityDiagonal k ν') ∧
        (∃ G : Set (Points K), Dense G ∧ IsGδ G ∧ ∀ a ∈ G, Generic ν' (coding K f a) ∧
          ∀ᵐ z ∂ν', lowerDistance (signs (coding K f a)) (signs z) = 0) ∧
        (∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} (X : System k Y), 1 ≤ k →
          ∀ᵐ y ∂X.μ, 0 < gap (X.product y) (matching ν'))

/-! Pairing across an axis. This is the algebraic compatibility step in 6.1. -/

def toggle (i : Fin k) (w : Fin k → Bool) : Fin k → Bool :=
  fun j => if j = i then !w j else w j

@[simp] theorem toggle_twice (i : Fin k) (w : Fin k → Bool) :
    toggle i (toggle i w) = w := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem toggle_even (i : Fin k) (w : Fin k → Bool) :
    evenCorner (toggle i w) ↔ ¬ evenCorner w := by
  have hsum : (∑ j ∈ Finset.univ.erase i, (toggle i w j).toNat) =
      ∑ j ∈ Finset.univ.erase i, (w j).toNat := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [toggle, (Finset.mem_erase.mp hj).1]
  simp only [evenCorner, decide_eq_true_eq]
  rw [← Finset.add_sum_erase Finset.univ (fun j => (toggle i w j).toNat) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => (w j).toNat) (Finset.mem_univ i), hsum]
  have hi : toggle i w i = !w i := by simp [toggle]
  rw [hi]
  cases w i <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;>
    omega

theorem paired_products (i : Fin k) (F : (Fin k → Bool) → ℂ)
    (hF : ∀ w, F w = F (toggle i w)) :
    (∏ w with evenCorner w, F w) = ∏ w with ¬ evenCorner w, F w := by
  apply Finset.prod_bij (fun w _ => toggle i w)
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _, fun h => (toggle_even i w).mp h hw.2⟩
  · intro w _ v _ h
    simpa using congrArg (toggle i) h
  · intro v hv
    exact ⟨toggle i v, by simpa [toggle_even] using hv, toggle_twice i v⟩
  · intro w _
    exact hF w

/-- An arbitrary product of factors omitting their respective axes is compatible.
No entry needs to be nonzero, and the selected pairs of values can be in either order. -/
theorem compatible_of_omitted_axes (z : Grid k m R)
    (F : Fin k → Vertex k m → Seq)
    (omits : ∀ i v v', (∀ j, j ≠ i → v j = v' j) → F i v = F i v')
    (factor : ∀ v n, raw (z v) n = ∏ i, F i v n) : Compatible z := by
  intro a n
  simp only [factor]
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ.filter
    (fun w : Fin k → Bool => ¬ evenCorner w))]
  apply Finset.prod_congr rfl
  intro i _
  apply paired_products i
  intro w
  apply congrFun
  apply omits
  intro j hj
  simp [toggle, hj]

theorem compatible_shift (t : ℤ) (z : Grid k m R) (h : Compatible z) :
    Compatible (together t z) := fun a n => h a (t + n)

theorem isClosed_compatible : IsClosed {z : Grid k m R | Compatible z} := by
  simp only [Compatible, Set.ofPred_forall]
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro n
  apply isClosed_eq <;> unfold raw <;> fun_prop

theorem compatible_diagonal (i₀ : Fin k) (z : Word R) :
    Compatible (k := k) (m := m) (fun _ => z) := by
  apply compatible_of_omitted_axes _ (fun i _ n => if i = i₀ then raw z n else 1)
  · intro i v v' _
    rfl
  · intro v n
    simp

/-- In particular the class of couplings tested by the grid criteria is inhabited
for every stationary probability and every grid with at least one axis. -/
theorem diagonal_coupling (i₀ : Fin k) (γ : Measure (Word R)) (hγ : Stationary (shift 1) γ) :
    Coupling γ (γ.map (fun z (_ : Vertex k m) => z)) := by
  let Δ : Word R → Grid k m R := fun z _ => z
  have hd : Measurable Δ := measurable_pi_iff.mpr fun _ => measurable_id
  have hs : Measurable (together (I := Vertex k m) (A := Disk R) 1) :=
    measurable_pi_iff.mpr fun i => (measurable_shift 1).comp (measurable_pi_apply i)
  let _ := hγ.1
  change Coupling γ (γ.map Δ)
  have hp : IsProbabilityMeasure (γ.map Δ) := by
    constructor
    rw [Measure.map_apply hd MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine ⟨⟨hp, hs, ?_⟩, ?_, ?_⟩
  · rw [Measure.map_map hs hd]
    change γ.map (Δ ∘ shift 1) = _
    rw [← Measure.map_map hd (measurable_shift _), hγ.2.map_eq]
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hd]
    exact Measure.map_id
  · rw [ae_map_iff hd.aemeasurable isClosed_compatible.measurableSet]
    exact Eventually.of_forall fun z => compatible_diagonal i₀ z

end StationaryWords.Words
