-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import Mathlib

@[expose] public section
noncomputable section
namespace StationaryWords.Walks

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

theorem fair_marginal {I : Type*} (i : I) :
    (fair I).map (fun d => d i) = uniformOn Set.univ :=
  Measure.infinitePi_map_eval (fun _ : I => uniformOn (Set.univ : Set Bool)) i

@[simp] theorem position_zero {G : Type*} [AddCommGroup G] (c : Increments G) :
    position c 0 = 0 := by simp [position]

theorem position_succ {G : Type*} [AddCommGroup G] (c : Increments G) (n : ℕ) :
    position c (n+1) = position c n + c n := by
  simp [position, Finset.sum_range_succ]

theorem measurable_readScenery : Measurable readScenery := by
  have he : Measurable (fun p : (ℤ → Bool) × ℤ => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  apply Measurable.of_eval
  intro t
  have hp : Measurable (fun c : Increments ℤ => positionZ c t) := by
    cases t <;> simp only [positionZ, position] <;> fun_prop
  exact he.comp (measurable_snd.prodMk (hp.comp measurable_fst))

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
