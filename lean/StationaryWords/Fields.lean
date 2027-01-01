-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import Mathlib

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

/-! Section 3. Integers index spatial displacements, including negative allowed steps.
Natural-number averages and paths use times 1 through N. Coordinates are zero-based
in Lean, with weights 1 through k in the linear form. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {k : ℕ}

@[fun_prop] theorem measurable_sign : Measurable sign := measurable_of_countable _

@[fun_prop] theorem measurable_X (A : Sites k) : Measurable (X A) := by
  unfold X
  fun_prop

theorem layer_vertex (u : Site k) (n : ℤ) (i : Fin k) :
    layer (vertex u n i) = layer u + n := by
  simp [layer, vertex, axis, Finset.sum_add_distrib, Pi.single_apply]

theorem vertex_injective (u : Site k) {n : ℤ} (hn : n ≠ 0) :
    Function.Injective (vertex u n) := by
  intro i j heq
  by_contra hij
  have hi := congrFun (add_left_cancel heq : axis i n = axis j n) i
  simp [axis, hij, hn] at hi

theorem corner_card (u : Site k) {n : ℤ} (hn : n ≠ 0) : (corner u n).card = k := by
  simp [corner, Finset.card_image_of_injective _ (vertex_injective u hn)]

theorem Y_eq_prod (u : Site k) {n : ℤ} (hn : n ≠ 0) (y : Field k) :
    Y u n y = ∏ i, sign (y (vertex u n i)) := by
  rw [Y, X, corner, Finset.prod_image (vertex_injective u hn).injOn]

theorem disjoint_corners (u : Site k) {n m : ℤ} (hne : n ≠ m) :
    Disjoint (corner u n) (corner u m) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨j, _, h⟩ := Finset.mem_image.mp ht'
  have hs := congrArg layer h
  simp only [layer_vertex, add_right_inj] at hs
  exact hne hs.symm

theorem allowed_ne_zero {q : ℕ} (hq : 3 ≤ q) {n : ℤ} (hn : Allowed q n) : n ≠ 0 := by
  intro h
  subst n
  change (0 : ℤ) % q = 1 % (q : ℤ) at hn
  rw [Int.zero_emod, Int.emod_eq_of_lt (by norm_num) (by omega)] at hn
  contradiction

theorem two_other_indices (hk : 3 ≤ k) (a : Fin k) :
    ∃ i j : Fin k, a ≠ i ∧ a ≠ j ∧ i ≠ j := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  by_cases hi : a = i
  · exact ⟨j, l, by simp [hi, i, j, l]⟩
  by_cases hj : a = j
  · exact ⟨i, l, by simp [hj, i, j, l]⟩
  exact ⟨i, j, hi, hj, by simp [i, j]⟩

theorem corner_unique (hk : 3 ≤ k) {u v : Site k} {n m : ℤ} (hn : n ≠ 0)
    (he : corner u n = corner v m) : u = v ∧ n = m := by
  have lift (i : Fin k) : ∃ j, vertex v m j = vertex u n i := by
    have hi : vertex u n i ∈ corner u n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [he] at hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact ⟨j, hj⟩
  have huv : u = v := by
    funext a
    obtain ⟨i, j, hai, haj, hij⟩ := two_other_indices hk a
    obtain ⟨b, hb⟩ := lift i
    obtain ⟨c, hc⟩ := lift j
    have hbc : b ≠ c := by
      rintro rfl
      exact hij (vertex_injective u hn (hb.symm.trans hc))
    by_cases hab : a = b
    · have hac : a ≠ c := hab.symm ▸ hbc
      simpa [vertex, axis, haj, hac] using (congrFun hc a).symm
    · simpa [vertex, axis, hai, hab] using (congrFun hb a).symm
  obtain ⟨j, hj⟩ := lift ⟨0, by omega⟩
  exact ⟨huv, by simpa [layer_vertex, huv] using (congrArg layer hj).symm⟩

theorem X_sq (A : Sites k) (y : Field k) : X A y ^ 2 = 1 := by
  have h (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
  simp [X, ← Finset.prod_pow, h]

theorem doubled_product (A : Sites k) (y : Field k) :
    (∏ t ∈ A, X A (shift t y)) = ∏ t ∈ A, sign (y (t + t)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hins (t : Site k) :
        X (insert a A) (shift t y) = sign (y (t + a)) * X A (shift t y) := by
      rw [X, Finset.prod_insert ha]
      rfl
    simp_rw [hins]
    rw [Finset.prod_mul_distrib, ih]
    have hs : (∏ t ∈ A, sign (y (t + a))) = X A (shift a y) := by
      simp [X, shift, add_comm]
    rw [hs]
    calc
      _ = sign (y (a + a)) * (∏ t ∈ A, sign (y (t + t))) * X A (shift a y) ^ 2 := by ring
      _ = _ := by rw [X_sq, mul_one]

theorem gram_diag {μ : Law k} [IsProbabilityMeasure μ] (A : Sites k) :
    (∫ y, X A y * X A y ∂μ) = 1 := by
  simp [← pow_two, X_sq]

theorem iid_fair (A : Sites k) : FairOn (iid k) A := by
  intro σ
  unfold iid pattern
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [fair, uniformOn_univ]
  simp

theorem iid_stationary (k : ℕ) : Stationary (iid k) := by
  refine ⟨by unfold iid; infer_instance, fun u => ⟨by unfold shift; fun_prop, ?_⟩⟩
  let e := (Equiv.addLeft u).symm
  have ht : shift u = ⇑(e.piCongrLeft (fun _ => Bool)) := by
    funext y t
    obtain ⟨s, rfl⟩ := e.surjective t
    rw [Equiv.piCongrLeft_apply_apply]
    simp [shift, e]
  rw [ht]
  exact Measure.infinitePi_map_piCongrLeft (fun _ => fair) e

theorem iid_momentField (k q : ℕ) : MomentField q (iid k) :=
  ⟨iid_stationary k, fun A _ => iid_fair A, fun A _ h => (h (iid_fair A)).elim⟩

theorem gram_same_start {μ : Law k} (h : Stationary μ) (u : Site k)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) :
    gram μ (corner u n) (corner u m) = gamma μ n m := by
  have hp := h.2 u
  unfold gamma gram
  have hg : Measurable (fun y => X (corner (0 : Site k) n) y * X (corner 0 m) y) := by fun_prop
  conv_rhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with y
  change Y u n y * Y u m y = Y 0 n (shift u y) * Y 0 m (shift u y)
  simp [Y_eq_prod _ hn, Y_eq_prod _ hm, vertex, shift]

theorem aux_probability (p : Params k) : IsProbabilityMeasure (auxLaw k p.q) := by
  have : NeZero p.q := ⟨by have := p.hk; have := p.hq; omega⟩
  unfold auxLaw iid
  infer_instance

theorem pairKey_swap (q : ℕ) (a b : Fin k) (t : Site k) :
    pairKey q a b t = pairKey q b a t := by
  simp only [pairKey, min_comm a b, max_comm a b]

theorem pairKey_eq_iff {q : ℕ} (hq : 0 < q) {a b : Fin k} (hab : a < b)
    (s t : Site k) :
    pairKey q a b s = pairKey q a b t ↔
      ∃ z : ℤ, s - t = axis a (z * q) - axis b (z * q) := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have exch (x y z w : Site k) (h : x - y = z - w) : x - z = y - w := by
    apply sub_eq_zero.mp
    calc
      _ = (x - y) - (z - w) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have vsub (r w : ℤ) :
      axis a ((r - w) * q) - axis b ((r - w) * q) =
        (axis a (r * q) - axis b (r * q)) - (axis a (w * q) - axis b (w * q)) := by
    ext i
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [axis, ha, hb, hab.ne, hab.ne', sub_mul]
    ring
  simp only [pairKey, min_eq_left hab.le, max_eq_right hab.le, Prod.mk.injEq, true_and]
  constructor
  · intro h
    refine ⟨s a / q - t a / q, ?_⟩
    rw [vsub]
    exact exch _ _ _ _ h
  · rintro ⟨z, hz⟩
    have ha : s a = t a + z * q := by
      have hh := congrFun hz a
      simp [axis, hab.ne] at hh
      omega
    have he : s a / q - t a / q = z := by
      rw [ha, Int.add_mul_ediv_right _ _ hq']
      ring
    apply exch
    rw [hz, ← vsub, he]

theorem axialKey_vertex (u : Site k) (i : Fin k) (n : ℤ) :
    axialKey i (vertex u n i) = axialKey i u := by
  simp only [axialKey, Prod.mk.injEq, true_and]
  funext j
  by_cases h : j = i <;> simp [h, vertex, axis]

theorem axialKey_eq_iff (a : Fin k) (s t : Site k) :
    axialKey a s = axialKey a t ↔ ∃ n, s = vertex t n a := by
  constructor
  · intro h
    refine ⟨s a - t a, ?_⟩
    ext i
    by_cases hi : i = a
    · simp [hi, vertex, axis]
    · have h' := congrFun (congrArg Prod.snd h) i
      simpa [axialKey, vertex, axis, hi] using h'
  · rintro ⟨n, rfl⟩
    exact axialKey_vertex _ _ _

theorem axialKey_injective_on_layer {s t : Site k} (a : Fin k) (hl : layer s = layer t)
    (he : axialKey a s = axialKey a t) : s = t := by
  obtain ⟨n, rfl⟩ := (axialKey_eq_iff _ _ _).mp he
  rw [layer_vertex] at hl
  have hn : n = 0 := by omega
  simp [vertex, hn, axis]

theorem measurable_selected (p : Params k) (t : Site k) (a : Fin k) :
    Measurable (fun x : Source k p.q => selectedValue p x.1.1 x.1.2 x.2 t a) := by
  unfold selectedValue
  dsimp only
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      measurable_const measurable_const
  · fun_prop
  · fun_prop

theorem measurable_sample (p : Params k) :
    Measurable (fun x : Source k p.q => sample p x.1.1 x.1.2 x.2) := by
  apply Measurable.of_eval
  intro t
  have hm : Measurable (fun x : Source k p.q × Fin p.q =>
      selectedValue p x.1.1.1 x.1.1.2 x.1.2 t (label p x.2 t)) :=
    measurable_from_prod_countable_left (fun c => measurable_selected p t (label p c t))
  have hs := hm.comp (show Measurable (fun x : Source k p.q => (x, x.2.1 (layer t))) by
    fun_prop)
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (Measurable.ite (measurableSet_lt measurable_const hs) measurable_const measurable_const)
    (by fun_prop)

theorem flatLaw_probability (p : Params k) (ν : Measure (Base k)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (flatLaw p ν) := by
  have := aux_probability p
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  constructor
  rw [flatLaw, Measure.map_apply (measurable_sample p) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem entropy_dirac {Ω α : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype α] (x : Ω) (f : Ω → α) : entropy (Measure.dirac x) f = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : f x = a <;>
    simp [measureReal_def, Measure.dirac_apply, Set.indicator, h]

theorem ones_input (k : ℕ) : InputLaw (Measure.dirac (1 : Base k)) := by
  refine ⟨inferInstance, fun t => ⟨by unfold baseShift; fun_prop, ?_⟩, ?_, ?_⟩
  · have hm : Measurable (baseShift t) := by unfold baseShift; fun_prop
    simp [hm, show baseShift t 1 = 1 from rfl]
  · simp
  · intro d f _
    simp [entropyRate, entropy_dirac]

theorem flat_witness (p : Params k) :
    ∃ μ : Law k, IsProbabilityMeasure μ ∧ FromConstruction p.q μ :=
  ⟨flatLaw p (Measure.dirac 1), flatLaw_probability _ _, p, Measure.dirac 1,
    rfl, ones_input k, rfl⟩

theorem measurable_parities (q : ℕ) (u : Site k) : Measurable (parities q u) :=
  Measurable.of_eval (fun n => measurable_X (corner u n.val))

theorem block_card (j : ℕ) : (block j).card = 2 ^ j := by
  simp [block, pow_succ, Nat.mul_two]

theorem occupation_attained (u : Path k) (j : ℕ) {δ : ℝ} (hδ : δ ≤ 1) :
    ∃ F : Sites k, F.card = occupation u j δ ∧ δ * 2 ^ j ≤ (visits u j F : ℝ) := by
  refine Nat.sInf_mem (s := {m | ∃ F : Sites k, F.card = m ∧ δ * 2 ^ j ≤ (visits u j F : ℝ)}) ?_
  refine ⟨_, (block j).image u, rfl, ?_⟩
  have h : visits u j ((block j).image u) = 2 ^ j := by
    rw [visits, Finset.filter_true_of_mem (fun n hn => Finset.mem_image_of_mem u hn), block_card]
  rw [h]
  push_cast
  exact mul_le_of_le_one_left (by positivity) hδ

def skew (i : Fin k) (x : Increments k × Field k) : Increments k × Field k :=
  (next x.1, shift (axis i 1 + x.1 0) x.2)

def skewBack (i : Fin k) (x : Increments k × Field k) : Increments k × Field k :=
  ((fun j => x.1 (j - 1)), shift (-(axis i 1 + x.1 (-1))) x.2)

theorem skew_leftInverse (i : Fin k) : Function.LeftInverse (skewBack i) (skew i) := by
  intro x
  apply Prod.ext
  · funext j
    simp [skew, skewBack, next]
  · funext t
    simp [skew, skewBack, next, shift]
    apply congrArg x.2
    abel

theorem skew_rightInverse (i : Fin k) : Function.RightInverse (skewBack i) (skew i) := by
  intro x
  apply Prod.ext
  · funext j
    simp [skew, skewBack, next]
  · funext t
    simp [skew, skewBack, shift]
    apply congrArg x.2
    abel

/-- Measure preservation for the commuting skew products of lines 701–712. -/
def claimSkewPreserving : Prop :=
  ∀ (k : ℕ) (μ : Law k) (ρ : Measure (Increments k)), Stationary μ →
    StationaryIncrements ρ → ∀ i : Fin k,
      MeasurePreserving (skew i) (ρ.prod μ) (ρ.prod μ) ∧ Measurable (skewBack i)

theorem skew_commute (i j : Fin k) : Function.Commute (skew i) (skew j) := by
  intro x
  simp only [skew]
  congr 1
  funext t
  apply congrArg x.2
  abel

theorem skew_iterate (i : Fin k) (x : Increments k × Field k) (n : ℕ) :
    ((skew i)^[n] x).1 = (fun j => x.1 (j + n)) ∧
    ((skew i)^[n] x).2 = shift (vertex (walk x.1 n) n i) x.2 := by
  induction n with
  | zero =>
    simp [walk, vertex, axis]
    funext t
    simp [shift]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [skew, ih.1, ih.2, Nat.cast_succ]
    constructor
    · funext j
      apply congrArg x.1
      omega
    · funext t
      apply congrArg x.2
      simp only [zero_add, vertex, walk, Finset.sum_range_succ]
      have ha : axis i ((n : ℤ) + 1) = axis i n + axis i 1 := by
        ext j
        by_cases h : j = i <;> simp [axis, h]
      rw [ha]
      abel

/-! Properties of the laws in Theorems 3.5 and 3.8. -/

def FreeErgodic (μ : Law k) : Prop :=
  Stationary μ ∧ (∀ᵐ y ∂μ, ∀ t, shift t y = y → t = 0) ∧
    ∀ E : Set (Field k), MeasurableSet E →
      (∀ t, shift t ⁻¹' E =ᵐ[μ] E) → μ E = 0 ∨ μ E = 1

/-- The real cube formula of GoelFlat §10.1. Directions are stored outermost
first. Appending one cube direction to a product doubles its vertex factors. -/
def CubeMean (μ : Law k) : List (Site k) → (Field k → ℝ) → ℝ → Prop
  | [], f, z => (∫ y, f y ∂μ) = z
  | v :: vs, f, z => ∃ g : ℕ → ℝ,
      (∀ n, 0 < n → CubeMean μ vs (fun y => f y * f (shift (n • v) y)) (g n)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, g n) / N) atTop (𝓝 z)

def boxDirections (i : Fin k) (c : ℕ) : List (Site k) :=
  List.replicate c (axis i 1) ++
    (((List.finRange k).erase i).map fun j => axis j 1 - axis i 1).reverse

def VanishingBoxes (μ : Law k) : Prop :=
  ∀ (i : Fin k) (c : ℕ), 0 < c →
    CubeMean μ (boxDirections i c) (fun y => sign (y 0)) 0

/-! The two-corner estimates following GoelFlat Theorem 10.1.
At time zero the slot product retains multiplicities. -/

def integerMean (f : ℤ → ℝ) (a : ℤ) (L : ℕ) : ℝ :=
  (∑ n ∈ Finset.range L, f (a + n)) / L

def upperMean (f : ℤ → ℝ) : ℝ :=
  limsup (fun L => ⨆ a, integerMean f a L) atTop

def slotProduct (y : Field k) (n : ℤ) : ℝ := ∏ i, sign (y (axis i n))

def correlation (μ : Law k) (n m : ℤ) : ℝ :=
  |∫ y, slotProduct y n * slotProduct y m ∂μ| ^ 2

/-- Joint names of a stationary extension, the other input functions and the
test. The i-th auxiliary input is ignored. -/
abbrev Extension (k : ℕ) := Field k × (Fin k → Site k → ℂ) × (Site k → ℂ)

def extShift (u : Site k) (x : Extension k) : Extension k :=
  (shift u x.1, (fun i t => x.2.1 i (u + t)), fun t => x.2.2 (u + t))

def TestLaw (μ : Law k) (ν : Measure (Extension k)) : Prop :=
  IsProbabilityMeasure ν ∧ ν.map Prod.fst = μ ∧
    (∀ t, MeasurePreserving (extShift t) ν ν) ∧
    (∀ᵐ x ∂ν, ∀ i, ‖x.2.1 i 0‖ ≤ 1) ∧
    Integrable (fun x => ‖x.2.2 0‖ ^ 2) ν ∧ (∫ x, ‖x.2.2 0‖ ^ 2 ∂ν) ≤ 1

def testProduct (i : Fin k) (x : Extension k) (n : ℤ) : ℂ :=
  (sign (x.1 (axis i n)) : ℂ) * ∏ j ∈ Finset.univ.erase i, x.2.1 j (axis j n)

def diffProduct : List ℤ → (ℤ → ℂ) → ℤ → ℂ
  | [], f => f
  | h :: hs, f => fun n => diffProduct hs f (n + h) * star (diffProduct hs f n)

def testCorrelation (ν : Measure (Extension k)) (i : Fin k) (hs : List ℤ) (n : ℤ) : ℝ :=
  ‖∫ x, x.2.2 0 * diffProduct hs (testProduct i x) n ∂ν‖ ^ 2

def worstTest (μ : Law k) (i : Fin k) (hs : List ℤ) : ℝ :=
  limsup (fun L : ℕ => ⨆ (a : ℤ) (ν : Measure (Extension k)) (_ : TestLaw μ ν),
    integerMean (testCorrelation ν i hs) a L) atTop

def iteratedUpperMean : ℕ → (List ℤ → ℝ) → ℝ
  | 0, f => f []
  | s + 1, f => upperMean (fun h => iteratedUpperMean s (fun hs => f (h :: hs)))

def CorrelationEstimates (μ : Law k) : Prop :=
  Tendsto (fun L => ⨆ (a : ℤ) (m : ℤ), integerMean (fun n => correlation μ n m) a L) atTop (𝓝 0) ∧
  upperMean (fun b => upperMean (fun n => correlation μ (n + b) n)) = 0 ∧
  ∀ (i : Fin k) (s : ℕ), iteratedUpperMean s (worstTest μ i) = 0

def FixedZero (y : Field k) : Prop := ∀ v, Cancels 1 (fun _ => v) y

theorem measurable_planeNames (d : Fin k → ℤ) : Measurable (planeNames d) := by
  unfold planeNames
  fun_prop

theorem planeLaw_probability (d : Fin k → ℤ) (π : Measure Plane) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (planeLaw d π) := by
  constructor
  rw [planeLaw, Measure.map_apply (measurable_planeNames d) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem form_vertex (d : Fin k → ℤ) (u : Site k) (n : ℤ) (i : Fin k) :
    form d (vertex u n i) = form d u + d i * n := by
  simp [form, vertex, axis, Pi.single_apply, mul_add, Finset.sum_add_distrib]

theorem plane_product (d : Fin k → ℤ) (x : Fin k → Plane) {u : Site k}
    (hu : layer u = 0) (n : ℤ) :
    originalProduct (planeNames d x) u n = ∏ i, sign (x i (form d u, n)) := by
  simp [originalProduct, planeNames, layer_vertex, form_vertex, hu]

def direction (hk : 3 ≤ k) : Site k :=
  axis ⟨1, by omega⟩ 1 - axis ⟨0, by omega⟩ 1

def along (hk : 3 ≤ k) (a : ℕ → ℕ) : Path k := fun n => a n • direction hk

def Successive (a : ℕ → ℕ) : Prop :=
  a 1 = 0 ∧ (∀ n, 0 < n → a (n + 1) = a n ∨ a (n + 1) = a n + 1) ∧
    ∀ j : ℕ, a (2 ^ (j + 1)) = a (2 ^ (j + 1) - 1) + 1

def LogBlocks (a : ℕ → ℕ) : Prop :=
  Successive a ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    (((block j).image a).card : ℝ) ≤ C * Real.log (j + 2)

/-- The explicit choice in lines 549–551. -/
def claimLogExample : Prop :=
  ∃ a : ℕ → ℕ, LogBlocks a ∧ EvenBlocks a ∧
    ∀ j, ((block j).image a).card = ⌈Real.log (j + 2)⌉₊

def prescribed (q : ℕ) (h : ℝ) (μ : Law k) : Prop :=
  FromConstruction q μ ∧ FreeErgodic μ ∧ entropyRate μ id = h ∧ VanishingBoxes μ ∧
    CorrelationEstimates μ

/-- Theorem 3.5 (movingdivergence). The same witness also satisfies 3.6. -/
def claimMovingdivergence : Prop :=
  ∀ (k q : ℕ) (hk : 3 ≤ k), k ≤ q → ∀ h : ℝ, h ∈ Set.Ico 0 (Real.log 2) →
    ∀ a, LogBlocks a → ∃ μ : Law k,
      PlaneConstruction q h (fun i => (i.val : ℤ) + 1) μ ∧ prescribed q h μ ∧
      (∀ᵐ y ∂μ, FixedZero y ∧ Diverges (along hk a) y) ∧ StationaryCancellation μ

/-- Lines 751–764. Agreement off a density-zero set has probability zero. -/
def claimNoStationaryTracking : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k) (a : ℕ → ℕ), LogBlocks a →
    ∀ ρ : Measure (Increments k), StationaryIncrements ρ →
      ∀ᵐ c ∂ρ, ¬ Tendsto (fun N : ℕ =>
        (((Finset.Icc 1 N).filter fun n => walk c n ≠ along hk a n).card : ℝ) / N) atTop (𝓝 0)

open scoped Classical in
def FrequentStarts (q : ℕ) (u : Path k) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ {v : Site k | ∃ N : ℕ, 0 < N ∧
    δ * N ≤ (((Finset.Icc 1 N).filter fun n => u n = v ∧ Allowed q n).card : ℝ)}.Infinite

open scoped Classical in
def sparseIndex (S : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun j => j ∈ S ∧ 2 ^ j ≤ n).card

/-- Lines 867–870 and 942–946. Start at zero at time 1, moving at precisely
the chosen later dyadic boundaries. -/
def claimSparseExample : Prop :=
  ∀ (k q : ℕ) (hk : 3 ≤ k), k ≤ q → ∀ S : Set ℕ, S.Infinite →
    InLayer (along hk (sparseIndex S)) ∧ FrequentStarts q (along hk (sparseIndex S))

def MeanSquareZero (μ : Law k) (u : Path k) : Prop :=
  Tendsto (fun N => ∫ y, ‖movingAvg 1 u y N‖ ^ 2 ∂μ) atTop (𝓝 0)

/-- Theorem 3.8 (sparsemoves), including the subsequent assertion on increments. -/
def claimSparsemoves : Prop :=
  ∀ (k q : ℕ), 3 ≤ k → k ≤ q → ∀ (u : Path k), InLayer u → FrequentStarts q u →
    ∀ h : ℝ, h ∈ Set.Ico 0 (Real.log 2) → ∃ μ : Law k,
      (∃ d, Function.Injective d ∧ PlaneConstruction q h d μ) ∧ prescribed q h μ ∧
      (∀ᵐ y ∂μ, FixedZero y ∧ Diverges u y) ∧ MeanSquareZero μ u ∧ StationaryCancellation μ

end StationaryWords.Fields
