-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
public import StationaryWords.FairMoment
public import StationaryWords.MissedColor
public import StationaryWords.MissedCylinder
public import StationaryWords.MissedLists
public import StationaryWords.MissedMultiplicity
public import StationaryWords.MissedPolynomialGeometry

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory Filter
open scoped ENNReal Topology

/-! Theorem 3.3. The measure in the exponential estimate can already be
restricted to a parity event. All multipliers are measurable for the smaller
sigma algebra m. No conditioning on individual sequences is needed. -/

namespace Missed

variable {k q N B D : ℕ} {μ : Law k} {m : MeasurableSpace (Field k)}

private theorem abs_X (A : Sites k) (y : Field k) : |X A y| = 1 := by
  rcases sq_eq_one_iff.mp (X_sq A y) with h | h <;> simp [h]

private theorem integral_weight_zero [IsFiniteMeasure μ]
    (hm : m ≤ (MeasurableSpace.pi : MeasurableSpace (Field k))) (A : Sites k)
    (hz : ∀ s, MeasurableSet[m] s → (∫ y in s, X A y ∂μ) = 0)
    {f : Field k → ℝ} (hf : Measurable[m] f)
    (hi : Integrable (fun y => f y * X A y) μ) :
    (∫ y, f y * X A y ∂μ) = 0 := by
  have hx : Integrable (X A) μ := (integrable_const (μ := μ) (1 : ℝ)).mono'
    (measurable_X A).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_X])
  have hc : (fun _ => (0 : ℝ)) =ᵐ[μ] μ[X A | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (μ := μ) hm hx ?_ ?_ ?_
    · exact fun _ _ _ => integrable_zero _ _ _
    · intro s hs _
      rw [hz s hs, integral_zero]
    · exact aestronglyMeasurable_const
  have hp := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hi hx
  change (∫ y, (f * X A) y ∂μ) = 0
  rw [← integral_condExp hm, integral_congr_ae hp]
  simpa using integral_congr_ae (μ := μ) (f := f * μ[X A | m])
    (g := fun _ => (0 : ℝ)) (by filter_upwards [hc] with y hy; simp [← hy])

/-- All nonconstant products within a color have zero integral on every
event of the smaller sigma algebra. -/
private def Centered (μ : Law k) (m : MeasurableSpace (Field k))
    (A : Fin N → Sites k) (S : Finset (Fin N)) : Prop :=
  (S : Set (Fin N)).PairwiseDisjoint A ∧
    ∀ T ⊆ S, T.Nonempty → ∀ s, MeasurableSet[m] s →
      (∫ y in s, X (T.biUnion A) y ∂μ) = 0

/-- Normalized exponential product for a single color. -/
private def tilt (A : Fin N → Sites k) (w : Fin N → Field k → ℝ)
    (S : Finset (Fin N)) (y : Field k) : ℝ :=
  ∏ j ∈ S, (Real.tanh (w j y) * X (A j) y + 1)

private theorem tilt_integral [IsFiniteMeasure μ]
    (hm : m ≤ (MeasurableSpace.pi : MeasurableSpace (Field k)))
    {A : Fin N → Sites k} {S : Finset (Fin N)} (hc : Centered μ m A S)
    {w : Fin N → Field k → ℝ} (hw : ∀ j, Measurable[m] (w j)) :
    Integrable (tilt A w S) μ ∧ (∫ y, tilt A w S y ∂μ) = μ.real Set.univ := by
  let f (T : Finset (Fin N)) (y : Field k) := ∏ j ∈ T, Real.tanh (w j y)
  let g (T : Finset (Fin N)) (y : Field k) := f T y * X (T.biUnion A) y
  have hfm (T) : Measurable[m] (f T) := by
    simp only [f, Real.tanh_eq_sinh_div_cosh]
    fun_prop
  have hgi (T) : Integrable (g T) μ := by
    have h : Measurable[MeasurableSpace.pi] (g T) := ((hfm T).mono hm le_rfl).mul (measurable_X _)
    refine (integrable_const (μ := μ) (1 : ℝ)).mono' h.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    unfold g
    rw [Real.norm_eq_abs, abs_mul, abs_X, mul_one]
    unfold f
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => (Real.abs_tanh_lt_one _).le)
  have hexp : tilt A w S = fun y => ∑ T ∈ S.powerset, g T y := by
    funext y
    unfold tilt
    rw [Finset.prod_add (fun j => Real.tanh (w j y) * X (A j) y) (fun _ => 1)]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hd : (T : Set (Fin N)).PairwiseDisjoint A :=
      fun _ hi _ hj => hc.1 (Finset.mem_powerset.mp hT hi) (Finset.mem_powerset.mp hT hj)
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, g, f, X,
      Finset.prod_biUnion hd]
  rw [hexp]
  refine ⟨integrable_finsetSum _ (fun T _ => hgi T), ?_⟩
  rw [integral_finsetSum _ (fun T _ => hgi T), Finset.sum_eq_single ∅]
  · simp [g, f, X]
  · intro T hT hne
    exact integral_weight_zero hm _ (hc.2 T (Finset.mem_powerset.mp hT)
      (Finset.ne_empty_iff_nonempty.mp hne)) (hfm T) (hgi T)
  · simp

private theorem tilt_factor_le (A : Sites k) (y : Field k) (w r : ℝ)
    (hw : |w| ≤ |r|) :
    Real.exp (w * X A y - r ^ 2 / 2) ≤ Real.tanh w * X A y + 1 := by
  have he : Real.tanh w * X A y + 1 = Real.exp (w * X A y) / Real.cosh w := by
    rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_right_comm, div_add_one (Real.cosh_pos w).ne']
    rcases sq_eq_one_iff.mp (X_sq A y) with h | h
    · rw [h, mul_one, mul_one, add_comm, Real.cosh_add_sinh]
    · rw [h, mul_neg_one, mul_neg_one, add_comm, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  rw [he, Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.cosh_pos _)
    ((Real.cosh_le_cosh.mpr hw).trans (Real.cosh_le_exp_half_sq r))

private theorem tilt_le (A : Fin N → Sites k) (w : Fin N → Field k → ℝ)
    (S : Finset (Fin N)) (y : Field k) (r : ℝ) (hw : ∀ j, |w j y| ≤ |r|) :
    Real.exp (∑ j ∈ S, (w j y * X (A j) y - r ^ 2 / 2)) ≤ tilt A w S y := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun j _ => tilt_factor_le _ _ _ _ (hw j))

private theorem exp_average {x : Fin D → ℝ} {a : ℝ}
    (h : D * a ≤ ∑ i, x i) :
    D * Real.exp a ≤ ∑ i, Real.exp (x i) := by
  have hs : ∑ i, (x i - a + 1) = ∑ i, x i - D * a + D := by
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ i, (x i - a + 1)) * Real.exp a :=
      mul_le_mul_of_nonneg_right (by rw [hs]; linarith) (Real.exp_pos a).le
    _ ≤ ∑ i, Real.exp (x i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [← Real.exp_add, sub_add_cancel] using
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x i - a)) (Real.exp_pos a).le

private def fiber (c : Fin N → Fin D) (i : Fin D) := Finset.univ.filter (fun j => c j = i)

/-- A one-sided bound. The exponentials for different colors are first
normalized separately, so the elementary exponential tangent inequality
suffices in place of Hölder. -/
private theorem real_tail [IsFiniteMeasure μ]
    (hm : m ≤ (MeasurableSpace.pi : MeasurableSpace (Field k)))
    (hD : 0 < D) {A : Fin N → Sites k} {c : Fin N → Fin D}
    (hc : ∀ i, Centered μ m A (fiber c i))
    (w : Fin N → Field k → ℝ) (hw : ∀ j, Measurable[m] (w j))
    (hb : ∀ j y, |w j y| ≤ 1) {r : ℝ} (hr : 0 < r) :
    μ.real {y | r * N ≤ ∑ j, w j y * X (A j) y} ≤
      Real.exp (-(r ^ 2 * N) / (2 * D)) * μ.real Set.univ := by
  let v (j : Fin N) (y : Field k) := r * w j y
  have hv (j) : Measurable[m] (v j) := measurable_const.mul (hw j)
  have hvb (y) (j) : |v j y| ≤ |r| := by
    rw [show v j y = r * w j y from rfl, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (hb j y)
  let F (y : Field k) := ∑ i, tilt A v (fiber c i) y
  have ht i := tilt_integral hm (hc i) hv
  have hF : Integrable F μ := integrable_finsetSum _ (fun i _ => (ht i).1)
  have hFi : (∫ y, F y ∂μ) = D * μ.real Set.univ := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => (ht i).1)]
    simp [(fun i => (ht i).2)]
  have hpos : 0 ≤ᵐ[μ] F := Eventually.of_forall fun y =>
    Finset.sum_nonneg fun i _ =>
      (Real.exp_pos _).le.trans (tilt_le A v (fiber c i) y r (hvb y))
  let a := r ^ 2 * N / (2 * D)
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hsub : {y | r * N ≤ ∑ j, w j y * X (A j) y} ⊆ {y | D * Real.exp a ≤ F y} := by
    intro y hy
    change r * N ≤ ∑ j, w j y * X (A j) y at hy
    refine (exp_average ?_).trans
      (Finset.sum_le_sum fun i _ => tilt_le A v (fiber c i) y r (hvb y))
    unfold fiber
    rw [Finset.sum_fiberwise, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [v, mul_assoc, ← Finset.mul_sum]
    have he : (D : ℝ) * a = r ^ 2 * N / 2 := by unfold a; field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hy hr.le]
  have hp := mul_meas_ge_le_integral_of_nonneg hpos hF (D * Real.exp a)
  rw [hFi] at hp
  apply (measureReal_mono hsub).trans
  rw [neg_div, Real.exp_neg, ← div_eq_inv_mul]
  apply (le_div_iff₀ (Real.exp_pos a)).mpr
  apply le_of_mul_le_mul_left _ hd
  convert hp using 1
  ring

private theorem abs_tail [IsFiniteMeasure μ]
    (hm : m ≤ (MeasurableSpace.pi : MeasurableSpace (Field k)))
    (hD : 0 < D) {A : Fin N → Sites k} {c : Fin N → Fin D}
    (hc : ∀ i, Centered μ m A (fiber c i))
    (w : Fin N → Field k → ℝ) (hw : ∀ j, Measurable[m] (w j))
    (hb : ∀ j y, |w j y| ≤ 1) {r : ℝ} (hr : 0 < r) :
    μ.real {y | r * N ≤ |∑ j, w j y * X (A j) y|} ≤
      2 * (Real.exp (-(r ^ 2 * N) / (2 * D)) * μ.real Set.univ) := by
  rw [two_mul]
  have h := real_tail hm hD hc w hw hb hr
  have hn := real_tail hm hD hc (fun j y => -w j y) (fun j => (hw j).neg)
    (fun j y => by rw [abs_neg]; exact hb j y) hr
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add h hn))
  intro y hy
  simpa only [Set.mem_union, Set.mem_ofPred_eq, neg_mul, Finset.sum_neg_distrib,
    abs_eq_max_neg, le_max_iff] using hy

private theorem complex_split {z : ℂ} {δ : ℝ} (h : δ * N ≤ ‖z‖) (hδ : 0 < δ) :
    δ / Real.sqrt 2 * N ≤ |z.re| ∨ δ / Real.sqrt 2 * N ≤ |z.im| := by
  by_contra! hsmall
  have h1 := pow_lt_pow_left₀ hsmall.1 (abs_nonneg _) (by decide : 2 ≠ 0)
  have h2 := pow_lt_pow_left₀ hsmall.2 (abs_nonneg _) (by decide : 2 ≠ 0)
  have h3 := pow_le_pow_left₀ (by positivity) h 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h3
  rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at h1 h2
  nlinarith

private theorem complex_tail [IsFiniteMeasure μ]
    (hm : m ≤ (MeasurableSpace.pi : MeasurableSpace (Field k)))
    (hD : 0 < D) {A : Fin N → Sites k} {c : Fin N → Fin D}
    (hc : ∀ i, Centered μ m A (fiber c i))
    (a : Fin N → Field k → ℂ) (ha : ∀ j, Measurable[m] (a j))
    (hb : ∀ j y, ‖a j y‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {y | δ * N ≤ ‖listSum A a y‖} ≤
      4 * Real.exp (-(δ ^ 2 * N) / (4 * D)) * μ.real Set.univ := by
  have hr : 0 < δ / Real.sqrt 2 := by positivity
  have hre := abs_tail hm hD hc (fun j y => (a j y).re) (fun j => (ha j).re)
    (fun j y => (Complex.abs_re_le_norm _).trans (hb j y)) hr
  have him := abs_tail hm hD hc (fun j y => (a j y).im) (fun j => (ha j).im)
    (fun j y => (Complex.abs_im_le_norm _).trans (hb j y)) hr
  refine (measureReal_mono ?_).trans
    (((measureReal_union_le _ _).trans (add_le_add hre him)).trans (le_of_eq ?_))
  · intro y hy
    simpa [listSum, Complex.re_sum, Complex.im_sum] using complex_split hy hδ
  · have he : -((δ / Real.sqrt 2) ^ 2 * N) / (2 * D) = -(δ ^ 2 * N) / (4 * D) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [he]
    ring

open scoped Classical in
/-- A site belongs either to its unique allowed corner through the given
start or to a singleton. This uses no selection of random signs. -/
private def groupAt (q : ℕ) (u t : Site k) : Sites k :=
  if h : ∃ n : Steps q, t ∈ corner u n.val then corner u h.choose.val else {t}

private theorem groupAt_eq {u t : Site k} {n : Steps q} (ht : t ∈ corner u n.val) :
    groupAt q u t = corner u n.val := by
  have h : ∃ n : Steps q, t ∈ corner u n.val := ⟨n, ht⟩
  rw [groupAt, dite_eq_left h]
  have he : h.choose.val = n.val := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_corners u hne) h.choose_spec ht
  rw [he]

private theorem groupAt_cases (q : ℕ) (u t : Site k) :
    groupAt q u t = {t} ∨
      ∃ n : Steps q, t ∈ corner u n.val ∧ groupAt q u t = corner u n.val := by
  unfold groupAt
  split
  · next h => exact Or.inr ⟨h.choose, h.choose_spec, rfl⟩
  · exact Or.inl rfl

private theorem groupAt_self (q : ℕ) (u t : Site k) : t ∈ groupAt q u t := by
  rcases groupAt_cases q u t with h | ⟨n, ht, h⟩
  · simp [h]
  · exact h.symm ▸ ht

private theorem groupAt_symm (q : ℕ) (u s t : Site k) (h : s ∈ groupAt q u t) :
    t ∈ groupAt q u s := by
  rcases groupAt_cases q u t with he | ⟨n, ht, he⟩
  · have : s = t := by simpa [he] using h
    exact this ▸ groupAt_self q u t
  · rw [he] at h
    rw [groupAt_eq (n := n) h]
    exact ht

private theorem groupAt_card (hk : 3 ≤ k) (hq : k ≤ q) (u t : Site k) :
    (groupAt q u t).card ≤ k := by
  rcases groupAt_cases q u t with h | ⟨n, _, h⟩
  · rw [h, Finset.card_singleton]
    omega
  · rw [h, corner_card _ (allowed_ne_zero (hk.trans hq) n.property)]

private theorem by_groups [IsFiniteMeasure μ]
    (hm : m ≤ (MeasurableSpace.pi : MeasurableSpace (Field k)))
    (hk : 3 ≤ k) (hB : 0 < B) {b : Lines k} {A : Fin N → Sites k}
    (hA : ValidList q B b A)
    (G : Site k → Sites k) (hrefl : ∀ t, t ∈ G t)
    (hsymm : ∀ s t, s ∈ G t → t ∈ G s) (hsize : ∀ t, (G t).card ≤ k)
    (hz : ∀ T : Sites k, (∀ t ∈ T, OnLines b t) →
      (∃ j, ∃ t ∈ T, ∀ s ∈ T, s ∈ G t → s ∈ A j) →
      ∀ E, MeasurableSet[m] E → (∫ y in E, X T y ∂μ) = 0)
    {a : Fin N → Field k → ℂ} (ha : ∀ j, Measurable[m] (a j))
    (hb : ∀ j y, ‖a j y‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {y | δ * N ≤ ‖listSum A a y‖} ≤
      4 * Real.exp (-(δ ^ 2 * N) / (4 * (k : ℝ) ^ 2 * B)) * μ.real Set.univ := by
  obtain ⟨c, hc⟩ := missed_color A G hrefl hsymm hsize (fun j => (hA.1 j).1) hA.2
  have hD : 0 < k ^ 2 * B := by
    have : 0 < k := by omega
    positivity
  have hcent (d) : Centered μ m A (fiber c d) := by
    have he {i : Fin N} (hi : i ∈ fiber c d) : c i = d := (Finset.mem_filter.mp hi).2
    constructor
    · intro i hi j hj hij
      exact Finset.disjoint_left.mpr fun t ht ht' =>
        hc i j ((he hi).trans (he hj).symm) hij t ht t ht' (hrefl t)
    · intro T hT hne
      apply hz
      · intro t ht
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ht
        exact (hA.1 j).2.2 t hj
      · obtain ⟨i, hi⟩ := hne
        obtain ⟨t, ht⟩ := (hA.1 i).1.1
        refine ⟨i, t, Finset.mem_biUnion.mpr ⟨i, hi, ht⟩, ?_⟩
        intro s hs hg
        obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.mp hs
        by_cases hij : i = j
        · exact hij.symm ▸ hj'
        · exact (hc i j ((he (hT hi)).trans (he (hT hj)).symm) hij t ht s hj' hg).elim
  have h := complex_tail hm hD hcent a ha hb hδ
  push_cast at h
  rw [← mul_assoc (4 : ℝ) ((k : ℝ) ^ 2)] at h
  exact h

private theorem concurrent_tail [IsProbabilityMeasure μ]
    (hk : 3 ≤ k) (hq : k ≤ q) (hB : 0 < B) {b : Lines k} {A : Fin N → Sites k}
    (hA : ValidList q B b A) {a : Fin N → Field k → ℂ} (ha : WeightsOn q b a)
    {δ : ℝ} (hδ : 0 < δ) (u : Site k) (hu : Concurrent b u)
    (hg : ConditionalGroups q μ b u) (H : Set (Steps q → ℝ)) (hH : MeasurableSet H) :
    μ.real ({y | δ * N ≤ ‖listSum A a y‖} ∩ (parities q u ⁻¹' H)) ≤
      4 * Real.exp (-(δ ^ 2 * N) / (4 * (k : ℝ) ^ 2 * B)) *
        μ.real (parities q u ⁻¹' H) := by
  let E := parities q u ⁻¹' H
  have hm := (measurable_parities q u).comap_le
  have hE : MeasurableSet E := measurable_parities q u hH
  have hrestr (s : Set (Field k)) : (μ.restrict E).real s = μ.real (s ∩ E) := by
    simp only [measureReal_def, Measure.restrict_apply' hE]
  rw [← hrestr, ← measureReal_restrict_apply_univ (μ := μ) E]
  refine by_groups hm hk hB hA (groupAt q u) (groupAt_self q u)
    (groupAt_symm q u) (groupAt_card hk hq u) ?_ (ha.2.2 u hu) ha.1 hδ
  rintro T hT ⟨j, t, ht, hpart⟩ s ⟨K, hK, rfl⟩
  rw [Measure.restrict_restrict (measurable_parities q u hK)]
  change (∫ y in parities q u ⁻¹' (K ∩ H), X T y ∂μ) = 0
  refine missed_cylinder hg T hT ⟨t, ht, ?_⟩ (K ∩ H) (hK.inter hH)
  intro n hn hsub
  have hs : corner u n.val ⊆ A j := by
    intro z hz
    exact hpart z (hsub hz) (by rw [groupAt_eq (n := n) hn]; exact hz)
  have hcard := corner_card u (allowed_ne_zero (hk.trans hq) n.property)
  exact (hA.1 j).2.1 ⟨u, n.val, n.property,
    (Finset.eq_of_subset_of_card_le hs ((hA.1 j).1.2.trans hcard.ge)).symm⟩

private theorem nonconcurrent_tail [IsProbabilityMeasure μ]
    (hk : 3 ≤ k) (hB : 0 < B) {b : Lines k} {A : Fin N → Sites k}
    (hA : ValidList q B b A) {a : Fin N → Field k → ℂ} (ha : WeightsOn q b a)
    {δ : ℝ} (hδ : 0 < δ) (hn : ¬ ∃ u, Concurrent b u)
    (hf : ∀ T : Sites k, (∀ t ∈ T, OnLines b t) → FairOn μ T) :
    μ.real {y | δ * N ≤ ‖listSum A a y‖} ≤
      4 * Real.exp (-(δ ^ 2 * N) / (4 * (k : ℝ) ^ 2 * B)) := by
  have hw (j) : Measurable[⊥] (a j) := by
    obtain ⟨z, hz⟩ := ha.2.1 hn j
    rw [show a j = (fun _ => z) from funext hz]
    exact measurable_const
  have h := by_groups (μ := μ) bot_le hk hB hA (fun t => {t})
    (fun t => Finset.mem_singleton_self t)
    (fun _ _ h => Finset.mem_singleton.mpr (Finset.mem_singleton.mp h).symm)
    (fun _ => by rw [Finset.card_singleton]; omega)
    (by
      rintro T hT ⟨_, t, ht, _⟩ s hs
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · rw [setIntegral_univ]
        exact integral_X_of_fair ⟨t, ht⟩ (hf T hT)) hw ha.1 hδ
  simpa using h

private theorem construction_params (hf : FromConstruction q μ) :
    3 ≤ k ∧ k ≤ q ∧ IsProbabilityMeasure μ := by
  obtain ⟨p, ν, rfl, hν, rfl⟩ := hf
  have := hν.1
  exact ⟨p.hk, p.hq, flatLaw_probability p ν⟩

end Missed
open Missed

/-- Both parts of Theorem 3.3, assuming Theorem 3.2. -/
theorem missedpaths_of_crosslaw (cross : claimCrosslaw) : claimMissedpaths := by
  intro k q μ hf N B b A a hB hA ha δ hδ
  obtain ⟨hk, hq, hμ⟩ := construction_params hf
  obtain ⟨hfair, hg⟩ := cross k q μ hf b
  have hcond (u) (hu : Concurrent b u) :=
    concurrent_tail hk hq hB hA ha hδ u hu (hg u hu)
  refine ⟨?_, hcond⟩
  by_cases h : ∃ u, Concurrent b u
  · obtain ⟨u, hu⟩ := h
    simpa using hcond u hu Set.univ MeasurableSet.univ
  · exact nonconcurrent_tail hk hB hA ha hδ h (hfair h)

/-- Restore an arbitrary finite prefix after applying the list estimate
to the collision-free tail. -/
private theorem avg_of_tail (f : ℕ → ℂ) (L : ℕ)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ‖∑ j : Fin N, f (L + (j.val + 1))‖ < ε * N) :
    Tendsto (avg f) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat L, Metric.tendsto_nhds]
  intro ε hε
  let P := ∑ j ∈ Finset.range L, f (j + 1)
  have hn : ∀ᶠ N : ℕ in atTop, ‖P‖ / (ε / 2) < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hn, ht (ε / 2) (half_pos hε), eventually_gt_atTop 0] with N hN hsum hpos
  have hpre := (div_lt_iff₀ (half_pos hε)).mp hN
  rw [Fin.sum_univ_eq_sum_range (fun j => f (L + (j + 1)))] at hsum
  have hsplit : ∑ j ∈ Finset.Icc 1 (N + L), f j =
      P + ∑ j ∈ Finset.range N, f (L + (j + 1)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      add_comm N L, Finset.sum_range_add]
    simp only [P, add_assoc, add_comm 1]
  rw [dist_zero_right, avg, norm_div, Complex.norm_natCast, hsplit,
    div_lt_iff₀ (by positivity)]
  apply lt_of_le_of_lt (norm_add_le _ _)
  push_cast
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) L)]

private theorem polynomial_single (lists : claimSubexponentialLists)
    {k q : ℕ} {μ : Law k} (hf : FromConstruction q μ) (b : Lines k)
    (p : Fin k → Polynomial ℤ) (hp : ∀ i, 0 < (p i).natDegree)
    (hne : ¬ CommonPolynomial b p) :
    ∀ᵐ y ∂μ, Tendsto (avg fun n =>
      ∏ i, (sign (y (vertex (b i) ((p i).eval n) i)) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨hk, hq, _⟩ := construction_params hf
  let v (n : ℕ) (i : Fin k) := vertex (b i) ((p i).eval n) i
  obtain ⟨L, hL⟩ := missed_polynomial_geometry hk hq b p hp hne
  obtain ⟨B, hB, hm⟩ := missed_multiplicity b p hp
  let A (N : ℕ) (j : Fin N) := Finset.univ.image (v (L + (j.val + 1)))
  have hA (N : ℕ) : ValidList q B b (A N) := by
    refine ⟨?_, hm L N⟩
    intro j
    obtain ⟨hi, hc⟩ := hL (L + (j.val + 1)) (by omega)
    refine ⟨⟨?_, ?_⟩, hc, ?_⟩
    · let i : Fin k := ⟨0, by omega⟩
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    · exact Finset.card_image_le.trans (by simp)
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i, _, rfl⟩
  have hw (N : ℕ) : WeightsOn q b (fun (_ : Fin N) (_ : Field k) => (1 : ℂ)) :=
    ⟨fun _ _ => by simp, fun _ _ => ⟨1, fun _ => rfl⟩, fun _ _ _ => measurable_const⟩
  have hl := lists k q μ hf B (fun _ => 1) (fun _ _ => b) (fun N _ => A N)
    (fun _ _ _ _ => 1) hB (tendsto_natCast_atTop_atTop.const_div_atTop _)
    (fun N _ => ⟨hA N, hw N⟩)
  filter_upwards [hl] with y hy
  refine avg_of_tail _ L ?_
  intro ε hε
  filter_upwards [hy ε hε] with N hN
  have he : listSum (A N) (fun _ _ => 1) y =
      ∑ j : Fin N, ∏ i, (sign (y (v (L + (j.val + 1)) i)) : ℂ) := by
    unfold listSum
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : Function.Injective (v (L + (j.val + 1))) := (hL _ (by omega)).1
    unfold A
    rw [one_mul, X, Finset.prod_image hi.injOn, Complex.ofReal_prod]
  have h := hN 0
  rw [he] at h
  exact h

/-- The exceptional null set works simultaneously for all integer polynomial
tuples and all choices of the lines. -/
theorem polynomialTests_of_lists (lists : claimSubexponentialLists) : claimPolynomialTests := by
  intro k q μ hf
  refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun p => ?_
  by_cases hp : ∀ i, 0 < (p i).natDegree
  · by_cases hne : ¬ CommonPolynomial b p
    · filter_upwards [polynomial_single lists hf b p hp hne] with y hy
      exact fun _ _ => hy
    · exact Eventually.of_forall fun _ _ h => (hne h).elim
  · exact Eventually.of_forall fun _ h => (hp h).elim

/-- Theorem 3.3 and its two consequences, paper lines 321–387. -/
theorem missed_of_crosslaw (cross : claimCrosslaw) :
    claimMissedpaths ∧ claimSubexponentialLists ∧ claimPolynomialTests := by
  have h := missedpaths_of_crosslaw cross
  have hl := missed_lists h
  exact ⟨h, hl, polynomialTests_of_lists hl⟩

end StationaryWords.Fields
