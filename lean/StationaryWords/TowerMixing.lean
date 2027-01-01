-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Suspension
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Suspension

open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! We compare two first-return orbits starting half a period apart.
The first starts in the first quarter of the longer cycle. Over one short
cycle its tower clock advances by exactly one step more than the second
one. Finite-coordinate approximation transfers this to an invariant set. -/

namespace Return

variable {σ : Measure Residues} {b : Schedule}

theorem quarters (j : ℕ) :
    ∃ q, 0 < q ∧ period (j+1) = 4 * q ∧ period j ∣ q := by
  let a (k : ℕ) : ℕ := (k+1) * 2^(k+4)
  have ha : a j < a (j+1) := by
    unfold a
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have ha1 : 1 ≤ a j := by unfold a; exact Nat.succ_le_of_lt (by positivity)
  have hh : 2 ^ a j + 2 ≤ (2 : ℕ) ^ a (j+1) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    rw [pow_succ] at hh
    have hh' := Nat.pow_le_pow_right (by decide : 0 < 2) ha1
    omega
  have hd : 4 * period j ∣ period (j+1) := by
    change 2^2 * 2^(2^a j : ℕ) ∣ (2 : ℕ)^(2^a (j+1) : ℕ)
    rw [mul_comm, ← pow_add]
    exact Nat.pow_dvd_pow 2 hh
  obtain ⟨k, hk⟩ := hd
  rw [mul_assoc] at hk
  have hp := odometer_period_pos (j+1)
  exact ⟨period j * k, by omega, hk, dvd_mul_right ..⟩

theorem coherent_rotate {s : Residues} (hs : coherent s) (m : ℕ) : coherent (rotate^[m] s) := by
  constructor
  · cases m with
    | zero => exact hs.1
    | succ m => simp [Function.iterate_succ_apply', rotate]
  intro j hj
  rw [hs.rotate_iterate hj, hs.rotate_iterate (by omega : 1 ≤ j+1)]
  refine ⟨Nat.mod_lt _ (odometer_period_pos _), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (odometer_period_dvd (Nat.le_succ j)), ← Nat.mod_add_mod,
    (hs.2 j hj).2]

theorem preserved {s : Residues} (hs : coherent s) {j m : ℕ}
    (hd : period j ∣ m) {k : ℕ} (hk : k ≤ j) : rotate^[m] s k = s k := by
  by_cases hz : k = 0
  · subst k
    exact (coherent_rotate hs m).1.trans hs.1.symm
  have hp : 1 ≤ k := by omega
  rw [hs.rotate_iterate hp, Nat.add_mod, Nat.mod_eq_zero_of_dvd
    ((odometer_period_dvd hk).trans hd), add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (hs.2 _ hp).1]

theorem first_quarter {s : Residues} (hs : coherent s) {j q : ℕ}
    (he : period (j+1) = 4*q) : ∃ k : Fin 4, rotate^[k.val*q] s (j+1) < q := by
  have ht := (hs.2 (j+1) (by omega)).1
  rw [he] at ht
  suffices ∃ k : Fin 4, (s (j+1) + k.val * q) % (4*q) < q by
    obtain ⟨k,hk⟩ := this
    exact ⟨k, by rw [hs.rotate_iterate (by omega), he]; exact hk⟩
  by_cases h : s (j+1) < q
  · refine ⟨0, ?_⟩
    simpa [Nat.mod_eq_of_lt ht] using h
  by_cases h' : s (j+1) < 2*q
  · refine ⟨3, ?_⟩
    change (s (j+1) + 3*q) % (4*q) < q
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases h'' : s (j+1) < 3*q
  · refine ⟨2, ?_⟩
    change (s (j+1) + 2*q) % (4*q) < q
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · refine ⟨1, ?_⟩
    change (s (j+1) + 1*q) % (4*q) < q
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Below j the extra events agree. Above j a last residue is impossible
for either orbit. At j only the lower orbit has the extra level. -/
theorem height_pair {i q : ℕ} {s : Residues} (hs : coherent s)
    (he : period (b.r i+1) = 4*q) (hd : period (b.r i) ∣ q)
    (hl : s (b.r i+1) < 2*q - 1) :
    height b s = height b (rotate^[2*q] s) +
      if s (b.r i) = period (b.r i) - 1 then 1 else 0 := by
  let t := rotate^[2*q] s
  let j := b.r i
  have ht : coherent t := coherent_rotate hs _
  have same (k : ℕ) (hk : k ≤ j) : t k = s k :=
    preserved hs (dvd_mul_of_dvd_right hd _) hk
  have htj : t (j+1) = s (j+1) + 2*q := by
    change rotate^[2*q] s (b.r i+1) = s (b.r i+1) + 2*q
    rw [hs.rotate_iterate (by omega), Nat.mod_eq_of_lt (by omega)]
  change period (j+1) = 4*q at he
  change s (j+1) < 2*q - 1 at hl
  have hlo {k} (hk : k < j) : extra s k ↔ extra t k := by
    unfold extra
    rw [same k hk.le, same (k+1) hk]
  have hi {k} (hk : j < k) : ¬extra s k ∧ ¬extra t k := by
    constructor
    · intro h
      have := hs.last (j := j+1) (by omega) hk h.1
      omega
    · intro h
      have := ht.last (j := j+1) (by omega) hk h.1
      omega
  have hno : ¬extra t j := by
    intro h
    have := h.2
    omega
  change height b s = height b t + if s j = period j - 1 then 1 else 0
  split
  · rename_i h
    have yes : extra s j := ⟨h, by omega⟩
    have non : ¬∃ l, extra t (b.r l) := by
      rintro ⟨l,hx⟩
      rcases lt_trichotomy (b.r l) j with lt | eq | gt
      · exact lt.ne (hs.extra_unique ((hlo lt).mpr hx) yes)
      · exact hno (eq ▸ hx)
      · exact (hi gt).2 hx
    rw [height, height, ite_eq_left (show ∃ l, extra s (b.r l) from ⟨i,yes⟩), ite_eq_right non]
  · rename_i h
    have hh : (∃ l, extra s (b.r l)) ↔ ∃ l, extra t (b.r l) := by
      apply exists_congr
      intro l
      rcases lt_trichotomy (b.r l) j with lt | eq | gt
      · exact hlo lt
      · rw [eq]
        exact iff_of_false (fun he => h he.1) hno
      · exact iff_of_false (hi gt).1 (hi gt).2
    simp only [height, hh, add_zero]

def duration (b : Schedule) (s : Residues) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, height b (rotate^[m] s)

theorem duration_pair {i q : ℕ} {s : Residues} (hs : coherent s)
    (hj : 1 ≤ b.r i) (he : period (b.r i+1) = 4*q)
    (hq : 0 < q) (hd : period (b.r i) ∣ q) (hl : s (b.r i+1) < q) :
    duration b s (period (b.r i)) = duration b (rotate^[2*q] s) (period (b.r i)) + 1 := by
  let j := b.r i
  have hp := Nat.le_of_dvd hq hd
  let a := period j - 1 - s j
  have hx := (hs.2 j hj).1
  have ha : a ∈ Finset.range (period j) := by
    rw [Finset.mem_range]
    unfold a
    omega
  have aux (m : ℕ) (hm : m ∈ Finset.range (period j)) :
      height b (rotate^[m] s) =
        height b (rotate^[m] (rotate^[2*q] s)) + if m = a then 1 else 0 := by
    rw [Finset.mem_range] at hm
    have hlt : rotate^[m] s (b.r i+1) < 2*q - 1 := by
      change m < period (b.r i) at hm
      rw [hs.rotate_iterate (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hiff : rotate^[m] s j = period j - 1 ↔ m = a := by
      rw [hs.rotate_iterate (show 1 ≤ j from hj)]
      unfold a
      by_cases h : s j + m < period j
      · rw [Nat.mod_eq_of_lt h]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rw [height_pair (coherent_rotate hs m) he hd hlt,
      ← Function.iterate_add_apply, add_comm (2*q), Function.iterate_add_apply]
    simp only [show rotate^[m] s (b.r i) = period (b.r i) - 1 ↔ m = a from hiff]
  unfold duration
  rw [Finset.sum_congr rfl aux, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left ha]

abbrev Pair := Residues × Base

def step (b : Schedule) (z : Pair) : Pair :=
  (rotate z.1, (up b)^[height b z.1] z.2)

theorem step_pow (b : Schedule) (s : Residues) (y : Base) (n : ℕ) :
    (step b)^[n] (s,y) = (rotate^[n] s, (up b)^[duration b s n] y) := by
  induction n with
  | zero => simp [duration]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step, Function.iterate_succ_apply' rotate]
    simp only [duration, Finset.sum_range_succ]
    rw [add_comm, Function.iterate_add_apply]

theorem step_preserving (b : Schedule) (hσ : Odometer σ) :
    MeasurePreserving (step b) (σ.prod (towerLaw b σ)) (σ.prod (towerLaw b σ)) := by
  have := hσ.1
  have := tower_probability b σ
  refine hσ.preserving.skew_product (μc := towerLaw b σ) (μd := towerLaw b σ)
    (g := fun s => (up b)^[height b s]) ?_
    (ae_of_all _ fun s => ((up_preserving b hσ).iterate (height b s)).map_eq)
  have he : Function.uncurry (fun s => (up b)^[height b s]) =
      fun z : Pair => if height b z.1 = 1 then up b z.2 else up b (up b z.2) := by
    funext z
    have hp := height_pos b z.1
    have hl := height_le b z.1
    rcases (show height b z.1 = 1 ∨ height b z.1 = 2 by omega) with h | h <;>
      simp [Function.uncurry, h, Function.iterate_succ_apply']
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun ((measurable_height b).comp measurable_fst)
    measurable_const) ((measurable_up b).comp measurable_snd)
    ((measurable_up b).comp ((measurable_up b).comp measurable_snd))

theorem approx {μ : Measure Pair} [IsProbabilityMeasure μ]
    {A : Set Pair} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (G : Set Pair) (n : ℕ), MeasurableSet G ∧ μ Gᶜ < ε + ε ∧
      ∀ z ∈ G, ∀ w ∈ G, z.2 = w.2 → (∀ k ≤ n, z.1 k = w.1 k) → (z ∈ A ↔ w ∈ A) := by
  have := instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace μ
  obtain ⟨K, hKA, hK, hk⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε
  obtain ⟨L, hLA, hL, hl⟩ := hA.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε
  let D (n : ℕ) : Set (Pair × Pair) :=
    {p | p.1.2 ≠ p.2.2} ∪ ⋃ k ≤ n, {p | p.1.1 k ≠ p.2.1 k}
  have hopen (n) : IsOpen (D n) := by
    apply IsOpen.union
    · exact isOpen_ne_fun (by fun_prop) (by fun_prop)
    · exact isOpen_iUnion fun k => isOpen_iUnion fun _ =>
        isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hcov : K ×ˢ L ⊆ ⋃ n, D n := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    by_cases h : z.2 = w.2
    · have hne : z.1 ≠ w.1 := fun h' => hLA hw (Prod.ext h' h ▸ hKA hz)
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
      exact mem_iUnion.mpr ⟨k, Or.inr (mem_iUnion₂.mpr ⟨k,le_rfl,hk⟩)⟩
    · exact mem_iUnion.mpr ⟨0, Or.inl h⟩
  have hmono : Monotone D := by
    intro n m h z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨k,hk',hne⟩ := mem_iUnion₂.mp hz
      exact Or.inr (mem_iUnion₂.mpr ⟨k,hk'.trans h,hne⟩)
  obtain ⟨n, hn⟩ := (hK.prod hL).elim_directed_cover D hopen hcov hmono.directed_le
  refine ⟨K ∪ L, n, (hK.union hL).measurableSet, ?_, ?_⟩
  · have h : (K ∪ L)ᶜ ⊆ (A \ K) ∪ (Aᶜ \ L) := by grind
    exact (measure_mono h).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_add hk hl))
  · have forb (z w : Pair) (hz : z ∈ K) (hw : w ∈ L)
        (he : z.2 = w.2) (he' : ∀ k ≤ n, z.1 k = w.1 k) : False := by
      rcases hn (show (z,w) ∈ K ×ˢ L from ⟨hz,hw⟩) with h | h
      · exact h he
      · obtain ⟨k,hk',hne⟩ := mem_iUnion₂.mp h
        exact hne (he' k hk')
    intro z hz w hw he he'
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · exact iff_of_true (hKA hz) (hKA hw)
    · exact (forb z w hz hw he he').elim
    · exact (forb w z hw hz he.symm (fun k hk => (he' k hk).symm)).elim
    · exact iff_of_false (hLA hz) (hLA hw)

/-- For a nonempty finite family of measure-preserving maps and a conull property P,
if measurable G misses less than μ D divided by the family size, some point of D satisfies P and all its images lie in G. -/
theorem simultaneous {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {D G : Set X}
    (hG : MeasurableSet G) {I : Type} [Fintype I] [Nonempty I]
    (f : I → X → X) (hf : ∀ i, MeasurePreserving (f i) μ μ)
    (hsmall : μ Gᶜ < μ D / Fintype.card I) {P : X → Prop} (hp : ∀ᵐ z ∂μ, P z) :
    ∃ z ∈ D, P z ∧ ∀ i, f i z ∈ G := by
  by_contra h
  have hsub : D ≤ᵐ[μ] ⋃ i, f i ⁻¹' Gᶜ := by
    filter_upwards [hp] with z hz
    intro hd
    by_contra he
    exact h ⟨z, hd, hz, fun i => by
      by_contra hi
      exact he (mem_iUnion.mpr ⟨i,hi⟩)⟩
  have hu := (measure_mono_ae hsub).trans (measure_iUnion_le _)
  simp only [tsum_fintype, fun i => (hf i).measure_preimage hG.compl.nullMeasurableSet,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  have h0 : (Fintype.card I : ℝ≥0∞) ≠ 0 := by positivity
  have hlt := ENNReal.mul_lt_mul_right h0 (ENNReal.natCast_ne_top _) hsmall
  rw [ENNReal.mul_div_cancel h0 (ENNReal.natCast_ne_top _)] at hlt
  exact (not_lt.mpr hu) hlt

theorem invariant_iterates {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : MeasurePreserving f μ μ) {A : Set X} (h : f ⁻¹' A =ᵐ[μ] A) (k : ℕ) :
    ∀ᵐ z ∂μ, f^[k] z ∈ A ↔ z ∈ A := by
  induction k with
  | zero => exact ae_of_all _ (fun _ => Iff.rfl)
  | succ k ih =>
    filter_upwards [ih, (hf.iterate k).quasiMeasurePreserving.ae h] with z hz ht
    rw [Function.iterate_succ_apply']
    exact ht.trans hz

abbrev Tests := Fin 6 × Bool × Bool

def shiftTest (b : Schedule) (q : ℕ) (k : Fin 6) (u : Bool) : Pair → Pair :=
  Prod.map (rotate^[k.val*q]) (if u then up b else id)

def sample (b : Schedule) (q p : ℕ) (i : Tests) : Pair → Pair :=
  (if i.2.2 then (step b)^[p] else id) ∘ shiftTest b q i.1 i.2.1

theorem shiftTest_preserving (b : Schedule) (hσ : Odometer σ) (q : ℕ) (k : Fin 6) (u : Bool) :
    MeasurePreserving (shiftTest b q k u) (σ.prod (towerLaw b σ)) (σ.prod (towerLaw b σ)) := by
  have := hσ.1
  have := tower_probability b σ
  unfold shiftTest
  apply (hσ.preserving.iterate _).prod
  cases u
  · exact MeasurePreserving.id _
  · exact up_preserving b hσ

theorem sample_preserving (b : Schedule) (hσ : Odometer σ) (q p : ℕ) (i : Tests) :
    MeasurePreserving (sample b q p i) (σ.prod (towerLaw b σ)) (σ.prod (towerLaw b σ)) := by
  unfold sample
  refine MeasurePreserving.comp ?_ (shiftTest_preserving b hσ q i.1 i.2.1)
  split
  · exact (step_preserving b hσ).iterate _
  · exact MeasurePreserving.id _

/-- The six quarter shifts contain the required low and high starts,
whatever the initial residue. -/
theorem compare {q n i : ℕ} {s : Residues} {y : Base} {A G : Set Pair}
    (hs : coherent s) (hj : 1 ≤ b.r i) (hn : n ≤ b.r i)
    (he : period (b.r i+1) = 4*q) (hq : 0 < q) (hd : period (b.r i) ∣ q)
    (hG : ∀ z ∈ G, ∀ w ∈ G, z.2 = w.2 → (∀ k ≤ n, z.1 k = w.1 k) → (z ∈ A ↔ w ∈ A))
    (ht : ∀ l, sample b q (period (b.r i)) l (s,y) ∈ G)
    (hi : ∀ k u, (step b)^[period (b.r i)] (shiftTest b q k u (s,y)) ∈ A ↔
      shiftTest b q k u (s,y) ∈ A) :
    ((s,y) ∈ A ↔ (s,up b y) ∈ A) := by
  obtain ⟨k,hk⟩ := first_quarter hs he
  let a : Fin 6 := ⟨k.val, by omega⟩
  let c : Fin 6 := ⟨k.val+2, by omega⟩
  let t := rotate^[k.val*q] s
  let w := rotate^[2*q] t
  let p := period (b.r i)
  have hw : rotate^[c.val*q] s = w := by
    change rotate^[(k.val+2)*q] s = rotate^[2*q] (rotate^[k.val*q] s)
    rw [add_mul, add_comm, Function.iterate_add_apply]
  have ha : (t,y) ∈ G := ht (a,false,false)
  have hc : (w,up b y) ∈ G := by
    rw [← hw]
    exact ht (c,true,false)
  have hz : (s,y) ∈ G := by simpa [sample, shiftTest] using ht (0,false,false)
  have hz' : (s,up b y) ∈ G := by simpa [sample, shiftTest] using ht (0,true,false)
  have ha' : (step b)^[p] (t,y) ∈ G := ht (a,false,true)
  have hc' : (step b)^[p] (w,up b y) ∈ G := by
    rw [← hw]
    exact ht (c,true,true)
  have hai : (step b)^[p] (t,y) ∈ A ↔ (t,y) ∈ A := hi a false
  have hci : (step b)^[p] (w,up b y) ∈ A ↔ (w,up b y) ∈ A := by
    rw [← hw]
    exact hi c true
  have ht' : coherent t := coherent_rotate hs _
  have hw' : coherent w := coherent_rotate ht' _
  have lo (l : ℕ) (hl : l ≤ n) : t l = s l :=
    preserved hs (dvd_mul_of_dvd_right hd _) (hl.trans hn)
  have high (l : ℕ) (hl : l ≤ n) : w l = s l := by
    rw [← hw]
    exact preserved hs (dvd_mul_of_dvd_right hd _) (hl.trans hn)
  refine (hG _ ha _ hz rfl lo).symm.trans (hai.symm.trans
    (Iff.trans ?_ (hci.trans (hG _ hc _ hz' rfl high))))
  apply hG _ ha' _ hc'
  · rw [step_pow, step_pow]
    change (up b)^[duration b t (period (b.r i))] y = (up b)^[duration b w p] (up b y)
    rw [duration_pair ht' hj he hq hd hk, Function.iterate_succ_apply]
  · intro l hl
    rw [step_pow, step_pow]
    exact (preserved ht' (dvd_refl p) (hl.trans hn)).trans
      ((lo l hl).trans ((high l hl).symm.trans
        (preserved hw' (dvd_refl p) (hl.trans hn)).symm))

/-- Invariance under the return map forces invariance under a single
step in the second factor. -/
theorem second_invariant (hσ : Odometer σ) (hb : Interleaved b)
    {A : Set Pair} (hA : MeasurableSet A)
    (hi : step b ⁻¹' A =ᵐ[σ.prod (towerLaw b σ)] A) :
    ∀ᵐ z ∂σ.prod (towerLaw b σ), z ∈ A ↔ (z.1, up b z.2) ∈ A := by
  have := hσ.1
  have := tower_probability b σ
  let μ := σ.prod (towerLaw b σ)
  let D : Set Pair := {z | ¬(z ∈ A ↔ (z.1, up b z.2) ∈ A)}
  rw [ae_iff]
  change μ D = 0
  by_contra hd
  let δ := μ D / (Fintype.card Tests : ℝ≥0∞)
  have hδ : δ ≠ 0 := (ENNReal.div_pos hd (ENNReal.natCast_ne_top _)).ne'
  obtain ⟨G,n,hG,hsmall,hagree⟩ := approx (μ := μ) hA
    (ENNReal.div_pos hδ (show (2 : ℝ≥0∞) ≠ ∞ by finiteness)).ne'
  rw [ENNReal.add_halves] at hsmall
  have hr : StrictMono b.r := strictMono_nat_of_lt_succ fun i => by
    obtain ⟨_,h1,h2,_⟩ := hb i
    omega
  obtain ⟨q,hq,he,hdq⟩ := quarters (b.r n)
  let p := period (b.r n)
  have hp : ∀ᵐ z ∂μ, coherent z.1 ∧ ∀ k u,
      (step b)^[p] (shiftTest b q k u z) ∈ A ↔ shiftTest b q k u z ∈ A := by
    refine (Measure.quasiMeasurePreserving_fst.ae hσ.2.1).and ?_
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun u => ?_
    exact (shiftTest_preserving b hσ q k u).quasiMeasurePreserving.ae
      (invariant_iterates (step_preserving b hσ) hi p)
  obtain ⟨⟨s,y⟩,hbad,⟨hs,hi'⟩,ht⟩ := simultaneous (D := D) hG (sample b q p)
    (sample_preserving b hσ q p) hsmall hp
  exact hbad (compare hs (hb n).1 (hr.id_le n) he hq hdq hagree ht hi')

theorem step_const (hσ : Odometer σ) (hb : Interleaved b)
    {A : Set Pair} (hA : MeasurableSet A)
    (hi : step b ⁻¹' A =ᵐ[σ.prod (towerLaw b σ)] A) :
    EventuallyEmptyOrUniv A (ae (σ.prod (towerLaw b σ))) := by
  have := hσ.1
  have := tower_probability b σ
  let ρ := towerLaw b σ
  have hsec := second_invariant hσ hb hA hi
  have hfirst : ∀ᵐ z ∂σ.prod ρ, (rotate z.1,z.2) ∈ A ↔ z ∈ A := by
    filter_upwards [hi, (hσ.preserving.prod (MeasurePreserving.id ρ)).quasiMeasurePreserving.ae hsec,
      (hσ.preserving.prod (up_preserving b hσ)).quasiMeasurePreserving.ae hsec] with z hz h1 h2
    have hp := height_pos b z.1
    have hl := height_le b z.1
    change (rotate z.1,(up b)^[height b z.1] z.2) ∈ A ↔ z ∈ A at hz
    rcases (show height b z.1 = 1 ∨ height b z.1 = 2 by omega) with h | h
    · rw [h] at hz
      exact h1.trans hz
    · rw [h] at hz
      exact h1.trans (h2.trans hz)
  have hv : ∀ᵐ s ∂σ, EventuallyEmptyOrUniv (Prod.mk s ⁻¹' A) (ae ρ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hsec] with s hs
    exact (up_ergodic b hσ).aeconst_set
      (hA.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
      (hs.mono fun _ h => h.symm)

  let B := {s : Residues | ρ (Prod.mk s ⁻¹' A) = 1}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun (measurable_measure_prodMk_left hA) measurable_const
  have he : rotate ⁻¹' B =ᵐ[σ] B := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfirst] with s hs
    change ρ (Prod.mk (rotate s) ⁻¹' A) = 1 ↔ ρ (Prod.mk s ⁻¹' A) = 1
    rw [measure_congr (show Prod.mk (rotate s) ⁻¹' A =ᵐ[ρ] Prod.mk s ⁻¹' A from hs)]
  have hA' : Prod.fst ⁻¹' B =ᵐ[σ.prod ρ] A := by
    have h0 : MeasurableSet {z : Pair | z.1 ∈ B ↔ z ∈ A} :=
      (hB.preimage measurable_fst).iff hA
    apply (Measure.ae_prod_iff_ae_ae h0).mpr
    filter_upwards [hv] with s hs
    rw [eventuallyEmptyOrUniv_iff] at hs
    rcases hs with hs | hs
    · have hb : s ∈ B := by
        change ρ (Prod.mk s ⁻¹' A) = 1
        exact (measure_congr (show Prod.mk s ⁻¹' A =ᵐ[ρ] univ from
          hs.mono fun _ h => iff_of_true h (mem_univ _))).trans measure_univ
      exact hs.mono fun _ h => iff_of_true hb h
    · have hb : s ∉ B := by
        change ρ (Prod.mk s ⁻¹' A) ≠ 1
        rw [measure_eq_zero_iff_ae_notMem.mpr hs]
        exact zero_ne_one
      exact hs.mono fun _ h => iff_of_false hb h
  refine Filter.EventuallyEmptyOrUniv.congr ?_ hA'
  have h := hσ.ergodic.aeconst_set hB.nullMeasurableSet he
  rw [eventuallyEmptyOrUniv_iff] at h ⊢
  exact h.imp (fun e => Measure.quasiMeasurePreserving_fst.ae e)
    (fun e => Measure.quasiMeasurePreserving_fst.ae e)

private theorem ae_bottom_pair (b : Schedule) [IsProbabilityMeasure σ] {P : Base × Base → Prop}
    (hm : MeasurableSet {z | P z})
    (h : ∀ᵐ z ∂(towerLaw b σ).prod (towerLaw b σ), P z) :
    ∀ᵐ z ∂σ.prod (towerLaw b σ), P ((z.1,0),z.2) := by
  have := tower_probability b σ
  apply (Measure.ae_prod_iff_ae_ae
    (hm.preimage (show Measurable (fun z : Pair => ((z.1,0),z.2)) from
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd))).mpr
  have ha := (ae_tower_iff b).mp (Measure.ae_ae_of_ae_prod h)
  exact ha.mono fun s hs => hs 0 (height_pos b s)

theorem return_point (b : Schedule) (s : Residues) :
    (up b)^[height b s] (s,0) = (rotate s,0) := by
  have h1 := height_pos b s
  have h2 := height_le b s
  rcases (show height b s = 1 ∨ height b s = 2 by omega) with h | h <;>
    simp [Function.iterate_succ_apply', up, h]

theorem product_const (hσ : Odometer σ) (hb : Interleaved b)
    {A : Set (Base × Base)} (hA : MeasurableSet A)
    (hi : (Prod.map (up b) (up b)) ⁻¹' A =ᵐ[(towerLaw b σ).prod (towerLaw b σ)] A) :
    EventuallyEmptyOrUniv A (ae ((towerLaw b σ).prod (towerLaw b σ))) := by
  have := hσ.1
  have := tower_probability b σ
  let ρ := towerLaw b σ
  let B := {z : Pair | ((z.1,0),z.2) ∈ A}
  have hB : MeasurableSet B :=
    hA.preimage ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hp := (up_preserving b hσ).prod (up_preserving b hσ)
  have hbot (k : ℕ) : ∀ᵐ z ∂σ.prod ρ,
      ((up b)^[k] (z.1,0), (up b)^[k] z.2) ∈ A ↔ ((z.1,0),z.2) ∈ A := by
    have hh := invariant_iterates hp hi k
    have hm := hA.preimage (hp.iterate k).measurable
    have hm' : MeasurableSet {w | (Prod.map (up b) (up b))^[k] w ∈ A ↔ w ∈ A} := by
      exact hm.iff hA
    simpa only [Prod.map_iterate, Prod.map_apply] using ae_bottom_pair b hm' hh
  have hbi : step b ⁻¹' B =ᵐ[σ.prod ρ] B := by
    filter_upwards [ae_all_iff.mpr hbot] with z hz
    have h := hz (height b z.1)
    rw [return_point] at h
    exact h
  have ht := step_const hσ hb hB hbi

  have hcon (E : Set (Base × Base)) (hE : MeasurableSet E)
      (hinv : (Prod.map (up b) (up b)) ⁻¹' E =ᵐ[ρ.prod ρ] E)
      (htop : ∀ᵐ z ∂σ.prod ρ, ((z.1,0),z.2) ∈ E) :
      ∀ᵐ w ∂ρ.prod ρ, w ∈ E := by
    have hnext : ∀ᵐ z ∂σ.prod ρ, (up b (z.1,0), up b z.2) ∈ E :=
      by
        have h := ae_bottom_pair b ((hE.preimage hp.measurable).iff hE) hinv
        filter_upwards [h, htop] with z hz ht'
        exact hz.mpr ht'
    refine (Measure.ae_prod_iff_ae_ae hE).mpr ((ae_tower_iff b).mpr ?_)
    filter_upwards [Measure.ae_ae_of_ae_prod htop, Measure.ae_ae_of_ae_prod hnext] with s h0 h1
    intro n hn
    have := height_le b s
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact h0
    · have hm : MeasurableSet {y | ((s,1),y) ∈ E} :=
        hE.preimage (measurable_const.prodMk measurable_id)
      have h : ∀ᵐ y ∂ρ.map (up b), ((s,1),y) ∈ E := by
        rw [ae_map_iff (measurable_up b).aemeasurable hm]
        simpa [up, hn] using h1
      rwa [(up_preserving b hσ).map_eq] at h
  rw [eventuallyEmptyOrUniv_iff] at ht ⊢
  rcases ht with ht | ht
  · exact Or.inl (hcon A hA hi ht)
  · exact Or.inr (hcon Aᶜ hA.compl (hi.mono fun _ h => not_congr h) ht)

end Return

theorem up_square_ergodic {σ : Measure Residues} {b : Schedule}
    (hσ : Odometer σ) (hb : Interleaved b) :
    Ergodic (Prod.map (up b) (up b)) ((towerLaw b σ).prod (towerLaw b σ)) := by
  have := hσ.1
  have := tower_probability b σ
  have hp := (up_preserving b hσ).prod (up_preserving b hσ)
  refine ⟨hp, ⟨?_⟩⟩
  intro A hA h
  have he := hA.toMeasurable_ae_eq
  refine (Return.product_const hσ hb (measurableSet_toMeasurable _ A) ?_).congr he
  filter_upwards [hp.quasiMeasurePreserving.ae he, h, he] with z h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

end StationaryWords.Shift.Suspension
