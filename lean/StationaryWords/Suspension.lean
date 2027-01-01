-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Odometer
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! The tower has a bottom level and a possible second level. Its
normalized law is invariant independently of the schedule. The clock
enters only as a measurable translation of the independent word. -/

def towerRaw (b : Schedule) (σ : Measure Residues) : Measure Base :=
  (σ.prod Measure.count).restrict {x : Base | x.2 < height b x.1}

def towerLaw (b : Schedule) (σ : Measure Residues) : Measure Base :=
  ((towerRaw b σ) univ)⁻¹ • towerRaw b σ

theorem law_eq (b : Schedule) (σ : Measure Residues) :
    law b σ = (towerLaw b σ).prod (Walks.fair ℤ) := rfl

namespace Suspension

variable {σ : Measure Residues} (b : Schedule) (g : Waves)

theorem height_pos (s : Residues) : 0 < height b s := by
  unfold height
  split <;> decide

theorem height_le (s : Residues) : height b s ≤ 2 := by
  unfold height
  split <;> decide

theorem measurableSet_extra (r : ℕ) : MeasurableSet {s | extra s r} :=
  (measurableSet_eq_fun (measurable_pi_apply r) measurable_const).inter
    (measurableSet_lt (measurable_pi_apply (r+1)) measurable_const)

theorem measurable_height : Measurable (height b) := by
  unfold height
  apply Measurable.ite _ measurable_const measurable_const
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun _ => measurableSet_extra _

theorem measurableSet_valid : MeasurableSet {x : Base | x.2 < height b x.1} :=
  measurableSet_lt measurable_snd ((measurable_height b).comp measurable_fst)

theorem measurable_up : Measurable (up b) := by
  unfold up
  apply Measurable.ite
  · exact measurableSet_lt (measurable_snd.add_const _) ((measurable_height b).comp measurable_fst)
  · exact measurable_fst.prodMk (measurable_snd.add_const _)
  · exact (measurable_rotate.comp measurable_fst).prodMk measurable_const

theorem measurable_down : Measurable (down b) := by
  unfold down
  have hm : Measurable (fun x : Base => back x.1) := measurable_back.comp measurable_fst
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (hm.prodMk (((measurable_height b).comp hm).sub_const _))
    (measurable_fst.prodMk (measurable_snd.sub_const _))

theorem measurable_jump : Measurable (jump g) := by
  unfold jump
  apply Measurable.tsum
  intro j
  exact (measurable_of_countable (fun t => if j = 0 then 0 else increment g j t)).comp
    (measurable_pi_apply j)

theorem measurable_clock : Measurable (clock b g) := by
  unfold clock
  exact Measurable.ite (measurableSet_eq_fun (measurable_snd.add_const _)
    ((measurable_height b).comp measurable_fst))
    ((measurable_jump g).comp measurable_fst) measurable_const

theorem measurable_wordShift {c : Base → ℤ} (hc : Measurable c) :
    Measurable (fun p : State => fun j : ℤ => p.2 (j + c p.1)) := by
  have he : Measurable (fun p : Word × ℤ => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  apply Measurable.of_eval
  intro j
  exact he.comp (measurable_snd.prodMk (measurable_const.add (hc.comp measurable_fst)))

theorem measurable_T : Measurable (T b g) :=
  ((measurable_up b).comp measurable_fst).prodMk (measurable_wordShift (measurable_clock b g))

theorem measurable_Tback : Measurable (Tback b g) := by
  unfold Tback
  simp only [sub_eq_add_neg]
  exact ((measurable_down b).comp measurable_fst).prodMk
    (measurable_wordShift ((measurable_clock b g).comp (measurable_down b)).neg)

def upper : Set Residues := {s | 1 < height b s}

theorem measurableSet_upper : MeasurableSet (upper b) :=
  measurableSet_lt measurable_const (measurable_height b)

theorem raw_apply (σ : Measure Residues) [IsProbabilityMeasure σ]
    {A : Set Base} (hA : MeasurableSet A) :
    towerRaw b σ A =
      σ {s | (s, 0) ∈ A} + σ ({s | (s, 1) ∈ A} ∩ upper b) := by
  rw [towerRaw, Measure.restrict_apply hA,
    Measure.prod_apply_symm (hA.inter (measurableSet_valid b)), lintegral_count,
    tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    congr 2
    ext s
    exact and_iff_left (height_pos b s)
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have he : (fun s : Residues => (s,n)) ⁻¹' (A ∩ {x : Base | x.2 < height b x.1}) = ∅ := by
      exact eq_empty_of_forall_notMem fun s h => (not_lt.mpr ((height_le b s).trans hn)) h.2
    rw [he, measure_empty]

theorem raw_univ (σ : Measure Residues) [IsProbabilityMeasure σ] :
    towerRaw b σ univ = 1 + σ (upper b) := by
  rw [raw_apply b σ MeasurableSet.univ]
  simp

theorem tower_probability (σ : Measure Residues) [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (towerLaw b σ) := by
  constructor
  rw [towerLaw, smul_apply, smul_eq_mul, raw_univ]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩)

theorem probability (σ : Measure Residues) [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (law b σ) := by
  have := tower_probability b σ
  rw [law_eq]
  infer_instance

theorem raw_preserving (hσ : Odometer σ) :
    MeasurePreserving (up b) (towerRaw b σ) (towerRaw b σ) := by
  have := hσ.1
  refine ⟨measurable_up b, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_up b) hA,
    raw_apply b σ (hA.preimage (measurable_up b)), raw_apply b σ hA]
  let C := rotate ⁻¹' {s | (s, 0) ∈ A}
  let D := {s : Residues | (s, 1) ∈ A} ∩ upper b
  have hC : MeasurableSet C :=
    (hA.preimage (measurable_id.prodMk measurable_const)).preimage measurable_rotate
  have h0 : {s | (s, 0) ∈ up b ⁻¹' A} = D ∪ (C \ upper b) := by
    ext s
    by_cases h : 1 < height b s <;> simp [D, C, up, upper, h]
  have h1 : {s | (s, 1) ∈ up b ⁻¹' A} ∩ upper b = C ∩ upper b := by
    ext s
    have h : ¬ 2 < height b s := not_lt.mpr (height_le b s)
    simp [C, up, h]
  have hd : Disjoint D (C \ upper b) := disjoint_left.mpr fun _ hs ht => ht.2 hs.2
  rw [h0, h1, measure_union hd (hC.inter (measurableSet_upper b).compl), add_assoc,
    add_comm (σ (C \ upper b)), measure_inter_add_sdiff C (measurableSet_upper b), add_comm]
  exact congrArg (· + σ D) (hσ.preserving.measure_preimage
    (hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

theorem up_preserving (hσ : Odometer σ) :
    MeasurePreserving (up b) (towerLaw b σ) (towerLaw b σ) :=
  (raw_preserving b hσ).smul_measure _

theorem fair_shift (a : ℤ) :
    (Walks.fair ℤ).map (fun w : Word => fun j => w (j+a)) = Walks.fair ℤ := by
  let e := (Equiv.addRight a).symm
  have he : (fun w : Word => fun j => w (j+a)) = ⇑(e.piCongrLeft (fun _ => Bool)) := by
    funext w j
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [Equiv.piCongrLeft_apply_apply]
    simp [e]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ => ProbabilityTheory.uniformOn univ) e

theorem T_preserving (hσ : Odometer σ) :
    MeasurePreserving (T b g) (law b σ) (law b σ) := by
  have := hσ.1
  have := tower_probability b σ
  exact (up_preserving b hσ).skew_product
    (μc := Walks.fair ℤ) (μd := Walks.fair ℤ)
    (g := fun x (w : Word) j => w (j + clock b g x))
    (measurable_wordShift (measurable_clock b g))
    (ae_of_all _ fun x => fair_shift (clock b g x))

theorem down_up (x : Base) (hs : coherent x.1) (hx : x.2 < height b x.1) :
    down b (up b x) = x := by
  rcases x with ⟨s,n⟩
  change coherent s at hs
  change n < height b s at hx
  by_cases h : n+1 < height b s
  · simp [up, down, h]
  · have he : height b s - 1 = n := by omega
    simp [up, down, h, hs.back_rotate, he]

theorem up_down (x : Base) (hs : coherent x.1) (hx : x.2 < height b x.1) :
    up b (down b x) = x := by
  rcases x with ⟨s,n⟩
  change coherent s at hs
  change n < height b s at hx
  cases n with
  | zero =>
    have he := Nat.sub_add_cancel (height_pos b (back s))
    simp [down, up, he, hs.rotate_back]
  | succ n => simp [down, up, hx]

theorem ae_valid (hσ : Odometer σ) :
    ∀ᵐ x ∂towerLaw b σ, coherent x.1 ∧ x.2 < height b x.1 := by
  apply Measure.ae_smul_measure
  exact (ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hσ.2.1)).and
    (ae_restrict_mem (measurableSet_valid b))

private theorem preserve_inverse {α : Type} [MeasurableSpace α] {μ : Measure α} {f r : α → α}
    (hf : MeasurePreserving f μ μ) (hr : Measurable r) (h : ∀ᵐ x ∂μ, r (f x) = x) :
    MeasurePreserving r μ μ := by
  refine ⟨hr, ?_⟩
  calc
    μ.map r = (μ.map f).map r := by rw [hf.map_eq]
    _ = μ.map (r ∘ f) := Measure.map_map hr hf.measurable
    _ = μ.map id := Measure.map_congr h
    _ = μ := Measure.map_id

theorem down_preserving (hσ : Odometer σ) :
    MeasurePreserving (down b) (towerLaw b σ) (towerLaw b σ) :=
  preserve_inverse (up_preserving b hσ) (measurable_down b)
    ((ae_valid b hσ).mono fun x h => down_up b x h.1 h.2)

theorem ae_inverse (hσ : Odometer σ) :
    ∀ᵐ p ∂law b σ, Tback b g (T b g p) = p ∧ T b g (Tback b g p) = p := by
  rw [law_eq]
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Walks.fair ℤ)).ae
    (ae_valid b hσ)] with p hp
  have h1 := down_up b p.1 hp.1 hp.2
  have h2 := up_down b p.1 hp.1 hp.2
  simp [Tback, T, h1, h2]

theorem Tback_preserving (hσ : Odometer σ) :
    MeasurePreserving (Tback b g) (law b σ) (law b σ) :=
  preserve_inverse (T_preserving b g hσ) (measurable_Tback b g)
    ((ae_inverse b g hσ).mono fun _ h => h.1)

theorem automorphism (hσ : Odometer σ) :
    let μ := law b σ
    IsProbabilityMeasure μ ∧ MeasurePreserving (T b g) μ μ ∧
      MeasurePreserving (Tback b g) μ μ ∧
      (∀ᵐ p ∂μ, Tback b g (T b g p) = p ∧ T b g (Tback b g p) = p) := by
  have := hσ.1
  exact ⟨probability b σ, T_preserving b g hσ, Tback_preserving b g hσ, ae_inverse b g hσ⟩

/-- The sole remaining conjunct in the construction is product ergodicity. -/
theorem construction_of_mixing
    (hmix : ∀ σ b g, Model σ b g →
      Ergodic (Prod.map (T b g) (T b g)) ((law b σ).prod (law b σ))) : Construction := by
  refine ⟨exists_model, fun σ b g h => ?_⟩
  obtain ⟨hp, hf, hr, hi⟩ := automorphism b g h.1
  exact ⟨hp, hf, hr, hi, hmix σ b g h⟩

/-- Null sets on the normalized tower can be checked one fiber at a time. -/
theorem ae_tower_iff [IsProbabilityMeasure σ] {p : Base → Prop} :
    (∀ᵐ x ∂towerLaw b σ, p x) ↔ ∀ᵐ s ∂σ, ∀ n < height b s, p (s,n) := by
  constructor
  · intro h
    have hm := Measure.ae_smul_measure h (towerRaw b σ univ)
    have hn : towerRaw b σ univ ≠ 0 := by rw [raw_univ]; simp
    have hf : towerRaw b σ univ ≠ ∞ := by
      rw [raw_univ]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩
    rw [towerLaw, smul_smul, ENNReal.mul_inv_cancel hn hf, one_smul,
      towerRaw, ae_restrict_iff' (measurableSet_valid b)] at hm
    filter_upwards [Measure.ae_ae_of_ae_prod hm] with s hs
    exact Measure.ae_count_iff.mp hs
  · intro h
    apply Measure.ae_smul_measure
    rw [towerRaw, ae_restrict_iff' (measurableSet_valid b)]
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure ℕ))).ae h]
      with x hx
    exact hx x.2

theorem up_ergodic (hσ : Odometer σ) : Ergodic (up b) (towerLaw b σ) := by
  have := hσ.1
  refine ⟨up_preserving b hσ, ⟨?_⟩⟩
  intro A hA hpre
  let B := {s : Residues | (s, 0) ∈ A}
  have ha : ∀ᵐ s ∂σ, ∀ n < height b s, up b (s,n) ∈ A ↔ (s,n) ∈ A :=
    (ae_tower_iff b).mp hpre
  have hB : NullMeasurableSet B σ := by
    let D := toMeasurable (towerLaw b σ) A
    have hd : MeasurableSet D := measurableSet_toMeasurable _ _
    have he : ∀ᵐ s ∂σ, ∀ n < height b s, (s,n) ∈ D ↔ (s,n) ∈ A :=
      (ae_tower_iff b).mp hA.toMeasurable_ae_eq
    refine (hd.preimage (show Measurable (fun s : Residues => ((s, 0) : Base)) from
      measurable_id.prodMk measurable_const)).nullMeasurableSet.congr ?_
    filter_upwards [he] with s hs
    exact hs 0 (height_pos b s)
  have hb : rotate ⁻¹' B =ᵐ[σ] B := by
    filter_upwards [ha] with s hs
    have h0 := hs 0 (height_pos b s)
    by_cases h : 1 < height b s
    · have h1 := hs 1 h
      have h2 : ¬ 2 < height b s := not_lt.mpr (height_le b s)
      simp only [up, zero_add, one_add_one_eq_two, ite_eq_left h, ite_eq_right h2] at h0 h1
      exact h1.trans h0
    · simpa [up, h, B] using h0
  have heq : Prod.fst ⁻¹' B =ᵐ[towerLaw b σ] A := by
    apply (ae_tower_iff b).mpr
    filter_upwards [ha] with s hs
    intro n hn
    have hle := height_le b s
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · rfl
    · simpa [up, hn, B] using (hs 0 (height_pos b s)).symm
  suffices EventuallyEmptyOrUniv (Prod.fst ⁻¹' B) (ae (towerLaw b σ)) from this.congr heq
  have h := hσ.ergodic.aeconst_set hB hb
  rw [eventuallyEmptyOrUniv_iff] at h ⊢
  exact h.imp (fun he => (ae_tower_iff b).mpr (he.mono fun _ hs _ _ => hs))
    (fun he => (ae_tower_iff b).mpr (he.mono fun _ hs _ _ => hs))

end Suspension

end StationaryWords.Shift
