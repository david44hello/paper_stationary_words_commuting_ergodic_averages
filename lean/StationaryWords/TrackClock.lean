-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SignMixing
public import StationaryWords.RampTail
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! The finite record of a tower clock in Lemma 5.1.
The window counts base sites, including its initial and final sites. -/

/-- Past the recorded roof indices, no extra level is encountered at
any base site that can be reached during the short time window. -/
def clockGood (b : Schedule) (i : ℕ) (p : State) : Prop :=
  coherent p.1.1 ∧ p.1.2 < height b p.1.1 ∧
  ∀ k > i, ∀ t ≤ Nat.sqrt (period (b.l i + 1)), ¬ extra (rotate^[t] p.1.1) (b.r k)

theorem measurableSet_clockGood (b : Schedule) (i : ℕ) :
    MeasurableSet {p | clockGood b i p} := by
  simp only [clockGood, ofPred_and, ofPred_forall]
  refine (measurableSet_coherent.preimage measurable_fst.fst).inter
    (((Suspension.measurableSet_valid b).preimage measurable_fst).inter ?_)
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
  exact ((Suspension.measurableSet_extra (b.r k)).preimage
    ((measurable_rotate.iterate t).comp measurable_fst.fst)).compl

private theorem clock_r_strict {b : Schedule} (hb : Interleaved b) : StrictMono b.r :=
  strictMono_nat_of_lt_succ fun i => by
    obtain ⟨_,h₁,h₂,_⟩ := hb i
    omega

/-- One summable sequence of exceptional events works for all schedules. -/
theorem eventually_no_high_extra {σ : Measure Residues} (hσ : Odometer σ) :
    ∀ᵐ s ∂σ, ∀ᶠ r in atTop, ∀ t ≤ Nat.sqrt (period r), ¬ extra (rotate^[t] s) r := by
  let E (r : ℕ) : Set Residues := if r = 0 then ∅ else
    ⋃ t : Fin (Nat.sqrt (period r) + 1), (rotate^[t.val]) ⁻¹' {s | extra s r}
  have hsum : (∑' r, σ (E r)) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum ?_) (lt_top_iff_ne_top.mpr summable_ramp_windows)
    intro r
    by_cases hr : r = 0
    · simp only [E, ite_eq_left hr, measure_empty]
      exact bot_le
    dsimp only [E]
    rw [ite_eq_right hr]
    refine (measure_iUnion_le _).trans ?_
    have hpre (t : Fin (Nat.sqrt (period r) + 1)) :
        σ ((rotate^[t.val]) ⁻¹' {s | extra s r}) = σ {s | extra s r} :=
      (hσ.preserving.iterate _).measure_preimage
        (Suspension.measurableSet_extra r).nullMeasurableSet
    rw [tsum_fintype]
    simp only [hpre, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle : σ {s | extra s r} ≤ (period r : ℝ≥0∞)⁻¹ :=
      (measure_mono (show {s | extra s r} ⊆ {s | s r = period r - 1} from
        fun _ h => h.1)).trans_eq
        (hσ.2.2 r (by omega) _ (Nat.sub_lt (odometer_period_pos r) (by decide)))
    exact mul_le_mul' (le_mul_of_one_le_right' (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2))) hle
  filter_upwards [ae_eventually_notMem hsum] with s hs
  filter_upwards [hs, eventually_gt_atTop 0] with r hr hr'
  intro t ht h
  apply hr
  rw [show E r = _ from ite_eq_right hr'.ne']
  exact mem_iUnion.mpr ⟨⟨t, Nat.lt_succ_of_le ht⟩, h⟩

theorem tracking_clock {σ : Measure Residues} {b : Schedule} {g : Waves} (hm : Model σ b g) :
    ∀ᵐ p ∂law b σ, ∀ᶠ i in atTop, clockGood b i p := by
  have := hm.1.1
  have hr := clock_r_strict hm.2.1
  have hbase : ∀ᵐ x ∂towerLaw b σ, coherent x.1 ∧ x.2 < height b x.1 ∧
      ∀ᶠ r in atTop, ∀ t ≤ Nat.sqrt (period r), ¬ extra (rotate^[t] x.1) r := by
    apply (Suspension.ae_tower_iff b).mpr
    filter_upwards [hm.1.2.1, eventually_no_high_extra hm.1] with s hs ht
    exact fun _ hn => ⟨hs, hn, ht⟩
  rw [law_eq]
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Walks.fair ℤ)).ae hbase]
    with p hp
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hp.2.2
  filter_upwards [eventually_ge_atTop J] with i hi
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro k hk t ht
  have hki : b.l i + 1 ≤ b.r k := ((hm.2.1 i).2.2.1).trans_le (hr.monotone hk)
  have hp' : period (b.l i + 1) ≤ period (b.r k) :=
    Nat.le_of_dvd (odometer_period_pos _) (odometer_period_dvd hki)
  exact hJ (b.r k) ((hi.trans hk.le).trans (hr.id_le k)) t
    (ht.trans (Nat.sqrt_le_sqrt hp'))

/-- Any common number of rotations preserves agreement of all recorded
residues. This part has no time restriction. -/
theorem clockGood.residue_agree {b : Schedule} {i : ℕ} {p q : State}
    (hp : clockGood b i p) (hq : clockGood b i q)
    (hs : p.1.1 (b.r i+1) = q.1.1 (b.r i+1)) (m : ℕ) :
    ∀ a ≤ b.r i + 1, rotate^[m] p.1.1 a = rotate^[m] q.1.1 a := by
  intro a ha
  by_cases hz : a = 0
  · subst a
    exact (Suspension.Return.coherent_rotate hp.1 m).1.trans
      (Suspension.Return.coherent_rotate hq.1 m).1.symm
  have h : 1 ≤ a := by omega
  have he : p.1.1 a = q.1.1 a := by
    rw [← hp.1.reduce h ha, ← hq.1.reduce h ha, hs]
  rw [hp.1.rotate_iterate h, hq.1.rotate_iterate h, he]

/-- On this base window the recorded residue determines the roof. -/
theorem clockGood.height_agree {b : Schedule} (hb : Interleaved b) {i : ℕ} {p q : State}
    (hp : clockGood b i p) (hq : clockGood b i q)
    (hs : p.1.1 (b.r i+1) = q.1.1 (b.r i+1)) {m : ℕ}
    (hm : m ≤ Nat.sqrt (period (b.l i + 1))) :
    height b (rotate^[m] p.1.1) = height b (rotate^[m] q.1.1) := by
  have he : (∃ k, extra (rotate^[m] p.1.1) (b.r k)) ↔
      ∃ k, extra (rotate^[m] q.1.1) (b.r k) := by
    apply exists_congr
    intro k
    by_cases hk : k ≤ i
    · have hr := (clock_r_strict hb).monotone hk
      unfold extra
      rw [hp.residue_agree hq hs m (b.r k) (by omega),
        hp.residue_agree hq hs m (b.r k+1) (by omega)]
    · exact iff_of_false (hp.2.2 k (lt_of_not_ge hk) m hm) (hq.2.2 k (lt_of_not_ge hk) m hm)
  simp only [height, he]

private theorem clock_moves_succ (b : Schedule) (x : Base) (n : ℕ) :
    Suspension.Signs.moves b x (n+1) = Suspension.Signs.moves b x n +
      if ((up b)^[n] x).2 + 1 = height b ((up b)^[n] x).1 then 1 else 0 := by
  rw [Suspension.Signs.moves, Finset.sum_range_succ]
  rfl

/-- The first projection in the displacement formula is independent
of the waves, so specialize that formula to zero waves. -/
theorem clockGood.residues_at {b : Schedule} {i : ℕ} {p : State}
    (hp : clockGood b i p) (n : ℕ) :
    ((up b)^[n] p.1).1 = rotate^[Suspension.Signs.moves b p.1 n] p.1.1 :=
  (Suspension.Signs.displacement_eq hp.2.1 (0 : Waves) n).1

theorem clock_agree {b : Schedule} (hb : Interleaved b) {i : ℕ} {p q : State}
    (hp : clockGood b i p) (hq : clockGood b i q)
    (hs : p.1.1 (b.r i+1) = q.1.1 (b.r i+1)) (hh : p.1.2 = q.1.2) {n : ℕ}
    (hn : n ≤ Nat.sqrt (period (b.l i + 1))) :
    Suspension.Signs.moves b p.1 n = Suspension.Signs.moves b q.1 n ∧
    ((up b)^[n] p.1).2 = ((up b)^[n] q.1).2 ∧
    ∀ a ≤ b.r i + 1, ((up b)^[n] p.1).1 a = ((up b)^[n] q.1).1 a := by
  have main : Suspension.Signs.moves b p.1 n = Suspension.Signs.moves b q.1 n ∧
      ((up b)^[n] p.1).2 = ((up b)^[n] q.1).2 := by
    induction n with
    | zero => exact ⟨by simp [Suspension.Signs.moves], hh⟩
    | succ n ih =>
      have hn' := (Nat.le_succ n).trans hn
      obtain ⟨hm,hl⟩ := ih hn'
      have hheight : height b ((up b)^[n] p.1).1 = height b ((up b)^[n] q.1).1 := by
        rw [hp.residues_at, hq.residues_at, hm]
        exact hp.height_agree hb hq hs ((Suspension.Signs.moves_le b q.1 n).trans hn')
      constructor
      · rw [clock_moves_succ, clock_moves_succ, hm, hl, hheight]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (up b) _ q.1,
          up, up, hl, hheight]
        split <;> rfl
  refine ⟨main.1, main.2, ?_⟩
  rw [hp.residues_at, hq.residues_at, main.1]
  exact hp.residue_agree hq hs _

end StationaryWords.Shift
