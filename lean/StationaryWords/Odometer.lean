-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! A normalized Haar law on the 2-adic integers gives the compatible
residues. Uniqueness on finite cylinders then transfers invariance to
every law in the statement. -/

theorem odometer_period_pos (j : ℕ) : 0 < period j := by
  unfold period
  positivity

theorem odometer_period_dvd {j k : ℕ} (h : j ≤ k) : period j ∣ period k :=
  Nat.pow_dvd_pow 2 (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul (Nat.add_le_add_right h 1)
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h 4))))

theorem coherent.reduce {s : Residues} (hs : coherent s) {j k : ℕ}
    (hj : 1 ≤ j) (h : j ≤ k) : s k % period j = s j := by
  induction k, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (hs.2 j hj).1
  | succ k hk ih =>
    rw [← Nat.mod_mod_of_dvd _ (odometer_period_dvd hk), (hs.2 k (hj.trans hk)).2, ih]

theorem measurableSet_coherent : MeasurableSet {s | coherent s} := by
  simp only [coherent, ofPred_and, ofPred_forall]
  refine (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
  exact (measurableSet_lt (measurable_pi_apply j) measurable_const).inter
    (measurableSet_eq_fun ((measurable_of_countable (fun t => t % period j)).comp
      (measurable_pi_apply (j+1))) (measurable_pi_apply j))

theorem measurable_rotate : Measurable rotate := by
  apply Measurable.of_eval
  intro j
  exact (measurable_of_countable (fun t : ℕ =>
    if j = 0 then 0 else (t+1) % period j)).comp (measurable_pi_apply j)

theorem measurable_back : Measurable back := by
  apply Measurable.of_eval
  intro j
  exact (measurable_of_countable (fun t : ℕ =>
    if j = 0 then 0 else (t+period j-1) % period j)).comp (measurable_pi_apply j)


/-- At a fixed positive coordinate, rotation really is cyclic addition. -/
theorem coherent.rotate_iterate {s : Residues} (hs : coherent s)
    {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    rotate^[n] s j = (s j + n) % period j := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt (hs.2 j hj).1]
  | succ n ih =>
    rw [Function.iterate_succ_apply', rotate, ite_eq_right (by omega : j ≠ 0),
      ih, Nat.mod_add_mod, Nat.add_assoc]

namespace Odometer

/-- Invariance alone forces the finite factors to be uniform. -/
theorem of_invariant {σ : Measure Residues} [IsProbabilityMeasure σ]
    (hc : ∀ᵐ s ∂σ, coherent s) (hp : MeasurePreserving rotate σ σ) : Odometer σ := by
  refine ⟨inferInstance, hc, fun j hj t ht => ?_⟩
  let E (i : Fin (period j)) := {s : Residues | s j = i.val}
  have hm (i) : MeasurableSet (E i) :=
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have he (i : Fin (period j)) : σ (E i) = σ {s | s j = 0} := by
    rw [← (hp.iterate i.val).measure_preimage (hm i).nullMeasurableSet]
    apply measure_congr
    filter_upwards [hc] with s hs
    change rotate^[i.val] s j = i.val ↔ s j = 0
    rw [hs.rotate_iterate hj]
    have h := (hs.2 j hj).1
    constructor
    · intro heq
      by_cases hlt : s j + i.val < period j
      · rw [Nat.mod_eq_of_lt hlt] at heq
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        omega
    · rintro h0
      rw [h0, zero_add, Nat.mod_eq_of_lt i.isLt]
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i k hne
    exact disjoint_left.mpr fun _ hi hk => hne (Fin.ext (Eq.trans (Eq.symm hi) hk))
  have hu : (⋃ i, E i) =ᵐ[σ] univ := by
    filter_upwards [hc] with s hs
    exact iff_of_true (mem_iUnion.mpr ⟨⟨s j, (hs.2 j hj).1⟩, rfl⟩) (mem_univ s)
  have h := measure_iUnion (μ := σ) hd hm
  rw [measure_congr hu, measure_univ, tsum_fintype] at h
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (he ⟨t, ht⟩).trans (ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h.symm))

private def bits (j : ℕ) := (2 : ℕ) ^ ((j+1) * 2^(j+4) : ℕ)

private def readAt (n : ℕ) (x : ℤ_[2]) : ℕ :=
  (PadicInt.toZModPow n x).val

private theorem continuous_readAt (n : ℕ) : Continuous (readAt n) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine (tendsto_const_nhds (x := readAt n x)).congr' ?_
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < (2 : ℝ) ^ (-(n : ℤ)))] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hk : y - x ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    simpa using hy.le
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hk
  exact congrArg ZMod.val hk.symm

private def digits (x : ℤ_[2]) : Residues := fun j =>
  if j = 0 then 0 else readAt (bits j) x

private theorem continuous_digits : Continuous digits := by
  apply continuous_pi
  intro j
  by_cases hj : j = 0
  · simp [digits, hj]
    exact continuous_const
  · simpa only [digits, ite_eq_right hj] using continuous_readAt (bits j)

private theorem digits_nat (t j : ℕ) (hj : j ≠ 0) :
    digits (t : ℤ_[2]) j = t % period j := by
  simp only [digits, ite_eq_right hj, readAt, map_natCast, ZMod.val_natCast]
  rfl

private theorem coherent_digits (x : ℤ_[2]) : coherent (digits x) := by
  refine ⟨by simp [digits], fun j hj => ?_⟩
  have hj' : j ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · rw [digits, ite_eq_right hj']
    exact ZMod.val_lt _
  · have h : (fun y => digits y (j+1) % period j) = fun y => digits y j := by
      refine PadicInt.denseRange_natCast.equalizer
        ((continuous_of_discreteTopology (f := fun t : ℕ => t % period j)).comp
          ((continuous_apply (j+1)).comp continuous_digits))
        ((continuous_apply j).comp continuous_digits) ?_
      funext t
      simp only [Function.comp_apply, digits_nat _ _ hj', digits_nat _ _ (Nat.succ_ne_zero j)]
      exact Nat.mod_mod_of_dvd _ (odometer_period_dvd (Nat.le_succ j))
    exact congrFun h x

private theorem rotate_digits : rotate ∘ digits = digits ∘ (fun x => x + 1) := by
  funext x j
  by_cases hj : j = 0
  · simp [Function.comp, rotate, digits, hj]
  · simp only [Function.comp_apply, rotate, digits, ite_eq_right hj, readAt, map_add, map_one]
    rw [ZMod.val_add, ← Nat.cast_one (R := ZMod (2 ^ bits j)), ZMod.val_natCast, Nat.add_mod_mod]
    rfl

section Haar
local instance : MeasurableSpace ℤ_[2] := borel _
local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

private def whole : TopologicalSpace.PositiveCompacts ℤ_[2] :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

private def haar : Measure ℤ_[2] := Measure.addHaarMeasure whole

private theorem haar_prob : IsProbabilityMeasure haar :=
  ⟨Measure.addHaarMeasure_self (K₀ := whole)⟩

attribute [local instance] haar_prob

private theorem witness :
    ∃ σ, Odometer σ ∧ MeasurePreserving rotate σ σ := by
  have hm := continuous_digits.measurable
  have hprob : IsProbabilityMeasure (haar.map digits) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hc : ∀ᵐ s ∂haar.map digits, coherent s := by
    rw [ae_map_iff hm.aemeasurable measurableSet_coherent]
    exact ae_of_all _ coherent_digits
  have hp : MeasurePreserving rotate (haar.map digits) (haar.map digits) := by
    refine ⟨measurable_rotate, ?_⟩
    rw [Measure.map_map measurable_rotate hm, rotate_digits, ← Measure.map_map hm
        (show Measurable fun x : ℤ_[2] => x + 1 from measurable_id.add_const _)]
    exact congrArg (Measure.map digits)
      (measurePreserving_add_right (Measure.addHaarMeasure whole) (1 : ℤ_[2])).map_eq
  exact ⟨_, of_invariant hc hp, hp⟩

end Haar
end Odometer

namespace Odometer

/-- A cylinder up to sets outside the coherent sequences. -/
private def cylinders : Set (Set Residues) :=
  {A | MeasurableSet A ∧ ∃ j, 1 ≤ j ∧ ∃ B : Set ℕ,
    ∀ s, coherent s → (s ∈ A ↔ s j ∈ B)}

private theorem cylinders_pi : IsPiSystem cylinders := by
  rintro A ⟨ha, j, hj, B, hb⟩ C ⟨hc, k, hk, D, hd⟩ _
  refine ⟨ha.inter hc, max j k, hj.trans (le_max_left ..),
    {t | t % period j ∈ B ∧ t % period k ∈ D}, ?_⟩
  intro s hs
  simp only [mem_inter_iff, hb s hs, hd s hs, mem_ofPred_eq,
    hs.reduce hj (le_max_left j k), hs.reduce hk (le_max_right j k)]

private theorem cylinders_generate :
    (inferInstance : MeasurableSpace Residues) = MeasurableSpace.generateFrom cylinders := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h => h.1)
  change MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi_eq_generateFrom_projections]
  apply MeasurableSpace.generateFrom_mono
  rintro _ ⟨j, A, hA, rfl⟩
  refine ⟨hA.preimage (measurable_pi_apply j), ?_⟩
  by_cases hj : j = 0
  · subst j
    exact ⟨1, le_rfl, { _t : ℕ | 0 ∈ A }, fun s hs => by
      change s 0 ∈ A ↔ 0 ∈ A
      rw [hs.1]⟩
  · exact ⟨j, by omega, A, fun _ _ => Iff.rfl⟩

variable {σ τ : Measure Residues}

private theorem marginal (hσ : Odometer σ) (j : ℕ) (hj : 1 ≤ j) (t : ℕ) :
    σ {s | s j = t} = if t < period j then (period j : ℝ≥0∞)⁻¹ else 0 := by
  split
  · exact hσ.2.2 j hj t ‹_›
  · apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hσ.2.1] with s hs
    rintro (rfl : s j = t)
    exact absurd (hs.2 j hj).1 ‹_›

theorem unique (hσ : Odometer σ) (hτ : Odometer τ) : σ = τ := by
  have := hσ.1
  refine Measure.ext_of_generateFrom_of_iUnion cylinders (fun _ => univ)
    cylinders_generate cylinders_pi (iUnion_const _) (fun _ => ?_) (fun _ => measure_ne_top _ _) ?_
  · exact ⟨MeasurableSet.univ, 1, le_rfl, univ, fun _ _ => Iff.rfl⟩
  rintro A ⟨_, j, hj, B, hB⟩
  have hm : Measurable (fun s : Residues => s j) := measurable_pi_apply j
  have he : σ.map (fun s => s j) = τ.map (fun s => s j) := by
    apply Measure.ext_of_singleton
    intro t
    rw [Measure.map_apply hm (measurableSet_singleton _),
        Measure.map_apply hm (measurableSet_singleton _)]
    exact (marginal hσ j hj t).trans (marginal hτ j hj t).symm
  have ha (ρ : Measure Residues) (hρ : Odometer ρ) :
      ρ A = ρ.map (fun s => s j) B := by
    rw [Measure.map_apply hm (Set.to_countable _).measurableSet]
    apply measure_congr
    filter_upwards [hρ.2.1] with s hs
    exact hB s hs
  rw [ha σ hσ, ha τ hτ, he]

theorem preserving (hσ : Odometer σ) : MeasurePreserving rotate σ σ := by
  obtain ⟨τ, hτ, hp⟩ := witness
  rw [hσ.unique hτ]
  exact hp

end Odometer

theorem exists_odometer : ∃ σ, Odometer σ := by
  obtain ⟨σ, h, _⟩ := Odometer.witness
  exact ⟨σ, h⟩

theorem exists_model_of (b : Schedule) (g : Waves) (hb : Interleaved b) (hg : Ramps g) :
    ∃ σ, Model σ b g := by
  obtain ⟨σ, hσ⟩ := exists_odometer
  exact ⟨σ, hσ, hb, hg⟩

/-! These private witnesses use only the recursive *definitions* of the
schedule and waves. Estimates on the waves are separate from existence. -/
namespace Model

private def selected (r : ℕ) : ℕ := r + 2 + Nat.log 2 (period (r+1))

private def levels : ℕ → ℕ
  | 0 => 1
  | i + 1 => selected (levels i) + 1

private theorem schedule : ∃ b, Interleaved b := by
  refine ⟨⟨levels, selected ∘ levels⟩, fun i => ?_⟩
  change 1 ≤ levels i ∧ levels i + 1 < selected (levels i) ∧
    selected (levels i) < levels (i+1) ∧
    Nat.log 2 (period (levels i+1)) ≤ 2 ^ selected (levels i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases i <;> rw [levels]
    omega
  · unfold selected
    omega
  · rw [levels]
    omega
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    unfold selected
    omega

private def form (g : Waves) (j t : ℕ) : ℕ :=
  if t < period j / 2 then 2 ^ (j-1) - usable g j 0 t
  else min (2 ^ (j-1)) (usable g j (period j / 2) t)

private def waves (j : ℕ) : ℕ → ℕ :=
  form (fun r => if _h : r < j then waves r else fun _ => 0) j
termination_by j

private theorem ramps : Ramps waves := by
  intro j _ t _
  have hu (a : ℕ) :
      usable (fun r => if r < j then waves r else fun _ => 0) j a t = usable waves j a t := by
    unfold usable
    congr 1
    ext x
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    simp only [increment, ite_eq_left (Finset.mem_Ico.mp hr).2]
  change waves j t = form waves j t
  conv => lhs; rw [waves]
  simp only [form, dite_eq_ite, hu]

end Model

theorem exists_model : ∃ σ b g, Model σ b g := by
  obtain ⟨b, hb⟩ := Model.schedule
  obtain ⟨σ, h⟩ := exists_model_of b Model.waves hb Model.ramps
  exact ⟨σ, b, Model.waves, h⟩

theorem coherent.back_rotate {s : Residues} (hs : coherent s) : back (rotate s) = s := by
  funext j
  by_cases hj : j = 0
  · subst j
    simpa [back] using hs.1.symm
  · have hp := odometer_period_pos j
    simp only [back, rotate, ite_eq_right hj]
    rw [show (s j + 1) % period j + period j - 1 =
        (s j + 1) % period j + (period j - 1) by omega,
      Nat.mod_add_mod, show s j + 1 + (period j - 1) = s j + period j by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (hs.2 j (by omega)).1]

theorem coherent.rotate_back {s : Residues} (hs : coherent s) : rotate (back s) = s := by
  funext j
  by_cases hj : j = 0
  · subst j
    simpa [rotate] using hs.1.symm
  · have hp := odometer_period_pos j
    simp only [back, rotate, ite_eq_right hj]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
      Nat.mod_eq_of_lt (hs.2 j (by omega)).1]

/-- A coherent last residue stays last at every earlier positive index. -/
theorem coherent.last {s : Residues} (hs : coherent s) {j k : ℕ}
    (hj : 1 ≤ j) (h : j ≤ k) (hk : s k = period k - 1) :
    s j = period j - 1 := by
  have hj' := (hs.2 j hj).1
  have hk' := odometer_period_pos k
  have hz : (s j + 1) % period j = 0 := by
    rw [← hs.reduce hj h, Nat.mod_add_mod, hk, Nat.sub_add_cancel hk',
      Nat.mod_eq_zero_of_dvd (odometer_period_dvd h)]
  by_contra hne
  rw [Nat.mod_eq_of_lt (by omega : s j + 1 < period j)] at hz
  omega

theorem coherent.extra_unique {s : Residues} (hs : coherent s) {j k : ℕ}
    (hj : extra s j) (hk : extra s k) : j = k := by
  have aux : ∀ i l : ℕ, extra s i → extra s l → i < l → False := by
    intro i l hi hl h
    have hlast := hs.last (j := i+1) (by omega) h hl.1
    have hhalf := hi.2
    omega
  exact le_antisymm (le_of_not_gt (aux k j hk hj)) (le_of_not_gt (aux j k hj hk))

theorem Odometer.back_preserving {σ : Measure Residues} (hσ : Odometer σ) :
    MeasurePreserving back σ σ := by
  refine ⟨measurable_back, ?_⟩
  calc
    σ.map back = (σ.map rotate).map back := by rw [hσ.preserving.map_eq]
    _ = σ.map (back ∘ rotate) := Measure.map_map measurable_back measurable_rotate
    _ = σ.map id := Measure.map_congr (hσ.2.1.mono fun _ h => h.back_rotate)
    _ = σ := Measure.map_id

namespace Odometer

/-- An invariant set of positive measure gives another invariant
probability by restriction. Uniqueness forces it to be conull. -/
theorem ergodic {σ : Measure Residues} (hσ : Odometer σ) : Ergodic rotate σ := by
  have := hσ.1
  refine ⟨hσ.preserving, ⟨?_⟩⟩
  intro A hA hinv
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hz : σ A = 0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp hz)
  left
  let B := toMeasurable σ A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBA : B =ᵐ[σ] A := hA.toMeasurable_ae_eq
  have hBpos : σ B ≠ 0 := by rwa [measure_congr hBA]
  have hpre : rotate ⁻¹' B =ᵐ[σ] B := by
    filter_upwards [hσ.preserving.quasiMeasurePreserving.ae hBA, hinv, hBA] with s h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  let τ := (σ B)⁻¹ • σ.restrict B
  have hτp : IsProbabilityMeasure τ := by
    constructor
    unfold τ
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hBpos (measure_ne_top _ _)
  have hτ : Odometer τ := by
    refine of_invariant (Measure.ae_smul_measure (ae_restrict_of_ae hσ.2.1) _) ?_
    have hp := hσ.preserving.restrict_preimage hB
    rw [Measure.restrict_congr_set hpre] at hp
    exact hp.smul_measure _
  have hab : ∀ᵐ s ∂σ, s ∈ B := by
    rw [hσ.unique hτ]
    exact Measure.ae_smul_measure (ae_restrict_mem hB) _
  filter_upwards [hab, hBA] with s hs he
  exact he.mp hs

end Odometer

/-- Each half of the next period is itself a multiple of the current one. -/
theorem odometer_half_period (j : ℕ) :
    2 * (period (j+1) / 2) = period (j+1) ∧ period j ∣ period (j+1) / 2 := by
  have h : Odometer.bits j < Odometer.bits (j+1) := by
    unfold Odometer.bits
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hd : 2 * period j ∣ period (j+1) := by
    change 2 * 2 ^ Odometer.bits j ∣ 2 ^ Odometer.bits (j+1)
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_dvd_pow _ h
  obtain ⟨k, hk⟩ := hd
  rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨rfl, dvd_mul_right ..⟩

private theorem switch_half (p t : ℕ) (hp : 2 * (p / 2) = p) (ht : t < p) :
    (t + p / 2) % p < p / 2 ↔ ¬ t < p / 2 := by
  by_cases h : t < p / 2
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The half-period translation interchanges the two halves and does
not change the residue one level lower. -/
theorem Odometer.extra_measure {σ : Measure Residues} (hσ : Odometer σ)
    {j : ℕ} (hj : 1 ≤ j) :
    σ {s | extra s j} = (2 * (period j : ℝ≥0∞))⁻¹ := by
  let q := period (j+1) / 2
  let A := {s : Residues | s j = period j - 1}
  let B := {s : Residues | s (j+1) < q}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hB : MeasurableSet B := measurableSet_lt (measurable_pi_apply (j+1)) measurable_const
  have hp := odometer_half_period j
  have he : σ (A ∩ B) = σ (A \ B) := by
    rw [← (hσ.preserving.iterate q).measure_preimage (hA.inter hB).nullMeasurableSet]
    apply measure_congr
    filter_upwards [hσ.2.1] with s hs
    have lo : rotate^[q] s j = s j := by
      rw [hs.rotate_iterate hj, Nat.add_mod, Nat.mod_eq_zero_of_dvd hp.2, add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt (hs.2 j hj).1]
    have hi : rotate^[q] s (j+1) < q ↔ ¬ s (j+1) < q := by
      rw [hs.rotate_iterate (by omega : 1 ≤ j+1)]
      exact switch_half _ _ hp.1 (hs.2 _ (by omega)).1
    change (rotate^[q] s j = period j - 1 ∧ rotate^[q] s (j+1) < q) ↔
      s j = period j - 1 ∧ ¬ s (j+1) < q
    rw [lo, hi]
  have hm : σ (A ∩ B) + σ (A ∩ B) = (period j : ℝ≥0∞)⁻¹ := by
    exact (congrArg (σ (A ∩ B) + ·) he).trans ((measure_inter_add_sdiff A hB).trans
      (hσ.2.2 j hj _ (Nat.sub_lt (odometer_period_pos j) (by decide))))
  change σ (A ∩ B) = _
  apply ENNReal.eq_inv_of_mul_eq_one_left
  rw [← mul_assoc, mul_two, hm]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (odometer_period_pos j).ne') (by finiteness)

end StationaryWords.Shift
