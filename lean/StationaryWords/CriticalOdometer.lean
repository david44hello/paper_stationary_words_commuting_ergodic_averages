-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalBase
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! The 2-adic Haar measure gives a coherent invariant probability law.
Uniqueness from its marginals gives ergodicity by restriction. -/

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

private def bits (j : ℕ) := (2 : ℕ) ^ (2^(j+4) : ℕ)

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
      exact Nat.mod_mod_of_dvd _ (nested_periods (Nat.le_succ j))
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
    reduce_residue hs hj (le_max_left j k), reduce_residue hs hk (le_max_right j k)]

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

end StationaryWords.Walks.Critical
