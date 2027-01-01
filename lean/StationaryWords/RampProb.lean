-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Visits
public import StationaryWords.Motion
public import StationaryWords.Schedule
public import StationaryWords.RampMotion
public import StationaryWords.RampBudget
public import StationaryWords.RampRoom
public import StationaryWords.Tower
public import StationaryWords.Paths
public import StationaryWords.Walks
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma recover_start {P x : ℕ} (hx : x < P) (t : ℕ) :
    x = ((x + t) % P + (P - t % P)) % P := by
  have ht := Nat.mod_lt t (lt_of_le_of_lt (Nat.zero_le x) hx)
  rw [Nat.add_mod x t P, Nat.mod_eq_of_lt hx, Nat.mod_add_mod,
    Nat.add_assoc, Nat.add_sub_of_le ht.le, Nat.add_mod_right,
    Nat.mod_eq_of_lt hx]

theorem hitRamp_bound {σ : Measure Residues} (hσ : Odometer σ)
    {g : Waves} (hg : Ramps g) {r : ℕ} (hr : 1 ≤ r) (M : ℕ) :
    σ (hitRamp g r M) ≤ M * (2 : ℝ≥0∞)^r * (period r : ℝ≥0∞)⁻¹ := by
  have hP : 0 < period r := by
    unfold period
    positivity
  let A := (Finset.range (period r)).filter fun a => increment g r a ≠ 0
  have hA : A.card ≤ 2 ^ r := wave_budget hg hr
  let E : Fin M × ↥A → Set Residues := fun p =>
    {s | s r = (p.2.val + (period r - p.1.val % period r)) % period r}
  have hE (p : Fin M × ↥A) :
      σ (E p) = (period r : ℝ≥0∞)⁻¹ := by
    exact hσ.2.2 r hr
      ((p.2.val + (period r - p.1.val % period r)) % period r)
      (Nat.mod_lt _ hP)
  calc
    σ (hitRamp g r M) ≤ σ (⋃ p, E p) := by
      apply measure_mono_ae
      filter_upwards [hσ.2.1] with s hs
      change s ∈ hitRamp g r M → s ∈ ⋃ p, E p
      rintro ⟨t, ht, hmove⟩
      have ha : (s r + t) % period r ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP), ?_⟩
        rw [shift_add_mod]
        exact hmove
      refine Set.mem_iUnion.mpr
        ⟨(⟨t, ht⟩, ⟨(s r + t) % period r, ha⟩), ?_⟩
      exact recover_start (hs.2 r hr).1 t
    _ ≤ ∑' p, σ (E p) := measure_iUnion_le E
    _ = (M : ℝ≥0∞) * (A.card : ℝ≥0∞) * (period r : ℝ≥0∞)⁻¹ := by
      simp only [tsum_fintype, hE, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_mul]
    _ ≤ M * (2 : ℝ≥0∞)^r * (period r : ℝ≥0∞)⁻¹ := by
      have hcast : (A.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^r := by
        exact_mod_cast hA
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcast (by positivity)) (by positivity)

end StationaryWords.Shift
