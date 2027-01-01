-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalEdges
public import StationaryWords.CriticalOdometer
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open Set MeasureTheory Filter Topology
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
  have hP := odometer_period_pos r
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

private lemma ramp_window_period_bound (j : ℕ) :
    2 ^ (4 * j) ≤ period j := by
  apply Nat.pow_le_pow_right (by decide)
  have := exponent_bound j
  omega

private lemma ramp_window_sqrt_bound (j : ℕ) :
    2 ^ (2 * j) ≤ Nat.sqrt (period j) := by
  have hsquare : (2 : ℕ) ^ (2 * j) * 2 ^ (2 * j) ≤ period j := by
    rw [← pow_add, show 2 * j + 2 * j = 4 * j by omega]
    exact ramp_window_period_bound j
  apply Nat.le_sqrt.mpr
  simpa only [sq] using hsquare

private lemma ramp_window_nat_bound (j : ℕ) :
    (Nat.sqrt (period j) + 1) * 2 ^ j * 2 ^ j ≤ 2 * period j := by
  have hs := ramp_window_sqrt_bound j
  have hpos : 0 < (2 : ℕ) ^ (2 * j) := by positivity
  have hone : 1 ≤ Nat.sqrt (period j) := hpos.trans_le hs
  have hdouble : Nat.sqrt (period j) + 1 ≤ 2 * Nat.sqrt (period j) := by
    omega
  rw [mul_assoc, ← pow_add, ← two_mul j]
  calc
    _ ≤ 2 * Nat.sqrt (period j) * Nat.sqrt (period j) :=
      Nat.mul_le_mul hdouble hs
    _ = 2 * (Nat.sqrt (period j) * Nat.sqrt (period j)) :=
      Nat.mul_assoc _ _ _
    _ ≤ 2 * period j := Nat.mul_le_mul_left 2 (Nat.sqrt_le _)

private lemma ramp_window_geometric_bound (j : ℕ) :
    ((Nat.sqrt (period j) + 1 : ℕ) : ℝ≥0∞) *
      (2 : ℝ≥0∞)^j * (period j : ℝ≥0∞)⁻¹ ≤
      2 * ((2 : ℝ≥0∞)⁻¹)^j := by
  let a : ℝ≥0∞ := ((Nat.sqrt (period j) + 1 : ℕ) : ℝ≥0∞)
  let p : ℝ≥0∞ := period j
  let q : ℝ≥0∞ := 2 ^ j
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ j
  have hpNat : 0 < period j :=
    lt_of_lt_of_le (by positivity) (ramp_window_period_bound j)
  have hp : p ≠ 0 := by
    dsimp only [p]
    exact_mod_cast hpNat.ne'
  have hcancel : p * p⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hp (by simp [p])
  have hqr : q * r = 1 := by
    dsimp only [q, r]
    rw [← mul_pow, ENNReal.mul_inv_cancel
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness), one_pow]
  have hbound : a * q * q ≤ 2 * p := by
    dsimp only [a, q, p]
    exact_mod_cast ramp_window_nat_bound j
  change a * q * p⁻¹ ≤ 2 * r
  calc
    a * q * p⁻¹ = a * q * q * r * p⁻¹ := by
      rw [mul_assoc (a * q) q r, hqr, mul_one]
    _ ≤ 2 * p * r * p⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbound bot_le) bot_le
    _ = 2 * r := by
      rw [mul_right_comm 2 p r, mul_assoc (2 * r) p p⁻¹,
        hcancel, mul_one]

theorem summable_ramp_windows :
    (∑' j : ℕ, ((Nat.sqrt (period j) + 1 : ℕ) : ℝ≥0∞) *
      (2 : ℝ≥0∞)^j * (period j : ℝ≥0∞)⁻¹) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt
    (tsum_le_tsum (fun j => ramp_window_geometric_bound j)) ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hhalf : (2 : ℝ≥0∞)⁻¹ < 1 := by simp
  apply ENNReal.mul_lt_top (by finiteness)
  apply lt_top_iff_ne_top.mpr
  rw [ne_eq, ENNReal.inv_eq_top]
  exact (tsub_pos_of_lt hhalf).ne'

/-- A single Borel–Cantelli argument, indexed by the higher ramp itself,
controls all shorter windows simultaneously. -/
theorem eventually_no_high_ramp {σ : Measure Residues} (hσ : Odometer σ)
    {g : Waves} (hg : Ramps g) :
    ∀ᵐ s ∂σ, ∀ᶠ j in atTop, ∀ r > j,
      s ∉ hitRamp g r (Nat.sqrt (period (j+1)) + 1) := by
  let E (r : ℕ) := if r = 0 then (∅ : Set Residues) else
    hitRamp g r (Nat.sqrt (period r) + 1)
  have hsum : (∑' r, σ (E r)) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum ?_) (lt_top_iff_ne_top.mpr summable_ramp_windows)
    intro r
    dsimp only
    by_cases h : r = 0
    · have he : E r = ∅ := ite_eq_left h
      rw [he, measure_empty]
      exact bot_le
    · rw [show E r = hitRamp g r (Nat.sqrt (period r) + 1) from ite_eq_right h]
      exact hitRamp_bound hσ hg (by omega : 1 ≤ r) _
  filter_upwards [ae_eventually_notMem hsum] with s hs
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop J] with j hj
  intro r hr h
  apply hJ r (by omega)
  rw [show E r = hitRamp g r (Nat.sqrt (period r) + 1) from ite_eq_right (by omega : r ≠ 0)]
  obtain ⟨t,ht,hn⟩ := h
  have hle : period (j+1) ≤ period r :=
    Nat.le_of_dvd (odometer_period_pos r) (nested_periods hr)
  exact ⟨t, lt_of_lt_of_le ht (Nat.succ_le_succ (Nat.sqrt_le_sqrt hle)), hn⟩

/-- Equation (periodwalk), simultaneously for every length in the window. -/
theorem short_walk {σ : Measure Residues} (hσ : Odometer σ)
    {g : Waves} (hg : Ramps g) :
    ∀ᵐ s ∂σ, ∀ᶠ j in atTop, ∀ n ≤ Nat.sqrt (period (j+1)),
      displacement g s n = totalHeight g j (s j+n) - totalHeight g j (s j) := by
  filter_upwards [hσ.2.1, eventually_no_high_ramp hσ hg] with s hs he
  filter_upwards [he] with j hj
  intro n hn
  refine approx_displacement hs ?_
  rintro r hr ⟨t,ht,hne⟩
  exact hj r hr ⟨t, by omega, hne⟩

end StationaryWords.Walks.Critical
