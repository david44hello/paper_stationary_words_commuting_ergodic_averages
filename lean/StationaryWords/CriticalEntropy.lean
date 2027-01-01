-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TrackEntropyCover
@[expose] public section

noncomputable section
namespace StationaryWords.Walks
open MeasureTheory Filter Topology Shift.TrackEntropy
open scoped Classical

/-! ## Zero entropy of the critical scenery process in Theorem 4.3

At length period 2 j use the prefixes from the approximation property.
The same approximation works for every scenery table on an almost sure
set of walks. The probability limit only involves measurable block covers.
-/

private theorem critical_period_lower (j : ℕ) : ((2 : ℕ)^j)^3 ≤ period 2 j := by
  rw [period, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ Nat.lt_two_pow_self.le
  rw [pow_add]
  have h : j < 2^j := Nat.lt_two_pow_self
  omega

private theorem critical_index_cost {d j : ℕ}
    (hd : d ≤ 2 ^ (2^j + 2*j^2 : ℕ)) :
    Real.log (d + 1 : ℝ) ≤ (4 * Real.log 2) * ((2 : ℝ)^j)^2 := by
  have he : (2 : ℕ)^j + 2*j^2 < 4 * (2^j)^2 := by
    have hj : j ≤ 2^j := Nat.lt_two_pow_self.le
    have hsq := Nat.pow_le_pow_left hj 2
    have hpow := Nat.le_self_pow (by decide : 2 ≠ 0) (2^j)
    have hp : 0 < (2 : ℕ)^j := by positivity
    omega
  have h : d+1 ≤ 2 ^ (4 * (2^j)^2) :=
    Nat.succ_le_of_lt (hd.trans_lt (Nat.pow_lt_pow_right (by decide) he))
  have hc : (d + 1 : ℝ) ≤ (2 : ℝ) ^ (4 * (2^j)^2 : ℕ) := by exact_mod_cast h
  refine (Real.log_le_log (by positivity) hc).trans_eq ?_
  rw [Real.log_pow]
  push_cast
  ring

private theorem critical_index_bound {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, ∀ d : ℕ, d ≤ 2 ^ (2^j + 2*j^2 : ℕ) →
      Real.log (d + 1 : ℝ) ≤ δ * period 2 j := by
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hg.eventually (eventually_ge_atTop (4 * Real.log 2 / δ))] with j hj
  intro d hsize
  have h := (div_le_iff₀ hd).mp hj
  have hp : ((2 : ℝ)^j)^3 ≤ (period 2 j : ℝ) := by
    exact_mod_cast critical_period_lower j
  calc
    _ ≤ _ := critical_index_cost hsize
    _ ≤ ((2 : ℝ)^j * δ) * ((2 : ℝ)^j)^2 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = δ * ((2 : ℝ)^j)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hd.le

private theorem distance_le_mismatches (a w : Word) (n : ℕ) :
    distance (block a 1 n) (block w 1 n) ≤ mismatches a w n := by
  refine Finset.card_le_card_of_injOn (fun i : Fin n => 1+i.val) ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by dsimp; omega),
      (Finset.mem_filter.mp hi).2⟩
  · intro i _ k _ hik
    exact Fin.ext (Nat.add_left_cancel hik)

/-- Indicators of measurable events which eventually occur almost surely
converge in expectation to one. -/
private theorem prob_tendsto_one {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsProbabilityMeasure ρ] {E : ℕ → Set X} (hm : ∀ j, MeasurableSet (E j))
    (he : ∀ᵐ x ∂ρ, ∀ᶠ j in atTop, x ∈ E j) :
    Tendsto (fun j => ρ.real (E j)) atTop (𝓝 1) := by
  let f (j : ℕ) := (E j).indicator (1 : X → ℝ)
  have ht : Tendsto (fun j => ∫ x, f j x ∂ρ) atTop (𝓝 (∫ _ : X, (1 : ℝ) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro j
      exact (measurable_const.indicator (hm j)).aestronglyMeasurable
    · intro j
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ E j <;> simp [f, hx]
    · filter_upwards [he] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with j hj
      simp [f, hj]
  have hint (j : ℕ) : (∫ x, f j x ∂ρ) = ρ.real (E j) := integral_indicator_one (hm j)
  simpa only [hint, integral_const, probReal_univ, one_smul] using ht

/-- Entropy deduction for the scenery law in Theorem 4.3. -/
theorem critical_entropy {μ : WalkLaw} (hp : CriticalPath 2 μ)
    (hw : CriticalWeight (sceneryLaw μ)) : HasEntropy (sceneryLaw μ) 0 := by
  have : IsProbabilityMeasure μ := hp.1
  apply entropy_zero_of_covers ⟨hw.1, hw.2.1.toMeasurePreserving⟩
  intro δ hd _
  obtain ⟨W, η, _, hW, _, hη, ha⟩ := hp.2.2.2
  let D (j : ℕ) := (W j).image fun w => block w 1 (period 2 j)
  let E (j : ℕ) := readScenery ⁻¹' cover 0 (D j) δ
  have hm (j : ℕ) : MeasurableSet (E j) :=
    (measurableSet_cover _ _ _).preimage measurable_readScenery
  have he : ∀ᵐ x ∂μ.prod (fair ℤ), ∀ᶠ j in atTop, x ∈ E j := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := fair ℤ)).ae ha] with x hx
    filter_upwards [hx, hη.eventually_lt_const hd] with j hj hjη
    obtain ⟨w, hw, hclose⟩ := (hj x.2).2
    refine ⟨block w 1 (period 2 j), Finset.mem_image_of_mem _ hw, ?_⟩
    have hc := distance_le_mismatches (forward (readScenery x)) w (period 2 j)
    exact (Nat.cast_le.mpr hc).trans
      (hclose.trans (mul_le_mul_of_nonneg_right hjη.le (Nat.cast_nonneg _)))
  have ht := prob_tendsto_one hm he
  obtain ⟨j, hsize, hmass⟩ := ((critical_index_bound hd).and
    (ht.eventually_const_lt (sub_lt_self (1 : ℝ) hd))).exists
  refine ⟨period 2 j, 0, D j, by unfold period; positivity,
    hsize _ (Finset.card_image_le.trans (hW j).1), ?_⟩
  rw [sceneryLaw, measureReal_def, Measure.map_apply measurable_readScenery
    (measurableSet_cover _ _ _)]
  exact hmass.le

end StationaryWords.Walks
