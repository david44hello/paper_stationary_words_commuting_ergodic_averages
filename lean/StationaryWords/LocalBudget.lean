-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.LocalOrigins

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology ComplexConjugate

variable {k q : ℕ}

namespace LocalReturns
/-! Good origins bound every finite partial sum of the normalized return
counts. This makes the cutoff measurable and bounds the total expected
cost without requiring integrability of the original random series. -/

def charge (j : ℕ) (c : Increments k) : ℝ :=
  (1/2 : ℝ)^j * (1 + 2 * (returns c (2^j) : ℝ))

theorem charge_nn (j : ℕ) (c : Increments k) : 0 ≤ charge j c := by
  unfold charge
  positivity

theorem measurable_charge (j : ℕ) : Measurable (charge (k := k) j) := by
  unfold charge
  fun_prop

def good (k K : ℕ) : Set (Increments k) :=
  {c | ∀ s : Finset ℕ, ∑ j ∈ s, charge j c ≤ (K : ℝ)}

theorem measurable_good (K : ℕ) : MeasurableSet (good k K) := by
  simp only [good, Set.ofPred_forall]
  exact MeasurableSet.iInter fun s => measurableSet_le
    (Finset.measurable_fun_sum _ (fun j _ => measurable_charge j)) measurable_const

theorem good_mono : Monotone (good k) := by
  intro K L h c hc s
  exact (hc s).trans (by exact_mod_cast h)

theorem good_exists (c : Increments k) (hd : DyadicReturns c) :
    ∃ K, c ∈ good k K := by
  have hr : Summable (fun j : ℕ => (1/2 : ℝ)^j * returns c (2^j)) :=
    (summable_nat_add_iff 1).mp hd
  have hgeom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 : ℝ)/2 < 1)
  have hs : Summable (fun j => charge j c) := by
    simpa only [charge, mul_add, mul_one, mul_left_comm] using hgeom.add (hr.mul_left 2)
  obtain ⟨K, hK⟩ := exists_nat_gt (∑' j, charge j c)
  exact ⟨K, fun s => (hs.sum_le_tsum s (fun j _ => charge_nn _ _)).trans hK.le⟩

def kept (K j : ℕ) : Increments k → ℝ := (good k K).indicator (charge j)

theorem kept_nn (K j : ℕ) (c : Increments k) : 0 ≤ kept K j c := by
  by_cases h : c ∈ good k K
  · simpa only [kept, Set.indicator_of_mem h] using charge_nn j c
  · simp [kept, h]

theorem kept_sum (K : ℕ) (c : Increments k) (s : Finset ℕ) :
    ∑ j ∈ s, kept K j c ≤ (K : ℝ) := by
  by_cases h : c ∈ good k K
  · simpa only [kept, Set.indicator_of_mem h] using h s
  · simp [kept, h]

theorem measurable_kept (K j : ℕ) : Measurable (kept (k := k) K j) :=
  (measurable_charge j).indicator (measurable_good K)

variable {ρ : Measure (Increments k)}

theorem kept_integrable [IsProbabilityMeasure ρ] (K j : ℕ) : Integrable (kept K j) ρ := by
  apply Integrable.of_bound (measurable_kept K j).aestronglyMeasurable (K : ℝ)
  filter_upwards with c
  rw [Real.norm_eq_abs, abs_of_nonneg (kept_nn _ _ _)]
  simpa using kept_sum K c {j}

theorem summable_kept [IsProbabilityMeasure ρ] (K : ℕ) :
    Summable (fun j => ∫ c, kept K j c ∂ρ) := by
  apply summable_of_sum_le (c := (K : ℝ))
  · exact fun j => integral_nonneg (kept_nn K j)
  intro s
  rw [← integral_finsetSum s (f := kept K) (fun j _ => kept_integrable _ _)]
  have hi := integrable_finsetSum s (fun j _ => kept_integrable (ρ := ρ) K j)
  simpa using integral_mono hi (integrable_const (K : ℝ)) (fun c => kept_sum K c s)

/-- An average of the normalized costs based at all origins in the block. -/
def budget (K j : ℕ) (c : Increments k) : ℝ :=
  (1/2 : ℝ)^j * ∑ n ∈ block j, kept K j (next^[n] c)

theorem budget_nn (K j : ℕ) (c : Increments k) : 0 ≤ budget K j c :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => kept_nn _ _ _)

theorem budget_measurable (hρ : StationaryIncrements ρ) (K j : ℕ) :
    Measurable (budget (k := k) K j) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun n _ =>
    (measurable_kept K j).comp (hρ.2.1.iterate n).measurable)

theorem budget_integrable (hρ : StationaryIncrements ρ) (K j : ℕ) :
    Integrable (budget K j) ρ := by
  have := hρ.1
  refine Integrable.const_mul ?_ _
  exact integrable_finsetSum _ fun n _ =>
    (hρ.2.1.iterate n).integrable_comp_of_integrable (kept_integrable K j)

theorem integral_budget (hρ : StationaryIncrements ρ) (K j : ℕ) :
    (∫ c, budget K j c ∂ρ) = ∫ c, kept K j c ∂ρ := by
  have := hρ.1
  have he (n : ℕ) : (∫ c, kept K j (next^[n] c) ∂ρ) = ∫ c, kept K j c ∂ρ := by
    have hp := hρ.2.1.iterate n
    exact (integral_map hp.measurable.aemeasurable
      (measurable_kept K j).aestronglyMeasurable).symm.trans (by rw [hp.map_eq])
  unfold budget
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [he]
    rw [Finset.sum_const, block_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, ← mul_pow]
    norm_num
  · intro n _
    exact (hρ.2.1.iterate n).integrable_comp_of_integrable (kept_integrable K j)

/-- Tonelli transfers summability of expected nonnegative costs to
summability along almost every path. -/
theorem ae_budget (hρ : StationaryIncrements ρ) (K : ℕ) :
    ∀ᵐ c ∂ρ, Summable (fun j => budget K j c) := by
  have := hρ.1
  have hs : Summable (fun j => ∫ c, budget K j c ∂ρ) := by
    simp_rw [integral_budget hρ K]
    exact summable_kept K
  have hf : (∫⁻ c, ∑' j, ENNReal.ofReal (budget K j c) ∂ρ) ≠ ∞ := by
    rw [lintegral_tsum (fun j => (budget_measurable hρ K j).ennreal_ofReal.aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (budget_integrable hρ K _)
      (ae_of_all _ (budget_nn _ _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (budget_nn K j)) hs]
    exact ENNReal.ofReal_ne_top
  have hm : Measurable (fun c : Increments k => ∑' j, ENNReal.ofReal (budget K j c)) := by
    simp only [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_fun_sum _ fun j _ =>
      (budget_measurable hρ K j).ennreal_ofReal
  filter_upwards [ae_lt_top hm hf] with c hc
  have h := ENNReal.summable_toReal (f := fun j => ENNReal.ofReal (budget K j c)) hc.ne
  simpa only [ENNReal.toReal_ofReal (budget_nn K _ c)] using h

end LocalReturns

end StationaryWords.Fields
