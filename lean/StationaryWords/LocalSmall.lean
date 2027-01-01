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
/-! From small local returns to the occupation summability test of 3.4.
Use log j for j large. Including the first visit in the upper bound also
absorbs the endpoint in the return count. -/

def rate (j : ℕ) (c : Increments k) : ℝ :=
  (1 + (returns c (2^j) : ℝ)) * Real.log j / 2^j

theorem rate_zero (c : Increments k) (h : SmallReturns c) :
    Tendsto (fun j => rate j c) atTop (𝓝 0) := by
  have ht := h.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have hn : Tendsto (fun j : ℕ => (j : ℝ) / 2^j) atTop (𝓝 0) := by
    simpa only [pow_one] using
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have hu := hn.add (ht.const_mul 2)
  rw [mul_zero, add_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hj)))
      (by positivity)
  · have hl := Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hl.eventually (eventually_ge_atTop (-(2 * Real.log (Real.log 2))))] with j hj hlog
    have hj' : 0 < (j : ℝ) := by positivity
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcomp : Real.log j ≤ 2 * Real.log (Real.log ((2:ℝ)^j)) := by
      rw [Real.log_pow, Real.log_mul hj'.ne' h2.ne']
      change -(2 * Real.log (Real.log 2)) ≤ Real.log j at hlog
      linarith
    simp only [rate, Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by
      linarith [Real.log_le_self hj'.le, mul_le_mul_of_nonneg_left hcomp
        (by positivity : 0 ≤ (returns c (2^j) : ℝ))]) (by positivity)

def late (k : ℕ) (η : ℝ) (K : ℕ) : Set (Increments k) :=
  {c | ∀ j ≥ K, rate j c ≤ η}

theorem measurable_late (η : ℝ) (K : ℕ) : MeasurableSet (late k η K) := by
  simp only [late, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (show Measurable (rate (k := k) j) by unfold rate; fun_prop)
      measurable_const

theorem late_mono (η : ℝ) : Monotone (late k η) :=
  fun _ _ h _ hc j hj => hc j (h.trans hj)

/-- In a fixed block, count each start from its first good occurrence.
All later good visits are among the returns to that origin. -/
theorem late_visits (c : Increments k) (η : ℝ) (hη : 0 < η)
    {K j : ℕ} (hK : K ≤ j) (hj : 1 ≤ j) (v : Site k) :
    let B := (block j).filter fun n => next^[n] c ∈ late k η K
    (((B.filter fun n => walk c n = v).card : ℝ) * Real.log j) ≤ η * 2^j := by
  intro B
  let S := B.filter fun n => walk c n = v
  by_cases h : S.Nonempty
  · let n := S.min' h
    obtain ⟨hn, hnv⟩ := Finset.mem_filter.mp (S.min'_mem h)
    obtain ⟨hnB, hnG⟩ := Finset.mem_filter.mp hn
    have hf : S.card ≤ 1 + returns (next^[n] c) (2^j) := by
      refine forward_bound c j n hnB S
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_
      exact fun m hm => ⟨S.min'_le m hm, (Finset.mem_filter.mp hm).2.trans hnv.symm⟩
    have hl : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj)
    have he : (1 + (returns (next^[n] c) (2^j) : ℝ)) * Real.log j ≤ η * 2^j :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2^j)).mp (hnG j hK)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hf) hl).trans he
  · change (S.card : ℝ) * _ ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

theorem occupation_bound (c : Increments k) {δ η b : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 < η) (ht : η ≤ δ * b / 4) (K : ℕ)
    (hgood : ∀ N : ℕ, (((Finset.range N).filter fun n => next^[n] c ∉ late k η K).card : ℝ)
      ≤ δ / 4 * N) (j : ℕ) (hK : K ≤ j) (hj : 1 ≤ j) :
    2 * Real.log j ≤ (occupation (walk c) j δ : ℝ) * b := by
  let Filt (n : ℕ) := next^[n] c ∈ late k η K
  let B := (block j).filter Filt
  let R := (block j).filter fun n => ¬ Filt n
  have hR : (R.card : ℝ) ≤ δ / 2 * 2^j := by
    have hcard : R.card ≤ ((Finset.range (2^(j+1))).filter fun n =>
        next^[n] c ∉ late k η K).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hb, hr⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2, hr⟩
    refine le_trans (by exact_mod_cast hcard) ((hgood (2^(j+1))).trans ?_)
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)
  obtain ⟨F, hF, hV⟩ := occupation_attained (walk c) j hd'.le
  let W := B.filter fun n => walk c n ∈ F
  have hW : δ / 2 * 2^j ≤ (W.card : ℝ) := by
    have hs : (block j).filter (fun n => walk c n ∈ F) ⊆ W ∪ R := by
      intro n hn
      obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hn
      by_cases hn : Filt n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb, hn⟩, hv⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hn⟩)
    have h : (visits (walk c) j F : ℝ) ≤ W.card + (R.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    linarith
  have hsum : (W.card : ℝ) * Real.log j ≤ (F.card : ℝ) * (η * 2 ^ j) := by
    have heq : W.card = ∑ v ∈ F, (B.filter fun n => walk c n = v).card :=
      (Finset.sum_card_fiberwise_eq_card_filter B F (walk c)).symm
    rw [heq, Nat.cast_sum, Finset.sum_mul]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := F) (fun v _ => late_visits c η he hK hj v)
  have hl := mul_le_mul_of_nonneg_right hW
    (Real.log_nonneg (show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj))
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 2^j))
    (Nat.cast_nonneg (α := ℝ) F.card)
  rw [← hF]
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < δ * 2^j)
  linarith only [hl, hsum, hu]

/-- A countable choice of return tolerances gives one conull set for
all mass fractions and all positive constants in the lower bound. -/
theorem occupation_growth {ρ : Measure (Increments k)}
    (hρ : StationaryIncrements ρ) (h : ∀ᵐ c ∂ρ, SmallReturns c) :
    ∀ᵐ c ∂ρ, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ b : ℝ, 0 < b →
      ∀ᶠ j : ℕ in atTop, 2 * Real.log j ≤ (occupation (walk c) j δ : ℝ) * b := by
  have := hρ.1
  let η (p : ℕ) := 1 / ((p : ℝ) + 1)
  have hp (p : ℕ) : 0 < η p := by unfold η; positivity
  have hfull (p : ℕ) : ∀ᵐ c ∂ρ, ∃ K, c ∈ late k (η p) K := by
    filter_upwards [h] with c hc
    exact eventually_atTop.mp ((rate_zero c hc).eventually (ge_mem_nhds (hp p)))
  have hg (p : ℕ) := uniform_good hρ.2.1 (late k (η p))
    (measurable_late _) (late_mono _) (hfull p)
  filter_upwards [ae_all_iff.mpr hg] with c hc
  intro δ hd hd' b hb
  obtain ⟨p, ht⟩ := exists_nat_one_div_lt (by positivity : 0 < δ * b / 4)
  obtain ⟨K, hK⟩ := hc p (δ / 4) (by positivity)
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1] with j hj hj'
  exact occupation_bound c hd hd' (hp p) ht.le K hK j hj hj'

/-- The full return-count growth conclusion, simultaneously in δ.
For j ≥ 2 we have log(j+2) ≤ 2 log j. -/
theorem occupation_tendsto {ρ : Measure (Increments k)}
    (hρ : StationaryIncrements ρ) (h : ∀ᵐ c ∂ρ, SmallReturns c) :
    ∀ᵐ c ∂ρ, ∀ δ : ℝ, 0 < δ → δ < 1 →
      Tendsto (fun j => (occupation (walk c) j δ : ℝ) / Real.log ((j : ℝ) + 2))
        atTop atTop := by
  filter_upwards [occupation_growth hρ h] with c hc
  intro δ hd hd'
  apply tendsto_atTop.2
  intro B
  let C := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [hc δ hd hd' (1 / C) (by positivity), eventually_ge_atTop 2] with j hj h2
  have h2' : (2 : ℝ) ≤ j := by exact_mod_cast h2
  have hl : Real.log ((j : ℝ) + 2) ≤ 2 * Real.log j := by
    have hb : (j : ℝ) + 2 ≤ (j : ℝ)^2 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hb
  have hl' : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
  rw [mul_one_div] at hj
  apply (le_max_right (1 : ℝ) B).trans
  apply (le_div_iff₀' hl').mpr
  exact (le_div_iff₀ hC).mp (hl.trans hj)

/-- Take b = log 2 to dominate the heavy-visit series by the p-series
of exponent two. -/
theorem heavy_of_small {ρ : Measure (Increments k)}
    (hρ : StationaryIncrements ρ) (h : ∀ᵐ c ∂ρ, SmallReturns c) :
    ∀ᵐ c ∂ρ, HeavyVisits (walk c) := by
  filter_upwards [occupation_growth hρ h] with c hc
  intro δ hd hd'
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  filter_upwards [hc δ hd hd' _ hl, eventually_ge_atTop 1] with j ho hj'
  have hpj : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj')
  let m := occupation (walk c) j δ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1/2)^m)]
  calc
    (1/2 : ℝ)^m = Real.exp (-((m : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp [one_div]
    _ ≤ Real.exp (-(2 * Real.log j)) := Real.exp_le_exp.mpr (neg_le_neg ho)
    _ = 1 / (j : ℝ)^2 := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hpj, pow_two, one_div]

theorem small_case {ρ : Measure (Increments k)} {μ : Law k}
    (hρ : StationaryIncrements ρ) (hm : FromConstruction q μ)
    (h : ∀ᵐ c ∂ρ, SmallReturns c) (a : ℕ → ℂ) (ha : UnitWeights a) :
    ∀ᵐ x ∂ρ.prod μ, Cancels a (walk x.1) x.2 := by
  obtain ⟨p, ν, _, hν, rfl⟩ := hm
  have := hν.1
  have := flatLaw_probability p ν
  apply cancels_prod
  filter_upwards [heavy_of_small hρ h, hρ.2.2] with c hc hl
  exact (movingcorner k p (walk c) (walk_inLayer c hl)).1 hc ν hν a ha

end LocalReturns

end StationaryWords.Fields
