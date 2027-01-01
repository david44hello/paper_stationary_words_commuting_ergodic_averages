-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.LocalGram
public import StationaryWords.LocalBudget
public import StationaryWords.LocalSmall

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology ComplexConjugate

variable {k q : ℕ}

namespace LocalReturns

/-! Conditional second moments on a fixed path. Once the budgets are
summable, the grid theorem from §3.4 applies without independence of
different field coordinates. -/

def term (c : Increments k) (a : ℕ → ℂ) (y : Field k) (n : ℕ) : ℂ :=
  a n * Y (walk c n) n y

def cut (K : ℕ) (c : Increments k) (a : ℕ → ℂ) (y : Field k) (n : ℕ) : ℂ :=
  if next^[n] c ∈ good k K then term c a y n else 0

theorem term_unit (c : Increments k) {a : ℕ → ℂ} (ha : UnitWeights a) (y : Field k) :
    UnitWeights (term c a y) := by
  intro n hn
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, moving_abs_Y, mul_one]
  exact ha n hn

theorem cut_unit (K : ℕ) (c : Increments k) {a : ℕ → ℂ} (ha : UnitWeights a)
    (y : Field k) : UnitWeights (cut K c a y) := by
  intro n hn
  unfold cut
  split
  · exact term_unit c ha y n hn
  · simp

theorem sum_le_card (f : ℕ → ℂ) (hf : UnitWeights f) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) : ‖∑ n ∈ S, f n‖ ≤ S.card := by
  calc
    _ ≤ ∑ n ∈ S, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (1 : ℝ) := Finset.sum_le_sum fun n hn => hf n (hS n hn)
    _ = _ := by simp

theorem cut_sum (K : ℕ) (c : Increments k) (a : ℕ → ℂ) (S : Finset ℕ)
    (y : Field k) :
    (∑ n ∈ S, cut K c a y n) =
      ∑ n ∈ S with next^[n] c ∈ good k K, a n * (Y (walk c n) n y : ℂ) := by
  rw [Finset.sum_filter]
  rfl

theorem budget_eq (K j : ℕ) (c : Increments k) :
    budget K j c * ((2 : ℝ)^j)^2 =
      ∑ n ∈ block j with next^[n] c ∈ good k K, (1 + 2 * (returns (next^[n] c) (2^j) : ℝ)) := by
  rw [budget, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : next^[n] c ∈ good k K
  · rw [kept, Set.indicator_of_mem h, charge, ite_eq_left h, one_div, inv_pow]
    field_simp
  · simp [kept, h]

/-- The local return bound. The field integral is conditional on a fixed increment
path. The right side is the same for every subset of this block. -/
theorem cut_energy {μ : Law k} (hk : 3 ≤ k) (hq : k ≤ q)
    (hm : MomentField q μ) (c : Increments k) (a : ℕ → ℂ) (ha : UnitWeights a)
    (K j : ℕ) (S : Finset ℕ) (hS : S ⊆ block j) :
    (∫ y, ‖∑ n ∈ S, cut K c a y n‖ ^ 2 ∂μ) ≤
      budget K j c * ((2 : ℝ)^j)^2 := by
  simp_rw [cut_sum]
  rw [budget_eq]
  refine (block_energy hk hq hm c a ha j _ ((Finset.filter_subset _ _).trans hS)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hS)
    (fun _ _ _ => by positivity)

theorem cut_tail {μ : Law k} (hk : 3 ≤ k) (hq : k ≤ q)
    (hm : MomentField q μ) (c : Increments k) (a : ℕ → ℂ) (ha : UnitWeights a)
    (K j : ℕ) (S : Finset ℕ) (hS : S ⊆ block j) {δ : ℝ} (hd : 0 < δ) :
    μ.real {y | 2 * δ * 2^j ≤ ‖∑ n ∈ S, cut K c a y n‖} ≤
      budget K j c / (2 * δ)^2 := by
  have := hm.1.1
  let F (y : Field k) := ‖∑ n ∈ S, cut K c a y n‖ ^ 2
  have hF : Measurable F := by
    unfold F
    simp_rw [cut_sum]
    unfold Y
    fun_prop
  have hi : Integrable F μ := by
    refine Integrable.of_bound hF.aestronglyMeasurable ((S.card : ℝ)^2) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (sum_le_card _ (cut_unit K c ha y) S
      (fun _ hn => block_pos (hS hn))) 2
  let r := 2 * δ * 2^j
  have hnn : 0 ≤ᵐ[μ] F := ae_of_all _ fun _ => sq_nonneg _
  have h := (mul_meas_ge_le_integral_of_nonneg hnn hi (r^2)).trans
    (cut_energy hk hq hm c a ha K j S hS)
  refine (measureReal_mono (s₂ := {y | r ^ 2 ≤ F y}) ?_).trans ?_
  · intro y hy
    exact pow_le_pow_left₀ (by unfold r; positivity : 0 ≤ r) hy 2
  rw [le_div_iff₀' (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < ((2 : ℝ)^j)^2)
  have he : (2 * δ)^2 * ((2 : ℝ)^j)^2 = r^2 := (mul_pow _ _ _).symm
  rw [mul_right_comm, he]
  exact h

/-- Apply the first Borel–Cantelli lemma to each grid, using the
conditional second-moment bound for its deterministic sublists. -/
theorem cut_cancels {μ : Law k} (hk : 3 ≤ k) (hq : k ≤ q)
    (hm : MomentField q μ) (c : Increments k) (a : ℕ → ℂ) (ha : UnitWeights a)
    (K : ℕ) (hs : Summable (fun j => budget K j c)) :
    ∀ᵐ y ∂μ, Tendsto (avg (cut K c a y)) atTop (𝓝 0) := by
  have := hm.1.1
  apply moving_grid μ (cut K c a) (cut_unit K c ha)
  intro δ hd _ S hS
  let E (j : ℕ) := {y | 2 * δ * 2^j ≤ ‖∑ n ∈ S j, cut K c a y n‖}
  have he : Summable (fun j => μ.real (E j)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun j => cut_tail hk hq hm c a ha K j (S j) (hS j) hd)
      (hs.div_const ((2 * δ)^2))
  simpa only [E, Set.mem_ofPred_eq, not_le] using Moving.ae_of_summable_real E he

/-- The discarded terms are small simultaneously at every sufficiently
long prefix. The cutoff is chosen after the increments, independently of
the field realization. -/
theorem restore (c : Increments k) (a : ℕ → ℂ) (ha : UnitWeights a)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ N : ℕ,
      (((Finset.range N).filter fun n => next^[n] c ∉ good k K).card : ℝ) ≤ ε * N)
    (y : Field k) (hy : ∀ K, Tendsto (avg (cut K c a y)) atTop (𝓝 0)) :
    Cancels a (walk c) y := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K, hK⟩ := hg (ε / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hy K) _ (half_pos he), eventually_ge_atTop 1]
    with N hN hpos
  let S := (Finset.Icc 1 N).filter fun n => next^[n] c ∉ good k K
  have hcard : (S.card : ℝ) ≤ ε / 2 * N := by
    have hs : S ⊆ (Finset.range (N+1)).filter fun n => next^[n] c ∉ good k K :=
      Finset.filter_subset_filter _ (fun i hi => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2))
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hs)) ((hK (N+1)).trans ?_)
    push_cast
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    nlinarith
  have hdrop : ‖(∑ n ∈ S, term c a y n) / (N : ℂ)‖ ≤ ε / 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀
      (by exact_mod_cast (show 0 < N from hpos) : (0 : ℝ) < N)]
    exact (sum_le_card _ (term_unit c ha y) S
      (fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)).trans hcard
  have heq : movingAvg a (walk c) y N =
      avg (cut K c a y) N + (∑ n ∈ S, term c a y n) / (N : ℂ) := by
    rw [movingAvg, avg, avg, cut_sum, ← add_div]
    exact congrArg (fun z : ℂ => z / N)
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
        (fun n => next^[n] c ∈ good k K) (term c a y)).symm
  rw [dist_zero_right] at hN
  rw [dist_zero_right, heq]
  exact (norm_add_le _ _).trans_lt (by linarith only [hN, hdrop])

theorem dyadic_case {ρ : Measure (Increments k)} {μ : Law k}
    (hk : 3 ≤ k) (hq : k ≤ q) (hρ : StationaryIncrements ρ)
    (hm : MomentField q μ) (hd : ∀ᵐ c ∂ρ, DyadicReturns c)
    (a : ℕ → ℂ) (ha : UnitWeights a) :
    ∀ᵐ x ∂ρ.prod μ, Cancels a (walk x.1) x.2 := by
  have := hρ.1
  have := hm.1.1
  have hfull : ∀ᵐ c ∂ρ, ∃ K, c ∈ good k K := hd.mono good_exists
  have hg := uniform_good hρ.2.1 (good k) measurable_good good_mono hfull
  apply cancels_prod
  filter_upwards [hg, ae_all_iff.mpr (ae_budget hρ)] with c hc hb
  have hcut := ae_all_iff.mpr (fun K => cut_cancels hk hq hm c a ha K (hb K))
  exact hcut.mono (restore c a ha hc)

end LocalReturns

/-- Theorem 3.7, including the finite-return alternative. Neither
ergodicity nor any uniform estimate over the shifted origins is assumed. -/
theorem localreturns : claimLocalreturns := by
  intro k q hk hq μ ρ hρ h a ha
  rcases h with ⟨hm, hd | hf⟩ | ⟨hm, hs⟩
  · exact LocalReturns.dyadic_case hk hq hρ hm hd a ha
  · exact LocalReturns.dyadic_case hk hq hρ hm (hf.mono LocalReturns.finite_dyadic) a ha
  · exact LocalReturns.small_case hρ hm hs a ha

end StationaryWords.Fields
