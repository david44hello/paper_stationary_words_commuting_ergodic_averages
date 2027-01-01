-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchPortion
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open MeasureTheory Filter Topology

namespace Lists

variable {ν : Law} (L : Lists ν)

/-- Every completed block, including the filler, at least doubles the
starting time. Thus the cumulative error at an endpoint is bounded
by the initial error plus twice the local rate times the endpoint. -/
private lemma accumulate (F : ℕ → ℝ) {J : ℕ} (hJ : 1 ≤ J) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ j ≥ J, ∀ i ≤ L.count j, ∀ n, edge j i ≤ n → n ≤ L.stop j i →
      |F n - F (edge j i)| ≤ δ * n) :
    ∀ n ≥ base J, |F n| ≤ |F (base J)| + 3 * δ * n := by
  let Good (n : ℕ) := |F n| ≤ |F (base J)| + 2 * δ * n
  have step (j : ℕ) (hj : J ≤ j) (i : ℕ) (hi : i ≤ L.count j)
      (hg : Good (edge j i)) : Good (L.stop j i) := by
    have hd := L.stop_double (hJ.trans hj) hi
    have hd' : 2 * (edge j i : ℝ) ≤ L.stop j i := by exact_mod_cast hd
    have hs := h j hj i hi _ (by omega) le_rfl
    unfold Good at *
    have ht := abs_add_le (F (L.stop j i) - F (edge j i)) (F (edge j i))
    rw [sub_add_cancel] at ht
    linarith [mul_le_mul_of_nonneg_left hd' hδ.le]
  have within (j : ℕ) (hj : J ≤ j) (hg : Good (base j)) (i : ℕ)
      (hi : i ≤ L.count j) : Good (edge j i) := by
    induction i with
    | zero => rwa [edge_zero]
    | succ i ih =>
      have hh := step j hj i (by omega) (ih (by omega))
      rwa [stop, ite_eq_left (show i < L.count j from hi)] at hh
  have stages (j : ℕ) (hj : J ≤ j) : Good (base j) := by
    induction j, hj using Nat.le_induction with
    | base =>
      unfold Good
      exact le_add_of_nonneg_right (by positivity)
    | succ j hj ih =>
      have hs := step j hj (L.count j) le_rfl (within j hj ih _ le_rfl)
      rwa [stop_last] at hs
  intro n hn
  obtain ⟨j,hj,hl,hu⟩ := stage_of_time hn
  obtain ⟨i,hi,hi₁,hi₂⟩ := L.in_stage hl hu
  have hg := within j hj (stages j hj) i hi
  have hs := h j hj i hi n hi₁ hi₂.le
  have ht := abs_add_le (F n - F (edge j i)) (F (edge j i))
  rw [sub_add_cancel] at ht
  unfold Good at hg
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi₁ : (edge j i : ℝ) ≤ n) hδ.le]

theorem generic [IsProbabilityMeasure ν] : Generic L.word ν := by
  intro l u
  change Tendsto (fun n => freq L.word n u) atTop (𝓝 (patternProb ν u))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (L.small_portions u (by positivity : 0 < ε/6)))
  let C := |deviation ν L.word u (base J)| + 1
  have hc : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (base J), hc.eventually_lt_const
    (by positivity : 0 < ε/2)] with n hn hn'
  have hp := (base_pos J).trans_le hn
  have hr : (0:ℝ) < n := by exact_mod_cast hp
  have hg := L.accumulate (deviation ν L.word u) (hJ J le_rfl).1
    (by positivity : 0 < ε/6) (fun j hj => (hJ j hj).2) n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (deviation_freq ν L.word u n hp) ((div_lt_iff₀ hr).mpr ?_)
  have ht := (div_lt_iff₀ hr).mp hn'
  unfold C at ht
  linarith

end Lists

end StationaryWords.Walks.WeightMatch
