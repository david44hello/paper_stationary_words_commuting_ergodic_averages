-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Uniform
public import StationaryWords.Correlation
public import StationaryWords.Residual
public import StationaryWords.NameOrbit
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

theorem measurable_matches (a : Word) : MeasurableSet {z | Matches a z} := by
  have h (v : ℝ) : MeasurableSet {z | MapClusterPt v atTop (corr a z)} := by
    simp only [cluster_iff_balls, Set.ofPred_forall, Set.ofPred_exists]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun n => ?_
    by_cases hn : n ≥ N
    · simp only [hn, true_and]
      have hcont : Continuous (fun z => corr a z n) :=
        (continuous_corr n).comp (continuous_const.prodMk continuous_id)
      exact (Metric.isOpen_ball.preimage hcont).measurableSet
    · simp [hn]
  exact (h 1).inter (h (-1))

variable {b : Schedule} {g : Waves} {F : ℕ → State → Bool} {ε : ℝ}

/-- Control of every prefix gives control on the particular prefixes assigned
to a partner at this stage. -/
theorem corr_stabilization {x : State} {δ : ℝ} {j n : ℕ} (a : Word)
    (he : (∑ i ∈ Finset.range (n+1),
        |sign (stabilizedSign F ((T b g)^[i+1] x)) - sign (F j ((T b g)^[i+1] x))|) ≤
        2 * δ * (n+1 : ℕ)) :
    |corr a (name b g (stabilizedSign F) x) n - corr a (name b g (F j) x) n| ≤ 2 * δ := by
  rw [corr_eq, corr_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast,
    inv_mul_le_iff₀ (by positivity), mul_comm ((n+1 : ℕ) : ℝ)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ he)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul, sign_abs, one_mul]
  simp [name, show ∀ i : ℕ, (0:ℤ) ≤ (i:ℤ) + 1 by omega]

/-- A stage-j prefix match of either orientation. Indices of corr are
one less than the length of the matched prefix. -/
def StageHit (b : Schedule) (g : Waves) (F : ℕ → State → Bool)
    (ε : ℝ) (a : Word) (v : ℝ) (x : State) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∃ n ≥ j,
    |corr a (name b g (F j) x) n - v| ≤ 10 * tileTolerance ε (j+1) + 2 / 2^(j+1)

theorem stage_cluster {x : State} {a : Word} {v : ℝ} (hs : StageHit b g F ε a v x)
    (he : ∀ᶠ j in atTop, ∀ n : ℕ,
      (∑ i ∈ Finset.range (n+1),
        |sign (stabilizedSign F ((T b g)^[i+1] x)) - sign (F j ((T b g)^[i+1] x))|) ≤
        2 * tileTolerance ε (j+1) * (n+1 : ℕ)) :
    MapClusterPt v atTop (corr a (name b g (stabilizedSign F) x)) := by
  have hδ : Tendsto (fun j : ℕ => 12 * tileTolerance ε (j+1) + 2 / (2:ℝ)^(j+1))
      atTop (𝓝 0) := by
    have ht := (tileTolerance_tendsto ε).comp (tendsto_add_atTop_nat 1)
    have hp : Tendsto (fun j : ℕ => (2:ℝ)^(j+1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using (ht.const_mul 12).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hp)
  rw [cluster_iff_balls]
  intro k N
  obtain ⟨j,⟨n,hn,hc⟩,hj,hN,hsmall⟩ :=
    (hs.and (he.and ((eventually_ge_atTop N).and
      (hδ.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/((k:ℝ)+1))))))).exists
  refine ⟨n,hN.trans hn,?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  refine lt_of_le_of_lt (abs_sub_le _ (corr a (name b g (F j) x) n) v) ?_
  linarith only [corr_stabilization a (hj n), hsmall, hc]

end StationaryWords.Shift
