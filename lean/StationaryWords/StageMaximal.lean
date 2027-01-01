-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Uniform
public import StationaryWords.Correlation
public import StationaryWords.External.Paglino.Birkhoff
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private def dis (F : ℕ → State → Bool) (j : ℕ) (p : State) : ℝ :=
  if stabilizedSign F p ≠ F j p then 1 else 0

private lemma abs_sign_sub_sign_eq_two_dis (F : ℕ → State → Bool) (j : ℕ) (p : State) :
    |sign (stabilizedSign F p) - sign (F j p)| = 2 * dis F j p := by
  unfold dis sign
  cases stabilizedSign F p <;> cases F j p <;> norm_num

private lemma measurableSet_dis {F : ℕ → State → Bool} (hF : ∀ j, Measurable (F j)) (j : ℕ) :
    MeasurableSet {p | stabilizedSign F p ≠ F j p} :=
  (measurableSet_eq_fun (measurable_stabilizedSign hF) (hF j)).compl

private lemma dis_eq_indicator (F : ℕ → State → Bool) (j : ℕ) :
    dis F j = ({p | stabilizedSign F p ≠ F j p}).indicator (1 : State → ℝ) := by
  ext p
  simp [dis, Set.indicator_apply]

private lemma measurable_dis {F : ℕ → State → Bool} (hF : ∀ j, Measurable (F j)) (j : ℕ) :
    Measurable (dis F j) := by
  rw [dis_eq_indicator]
  exact measurable_const.indicator (measurableSet_dis hF j)

private lemma integrable_dis {μ : Measure State} [IsProbabilityMeasure μ]
    {F : ℕ → State → Bool} (hF : ∀ j, Measurable (F j)) (j : ℕ) :
    Integrable (dis F j) μ := by
  refine Integrable.of_bound (measurable_dis hF j).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
  unfold dis
  split_ifs <;> norm_num

private lemma integral_dis_eq_measureReal {μ : Measure State} [IsProbabilityMeasure μ]
    {F : ℕ → State → Bool} (hF : ∀ j, Measurable (F j)) (j : ℕ) :
    (∫ p, dis F j p ∂μ) = μ.real {p | stabilizedSign F p ≠ F j p} := by
  rw [dis_eq_indicator, integral_indicator_one (measurableSet_dis hF j)]

private lemma norm_dis_eq (F : ℕ → State → Bool) (j : ℕ) (p : State) :
    ‖dis F j p‖ = dis F j p := by
  unfold dis
  split_ifs <;> norm_num

private lemma norm_dis_fun_eq (F : ℕ → State → Bool) (j : ℕ) :
    (fun p => ‖dis F j p‖) = dis F j := by
  ext p
  exact norm_dis_eq F j p

private lemma integral_norm_dis {μ : Measure State} [IsProbabilityMeasure μ]
    {F : ℕ → State → Bool} (hF : ∀ j, Measurable (F j)) (j : ℕ) :
    (∫ p, ‖dis F j p‖ ∂μ) = μ.real {p | stabilizedSign F p ≠ F j p} := by
  simp_rw [norm_dis_eq]
  exact integral_dis_eq_measureReal hF j

private lemma summable_tileTolerance (ε : ℝ) :
    Summable (fun j : ℕ => (8 : ℝ) * tileTolerance ε (j + 1) / 3) := by
  have h_eq : (fun j : ℕ => (8 : ℝ) * tileTolerance ε (j + 1) / 3) =
      fun j : ℕ => (8 * min 1 ε / (3 * 2 ^ 7)) * ((1 / 2 : ℝ) ^ j) := by
    ext j
    unfold tileTolerance
    have : (2 : ℝ) ^ (j + 1 + 6) = (2 : ℝ) ^ 7 * (2 : ℝ) ^ j := by
      rw [show j + 1 + 6 = 7 + j by omega, pow_add]
    rw [this, one_div_pow]
    ring
  rw [h_eq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma measureReal_bad_le {μ : Measure State} [IsProbabilityMeasure μ]
    {U : State → State} (hU : MeasurePreserving U μ μ)
    {F : ℕ → State → Bool} (hF : ∀ j, Measurable (F j)) {ε : ℝ}
    (hε : 0 < ε) (hc : ChangeBounds μ F (tileChangeBudget ε)) (j : ℕ) :
    μ.real {y | (tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) y} ≤
      8 * tileTolerance ε (j + 1) / 3 := by
  have hδ : 0 < tileTolerance ε (j + 1) := tileTolerance_pos hε (j + 1)
  have hmax := mul_measureReal_lt_birkhoffAverageSup_le_norm μ hU (integrable_dis hF j)
    (tileTolerance ε (j + 1))
  rw [norm_dis_fun_eq, integral_dis_eq_measureReal hF j] at hmax
  have htail := tile_tail_error hc j
  have hcomb : tileTolerance ε (j + 1) *
      μ.real {y | (tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) y} ≤
      tileTolerance ε (j + 1) * (8 * tileTolerance ε (j + 1) / 3) := by
    calc tileTolerance ε (j + 1) *
          μ.real {y | (tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) y}
        ≤ μ.real {p | stabilizedSign F p ≠ F j p} := hmax
      _ ≤ 8 * tileTolerance ε (j + 1) ^ 2 / 3 := htail
      _ = tileTolerance ε (j + 1) * (8 * tileTolerance ε (j + 1) / 3) := by ring
  exact le_of_mul_le_mul_left hcomb hδ

private lemma sum_bad_measure_lt_top {μ : Measure State} [IsProbabilityMeasure μ]
    {U : State → State} (hU : MeasurePreserving U μ μ)
    {F : ℕ → State → Bool} (hF : ∀ j, Measurable (F j)) {ε : ℝ}
    (hε : 0 < ε) (hc : ChangeBounds μ F (tileChangeBudget ε)) :
    (∑' j : ℕ, μ {y | (tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) y}) < ⊤ := by
  have h_nonneg : ∀ j : ℕ, 0 ≤ 8 * tileTolerance ε (j + 1) / 3 := by
    intro j
    have := tileTolerance_pos hε (j + 1)
    positivity
  have h_le : ∀ j : ℕ,
      μ {y | (tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) y} ≤
        ENNReal.ofReal (8 * tileTolerance ε (j + 1) / 3) := by
    intro j
    rw [← MeasureTheory.ofReal_measureReal (s := {y | (tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) y})]
    exact ENNReal.ofReal_le_ofReal (measureReal_bad_le hU hF hε hc j)
  calc
    (∑' j : ℕ, μ {y | (tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) y})
      ≤ ∑' j : ℕ, ENNReal.ofReal (8 * tileTolerance ε (j + 1) / 3) := ENNReal.tsum_le_tsum h_le
    _ = ENNReal.ofReal (∑' j : ℕ, (8 * tileTolerance ε (j + 1) / 3)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg h_nonneg (summable_tileTolerance ε)]
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma birkhoffSum_le_of_birkhoffAverageSup_le
    {U : State → State} {F : ℕ → State → Bool} {ε : ℝ} {j : ℕ} {y : State}
    (hy : ¬ ((tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) y)) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), dis F j (U^[i] y)) ≤ tileTolerance ε (j + 1) * (n + 1 : ℕ) := by
  rw [not_lt, birkhoffAverageSup, iSup_le_iff] at hy
  have hn := hy (n + 1)
  have hcast : ((birkhoffAverage ℝ U (dis F j) (n + 1) y : ℝ) : EReal) ≤ (tileTolerance ε (j + 1) : EReal) := hn
  rw [EReal.coe_le_coe_iff] at hcast
  rw [birkhoffAverage, birkhoffSum] at hcast
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [smul_eq_mul, inv_mul_le_iff₀ hpos] at hcast
  linarith

theorem eventual_stage_error {μ : Measure State} [IsProbabilityMeasure μ]
    {U : State → State} (hU : MeasurePreserving U μ μ)
    {F : ℕ → State → Bool} (hF : ∀ j, Measurable (F j)) {ε : ℝ}
    (hε : 0 < ε) (hc : ChangeBounds μ F (tileChangeBudget ε)) :
    ∀ᵐ x ∂μ, ∀ᶠ j in atTop, ∀ n : ℕ,
      (∑ i ∈ Finset.range (n+1),
        |sign (stabilizedSign F (U^[i+1] x)) - sign (F j (U^[i+1] x))|) ≤
        2 * tileTolerance ε (j+1) * (n+1 : ℕ) := by
  have hae : ∀ᵐ y ∂μ, ∀ᶠ j in atTop,
      y ∉ {z | (tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) z} :=
    ae_eventually_notMem (sum_bad_measure_lt_top hU hF hε hc).ne
  have hae_U : ∀ᵐ x ∂μ, ∀ᶠ j in atTop,
      U x ∉ {z | (tileTolerance ε (j + 1) : EReal) < birkhoffAverageSup U (dis F j) z} :=
    hU.quasiMeasurePreserving.ae hae
  filter_upwards [hae_U] with x hx
  filter_upwards [hx] with j hj n
  have hsum : (∑ i ∈ Finset.range (n + 1),
      |sign (stabilizedSign F (U^[i + 1] x)) - sign (F j (U^[i + 1] x))|) =
      2 * ∑ i ∈ Finset.range (n + 1), dis F j (U^[i] (U x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply, abs_sign_sub_sign_eq_two_dis]
  rw [hsum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (birkhoffSum_le_of_birkhoffAverageSup_le hj n) (by norm_num)

end StationaryWords.Shift
