-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FiberMass
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m M : ℕ} {R : ℝ}
    {X : Model k R Y} {B : Set Y} {i : Fin k}

theorem density_of_mem {y : Y} (hM : 1 ≤ M) (h : X.word y ∈ levels X B i M y) :
    ReturnDensity X B i y := by
  obtain ⟨p,hp,ht⟩ := h
  refine ⟨p,lt_of_lt_of_le (by positivity) hp,ht.congr fun N => ?_⟩
  unfold freq ravg
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Set.indicator,hit]
  simp only [mem_ofPred_eq]
  split
  · rename_i he
    exact (ite_eq_left he).symm
  · rename_i he
    exact (ite_eq_right he).symm

def missed (X : Model k R Y) (B : Set Y) (M : ℕ) :=
  {y | y ∈ B ∧ ∀ i, X.word y ∉ levels X B i M y}

private theorem power_bound (hmass : MassBound X B m)
    (ht : ∀ C, MeasurableSet C → ∀ i, Convergent X C i) (hB : MeasurableSet B)
    (hr : 2 ≤ m^k) (hmiss : MeasurableSet (missed X B M)) :
    (X.μ.real (missed X B M))^(m^k-1) ≤ ((m^k).choose 2 : ℝ) / M := by
  let C := missed X B M
  have hs : C ⊆ B := fun y h => h.1
  have h := hmass C hs hmiss (X.μ.real C * (1/M)) fun i =>
    match_limit_tail hmiss hs (ht C hmiss i) (ht B hB i) (fun y hy => hy.2 i)
  by_cases hz : X.μ.real (missed X B M) = 0
  · rw [hz,zero_pow (by omega : m^k-1 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m^k)]
  exact h.trans_eq (by unfold C; ring)

/-- Almost sure coverage and the quantitative tail follow from the
same estimate before taking roots. -/
theorem fiber_tail (hmass : MassBound X B m) (hB : MeasurableSet B) (hr : 2 ≤ m^k)
    (ht : ∀ C, MeasurableSet C → ∀ i, Convergent X C i)
    (hmeas : ∀ i M, MeasurableSet {y | X.word y ∈ levels X B i M y}) :
    (∀ᵐ y ∂X.μ.restrict B, ∃ i M, 1 ≤ M ∧ X.word y ∈ levels X B i M y) ∧
      ∀ M : ℕ, 1 ≤ M → X.μ.real (missed X B M) ≤
        (((m^k).choose 2 : ℝ) / M) ^ ((1:ℝ) / (↑(m^k-1) : ℝ)) := by
  have := X.prob
  have hme (M : ℕ) : MeasurableSet (missed X B M) := by
    unfold missed
    simp only [ofPred_and,ofPred_forall]
    exact hB.inter (MeasurableSet.iInter fun i => (hmeas i M).compl)
  have h (M : ℕ) := power_bound hmass ht hB hr (hme M)
  have hpos : 0 < ((m^k-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < m^k-1)
  constructor
  · rw [ae_restrict_iff' hB,ae_iff]
    let E := {y | ¬ (y ∈ B → ∃ i M, 1 ≤ M ∧ X.word y ∈ levels X B i M y)}
    have hu : (X.μ.real E)^(m^k-1) ≤ 0 := by
      apply ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (((m^k).choose 2):ℝ))
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hs : E ⊆ missed X B M := by
        intro y hy
        have hyB : y ∈ B := by_contra fun he => hy fun h => (he h).elim
        exact ⟨hyB,fun i hi => hy fun _ => ⟨i,M,hM,hi⟩⟩
      exact (pow_le_pow_left₀ measureReal_nonneg (measureReal_mono hs) _).trans (h M)
    change X.μ E = 0
    by_contra he
    have hp : 0 < X.μ.real E := ENNReal.toReal_pos he (measure_ne_top _ _)
    exact (pow_pos hp _).not_ge hu
  · intro M _
    rw [one_div,Real.le_rpow_inv_iff_of_pos measureReal_nonneg (by positivity) hpos,
      Real.rpow_natCast]
    exact h M

end StationaryWords.Words.Grids
