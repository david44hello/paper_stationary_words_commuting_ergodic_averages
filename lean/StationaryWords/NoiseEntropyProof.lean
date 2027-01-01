-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
public import StationaryWords.WeightDistance
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.DistanceProof
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

private lemma pattern_sum_one (ν : Law) [IsProbabilityMeasure ν] (l : ℕ) :
    (∑ u : Fin l → Bool, patternProb ν u) = 1 := by
  let read : Name → Fin l → Bool := fun z => block (forward z) 1 l
  let E : (Fin l → Bool) → Set Name := fun u => read ⁻¹' {u}
  have hm : Measurable read := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun z : Name => z ((1 + i.val : ℕ) : ℤ))
    exact measurable_pi_apply _
  have hE : ∀ u, MeasurableSet (E u) := fun u =>
    hm (measurableSet_singleton u)
  have hd : Pairwise (fun u v => Disjoint (E u) (E v)) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro z hzu hzv
    change read z = u at hzu
    change read z = v at hzv
    exact huv (hzu.symm.trans hzv)
  have hu : (⋃ u, E u) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    exact Set.mem_iUnion.mpr ⟨read z, rfl⟩
  have hμ : ν (⋃ u, E u) = ∑' u, ν (E u) :=
    measure_iUnion hd hE
  rw [hu, measure_univ, tsum_fintype] at hμ
  change (∑ u, (ν (E u)).toReal) = 1
  rw [← ENNReal.toReal_sum (fun u _ => measure_ne_top ν (E u)),
    ← hμ, ENNReal.toReal_one]

private lemma entropy_mul (x y : ℝ) :
    Real.negMulLog (x * y) =
      Real.negMulLog x * y + x * Real.negMulLog y := by
  by_cases hx : x = 0
  · simp [hx, Real.negMulLog]
  by_cases hy : y = 0
  · simp [hy, Real.negMulLog]
  simp only [Real.negMulLog, Real.log_mul hx hy]
  ring

private lemma entropy_merge {I : Type} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    Real.negMulLog (∑ i, p i) ≤ ∑ i, Real.negMulLog (p i) := by
  have hdef (x : ℝ) : Real.negMulLog x = x * (-Real.log x) := by
    unfold Real.negMulLog
    ring
  simp only [hdef, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases hzero : p i = 0
  · simp [hzero]
  have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hzero)
  have hle : p i ≤ ∑ j, p j :=
    Finset.single_le_sum (fun j _ => hp j) hi
  exact mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log hpos hle)) (hp i)

private lemma entropy_concavity {I : Type} [Fintype I]
    (p x : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) :
    (∑ i, p i * Real.negMulLog (x i)) ≤
      Real.negMulLog (∑ i, p i * x i) := by
  have hmem : ∀ i ∈ (Finset.univ : Finset I), x i ∈ Set.Ici (0 : ℝ) :=
    fun i _ => hx i
  simpa only [smul_eq_mul] using
    Real.concaveOn_negMulLog.le_map_sum (fun i _ => hp i) hp₁ hmem

private lemma mixture_entropy_bounds {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : I → J → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hq : ∀ i j, 0 ≤ q i j) (hq₁ : ∀ i, ∑ j, q i j = 1)
    (hqt : ∀ i, ∑ j, Real.negMulLog (q i j) = t) :
    t ≤ (∑ j, Real.negMulLog (∑ i, p i * q i j)) ∧
    (∑ j, Real.negMulLog (∑ i, p i * q i j)) ≤
      (∑ i, Real.negMulLog (p i)) + t := by
  have hcond : (∑ j, ∑ i, p i * Real.negMulLog (q i j)) = t := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hqt, ← Finset.sum_mul, hp₁, one_mul]
  have hinput : (∑ j, ∑ i, Real.negMulLog (p i) * q i j) =
      ∑ i, Real.negMulLog (p i) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hq₁, mul_one]
  constructor
  · calc
      t = ∑ j, ∑ i, p i * Real.negMulLog (q i j) := hcond.symm
      _ ≤ ∑ j, Real.negMulLog (∑ i, p i * q i j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact entropy_concavity p (fun i => q i j) hp hp₁ (fun i => hq i j)
  · calc
      (∑ j, Real.negMulLog (∑ i, p i * q i j)) ≤
          ∑ j, ∑ i, Real.negMulLog (p i * q i j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact entropy_merge (fun i => p i * q i j)
          (fun i => mul_nonneg (hp i) (hq i j))
      _ = (∑ i, Real.negMulLog (p i)) + t := by
        simp only [entropy_mul, Finset.sum_add_distrib, hinput, hcond]

private def noiseWeight (h : ℝ) (b c : Bool) : ℝ :=
  if b = c then (1 + rho h) / 2 else (1 - rho h) / 2

private lemma noiseWeight_nonneg {h : ℝ} (hh : h ∈ entropyRange)
    (b c : Bool) : 0 ≤ noiseWeight h b c := by
  obtain ⟨h₀, h₁⟩ := rho_mem hh
  unfold noiseWeight
  split <;> linarith

private lemma noiseWeight_sum (h : ℝ) (b : Bool) :
    (∑ c : Bool, noiseWeight h b c) = 1 := by
  cases b <;> simp [Fintype.sum_bool, noiseWeight] <;> ring

private lemma noiseWeight_entropy {h : ℝ} (hh : h ∈ entropyRange)
    (b : Bool) : (∑ c : Bool, Real.negMulLog (noiseWeight h b c)) = h := by
  have hplus : (1 + rho h) / 2 = 1 - halfEntropyInverse h := by
    unfold rho
    ring
  have hminus : (1 - rho h) / 2 = halfEntropyInverse h := by
    unfold rho
    ring
  have hbin (x : ℝ) :
      Real.binEntropy x = Real.negMulLog x + Real.negMulLog (1 - x) := by
    exact Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub x
  calc
    (∑ c : Bool, Real.negMulLog (noiseWeight h b c)) =
        Real.binEntropy (halfEntropyInverse h) := by
      rw [hbin]
      cases b <;>
        simp [Fintype.sum_bool, noiseWeight, hplus, hminus, add_comm]
    _ = h := (halfEntropy_spec hh).2

private def prependWord (l : ℕ) :
    Bool × (Fin l → Bool) ≃ (Fin (l + 1) → Bool) where
  toFun p i := Fin.cases (motive := fun _ => Bool) p.1 p.2 i
  invFun u := (u 0, fun i => u i.succ)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      cases i
      rfl
  right_inv u := by
    funext i
    cases i using Fin.cases <;> rfl

private def noiseBlock {l : ℕ} (h : ℝ) (v u : Fin l → Bool) : ℝ :=
  ∏ i, noiseWeight h (v i) (u i)

private lemma noiseBlock_nonneg {h : ℝ} (hh : h ∈ entropyRange)
    {l : ℕ} (v u : Fin l → Bool) : 0 ≤ noiseBlock h v u := by
  exact Finset.prod_nonneg fun i _ => noiseWeight_nonneg hh (v i) (u i)

private lemma noiseBlock_stats {h : ℝ} (hh : h ∈ entropyRange)
    (l : ℕ) (v : Fin l → Bool) :
    (∑ u, noiseBlock h v u) = 1 ∧
    (∑ u, Real.negMulLog (noiseBlock h v u)) = (l : ℝ) * h := by
  induction l with
  | zero =>
    simp [noiseBlock, Real.negMulLog, Fintype.card_fun]
  | succ l ih =>
    let w : Fin l → Bool := fun i => v i.succ
    obtain ⟨hw, hwent⟩ := ih w
    have hstep (b : Bool) (u : Fin l → Bool) :
        noiseBlock h v (prependWord l (b, u)) =
          noiseWeight h (v 0) b * noiseBlock h w u := by
      unfold noiseBlock
      rw [Fin.prod_univ_succ]
      rfl
    constructor
    · rw [← (prependWord l).sum_comp (noiseBlock h v), Fintype.sum_prod_type]
      simp only [hstep, ← Finset.mul_sum, hw, mul_one, noiseWeight_sum]
    · rw [← (prependWord l).sum_comp
        (fun u => Real.negMulLog (noiseBlock h v u)), Fintype.sum_prod_type]
      simp only [hstep, entropy_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw, hwent, mul_one, ← Finset.sum_mul,
        noiseWeight_sum, noiseWeight_entropy hh, one_mul, Nat.cast_succ]
      ring

private lemma noisy_block_bounds {ν : Law} {σ : ℝ → Law}
    (hν : Stationary ν) (hn : NoisyPatterns ν σ)
    {h : ℝ} (hh : h ∈ entropyRange) (l : ℕ) :
    (l : ℝ) * h ≤ blockEntropy (σ h) l ∧
    blockEntropy (σ h) l ≤ blockEntropy ν l + (l : ℝ) * h := by
  letI : IsProbabilityMeasure ν := hν.1
  have hp : ∀ v : Fin l → Bool, 0 ≤ patternProb ν v :=
    fun _ => ENNReal.toReal_nonneg
  have hbounds := mixture_entropy_bounds
    (fun v : Fin l → Bool => patternProb ν v)
    (fun v u : Fin l → Bool => noiseBlock h v u)
    ((l : ℝ) * h) hp (pattern_sum_one ν l)
    (fun v u => noiseBlock_nonneg hh v u)
    (fun v => (noiseBlock_stats hh l v).1)
    (fun v => (noiseBlock_stats hh l v).2)
  unfold blockEntropy
  simp only [(hn h hh).2 l]
  exact hbounds

theorem proveNoiseEntropy : targetNoiseEntropy := by
  intro ν σ hν hz hn h hh
  unfold HasEntropy at hz ⊢
  have hc : Tendsto (fun _ : ℕ => h) atTop (𝓝 h) := tendsto_const_nhds
  have hupper := hz.add hc
  rw [zero_add] at hupper
  have hbounds : ∀ᶠ l : ℕ in atTop,
      h ≤ blockEntropy (σ h) l / (l : ℝ) ∧
      blockEntropy (σ h) l / (l : ℝ) ≤ blockEntropy ν l / (l : ℝ) + h := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hcancel : (l : ℝ) * h / (l : ℝ) = h := by
      field_simp
    obtain ⟨hlo, hhi⟩ := noisy_block_bounds hν hn hh l
    constructor
    · calc
        h = (l : ℝ) * h / (l : ℝ) := hcancel.symm
        _ ≤ blockEntropy (σ h) l / (l : ℝ) :=
          div_le_div_of_nonneg_right hlo hl'.le
    · calc
        blockEntropy (σ h) l / (l : ℝ) ≤
            (blockEntropy ν l + (l : ℝ) * h) / (l : ℝ) :=
          div_le_div_of_nonneg_right hhi hl'.le
        _ = blockEntropy ν l / (l : ℝ) + h := by
          rw [add_div, hcancel]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hupper
    (hbounds.mono fun _ hb => hb.1) (hbounds.mono fun _ hb => hb.2)

end StationaryWords.Walks.DistanceProof
