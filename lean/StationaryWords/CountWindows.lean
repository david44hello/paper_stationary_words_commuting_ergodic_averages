-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Visits
public import StationaryWords.Motion
public import StationaryWords.Schedule
public import StationaryWords.RampMotion
public import StationaryWords.RampBudget
public import StationaryWords.RampRoom
public import StationaryWords.Tower
public import StationaryWords.Paths
public import StationaryWords.Walks
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma counts_index_le_period (j : ℕ) : j ≤ period j := by
  have hp : ∀ n : ℕ, n < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      omega
  unfold period
  calc
    j ≤ j + 1 := Nat.le_succ j
    _ ≤ (j + 1) * 2 ^ (j + 4) := by
      have h₁ : 1 ≤ (2 : ℕ) ^ (j + 4) :=
        Nat.succ_le_of_lt (by positivity)
      simpa only [mul_one] using Nat.mul_le_mul_left (j + 1) h₁
    _ ≤ 2 ^ ((j + 1) * 2 ^ (j + 4)) := (hp _).le
    _ ≤ 2 ^ (2 ^ ((j + 1) * 2 ^ (j + 4)) : ℕ) := (hp _).le

private lemma counts_greatest_spec (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ∀ k ≤ n, p k → k ≤ Nat.findGreatest p n ∧ p (Nat.findGreatest p n) := by
  induction n with
  | zero =>
    intro k hk hpk
    have he : k = 0 := by omega
    subst k
    simp [Nat.findGreatest, hpk]
  | succ n ih =>
    intro k hk hpk
    by_cases hn : p (n + 1)
    · simp [Nat.findGreatest, hn, hk]
    · have hne : k ≠ n + 1 := by
        intro he
        exact hn (he ▸ hpk)
      have hkn : k ≤ n := by omega
      simpa only [Nat.findGreatest, if_neg hn] using ih k hkn hpk

private lemma counts_period_window {J N : ℕ} (hN : period J ≤ N) :
    ∃ j : ℕ, J ≤ j ∧ period j ≤ N ∧ N < period (j + 1) := by
  let j := Nat.findGreatest (fun i => period i ≤ N) N
  have hspec (k : ℕ) (hk : period k ≤ N) : k ≤ j ∧ period j ≤ N :=
    counts_greatest_spec (fun i => period i ≤ N) N k
      ((counts_index_le_period k).trans hk) hk
  obtain ⟨hj, hlo⟩ := hspec J hN
  refine ⟨j, hj, hlo, ?_⟩
  exact lt_of_not_ge fun hge =>
    (Nat.lt_succ_self j).not_ge (hspec (j + 1) hge).1

theorem counts_finset_bound {g : Waves} {s : Residues} {N j : ℕ}
    (hcount : ∀ z : ℤ,
      ((((Finset.range N).filter fun n => displacement g s n = z).card : ℝ) / N)
        ≤ 64 / (2 : ℝ)^j) (D : Finset ℤ) :
    (((Finset.range N).filter fun n => displacement g s n ∈ D).card : ℝ) / N
      ≤ (D.card : ℝ) * 64 / (2 : ℝ)^j := by
  let A := (Finset.range N).filter fun n => displacement g s n ∈ D
  let B : ℤ → Finset ℕ := fun z =>
    (Finset.range N).filter fun n => displacement g s n = z
  have hsub : A ⊆ D.biUnion B := by
    intro n hn
    obtain ⟨hnN, hnD⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr
      ⟨displacement g s n, hnD, Finset.mem_filter.mpr ⟨hnN, rfl⟩⟩
  have hcard : A.card ≤ ∑ z ∈ D, (B z).card := by
    refine (Finset.card_le_card hsub).trans ?_
    apply Finset.card_biUnion_le
  change (A.card : ℝ) / N ≤ _
  calc
    (A.card : ℝ) / N ≤ (↑(∑ z ∈ D, (B z).card) : ℝ) / N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = ∑ z ∈ D, (((B z).card : ℝ) / N) := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ _z ∈ D, ((64 : ℝ) / (2 : ℝ)^j) :=
      Finset.sum_le_sum fun z _ => hcount z
    _ = (D.card : ℝ) * 64 / (2 : ℝ)^j := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

theorem finite_displacement_counts {g : Waves} {s : Residues}
    (h : ∀ᶠ j in atTop, ∀ N : ℕ, period j ≤ N → N < period (j+1) →
      ∀ z : ℤ, ((((Finset.range N).filter fun n => displacement g s n = z).card : ℝ) / N)
        ≤ 64 / (2:ℝ)^j) (D : Finset ℤ) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => displacement g s n ∈ D).card : ℝ) / N)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlim : Tendsto (fun j : ℕ => (D.card : ℝ) * 64 / (2 : ℝ)^j)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hsmall : ∀ᶠ j : ℕ in atTop, (D.card : ℝ) * 64 / (2 : ℝ)^j < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h.and hsmall)
  filter_upwards [eventually_ge_atTop (period J)] with N hN
  obtain ⟨j, hj, hlo, hhi⟩ := counts_period_window hN
  obtain ⟨hcount, hεj⟩ := hJ j hj
  have hn : 0 ≤
      (((Finset.range N).filter fun n => displacement g s n ∈ D).card : ℝ) / N :=
    by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact lt_of_le_of_lt (counts_finset_bound (hcount N hlo hhi) D) hεj

end StationaryWords.Shift
