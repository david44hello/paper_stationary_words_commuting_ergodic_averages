-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.LongCycle
public import StationaryWords.PeriodVisits
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

/-- On the longer horizon apply the short-walk identity one level later. -/
theorem actual_visit_rate {σ : Measure Residues} (hσ : Odometer σ)
    {g : Waves} (hg : Ramps g) :
    ∀ᵐ s ∂σ, ∀ᶠ j in atTop, ∀ N : ℕ, period j ≤ N → N ≤ period (j+1) →
      ∀ z : ℤ, ((((Finset.range N).filter fun n => displacement g s n = z).card : ℝ) / N)
        ≤ 64 / (2:ℝ)^j := by
  filter_upwards [short_walk hσ hg] with s hs
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hs, eventually_ge_atTop 2] with j hj hj'
  intro N hlo hhi z
  let v := totalHeight g (j+1) (s (j+1))
  refine le_trans ?_ (long_cycle_bound hg hj' hlo hhi (s (j+1)) (z+v))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn,he⟩ := Finset.mem_filter.mp hn
  have he' := hj n ((Finset.mem_range.mp hn).le.trans (hhi.trans (period_growth (j+1))))
  rw [he'] at he
  exact Finset.mem_filter.mpr ⟨hn, sub_eq_iff_eq_add.mp he⟩

theorem base_visits {σ : Measure Residues} (hσ : Odometer σ)
    {g : Waves} (hg : Ramps g) : Suspension.Signs.BaseVisits g σ id := by
  filter_upwards [actual_visit_rate hσ hg] with s hs
  exact fun D => finite_displacement_counts (hs.mono fun _ hj N hlo hhi => hj N hlo hhi.le) D

/-- In tower time we count from one, allowing an extra factor for rounding. -/
theorem tower_visit_rate {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hm : Model σ b g) :
    ∀ᵐ x ∂towerLaw b σ, ∀ᶠ j in atTop, ∀ N : ℕ, period j ≤ N → N < period (j+1) →
      ∀ z : ℤ, ((((Finset.Icc 1 N).filter fun n =>
        Suspension.Signs.displacement b g n x = z).card : ℝ) / N) ≤ 256 / (2:ℝ)^j := by
  have := hm.1.1
  apply (Suspension.ae_tower_iff b).mpr
  filter_upwards [actual_visit_rate hm.1 hm.2.2] with s hs
  intro l hl
  filter_upwards [hs] with j hj
  intro N hN hN' z
  have hp : 0 < N := (odometer_period_pos _).trans_le hN
  have hv := Suspension.Signs.visit_bound (b := b) (x := (s,l)) hl g {z} (N+1)
  simp only [Finset.mem_singleton] at hv
  have hc := hj (N+1) (hN.trans (Nat.le_succ _)) hN' z
  have hsmall := (div_le_iff₀ (by positivity : (0:ℝ) < (↑(N+1) : ℝ))).mp hc
  let k := ((Finset.range (N+1)).filter fun n => displacement g s n = z).card
  have hsmall' : (k:ℝ) ≤ 64 / (2:ℝ)^j * (N+1:ℕ) := hsmall
  apply (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr
  have hinc : Finset.Icc 1 N ⊆ Finset.range (N+1) :=
    fun _ hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
  calc
    _ ≤ ((k*2 : ℕ):ℝ) := by
      apply Nat.cast_le.mpr
      refine le_trans (Finset.card_le_card ?_) hv
      intro n hn
      obtain ⟨hn,he⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hinc hn,he⟩
    _ ≤ 64 / (2:ℝ)^j * ((N+1:ℕ):ℝ) * 2 := by
      push_cast
      push_cast at hsmall'
      exact mul_le_mul_of_nonneg_right hsmall' (by norm_num)
    _ ≤ 64 / (2:ℝ)^j * (2*(N:ℝ)) * 2 := by
      have ht : ((N+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (by omega : N+1 ≤ 2*N)
      gcongr
    _ = _ := by ring

end StationaryWords.Shift
