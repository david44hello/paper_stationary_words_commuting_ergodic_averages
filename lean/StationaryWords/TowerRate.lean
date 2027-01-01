-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TowerJump
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace TowerJump
open Walks.Jumps

private theorem period_large (n : ℕ) : n < period n := by
  have hh : n < (n+1)*2^(n+4) := Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ (by positivity))
  exact (hh.trans Nat.lt_two_pow_self).trans Nat.lt_two_pow_self

private theorem last_level {J N : ℕ} (hn : period J ≤ N) :
    ∃ j ≥ J, period j ≤ N ∧ N < period (j+1) := by
  let s := (Finset.Icc J N).filter (fun i => period i ≤ N)
  have hs : s.Nonempty := ⟨J,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl,(period_large J).le.trans hn⟩,hn⟩⟩
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp (Finset.max'_mem s hs)
  obtain ⟨hl,_⟩ := Finset.mem_Icc.mp hj
  refine ⟨_, hl, hj', lt_of_not_ge fun h => ?_⟩
  exact (Nat.not_succ_le_self _) (Finset.le_max' s _
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl.trans (Nat.le_succ _),
       (period_large _).le.trans h⟩,h⟩))

private theorem log3_bound {N j : ℕ} (hn : N < period (j+1))
    (hN : 1 < (N:ℝ)) (hl : 0 < Real.log (Real.log (N:ℝ))) :
    Real.log (Real.log (Real.log (N:ℝ))) ≤ 2*(j:ℝ) + 6 := by
  let a := (j+1+1) * 2 ^ (j+1+4)
  have h₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ha : (N:ℝ) ≤ 2^(2^a:ℕ) := by exact_mod_cast hn.le
  have h₁ : Real.log N ≤ (2:ℝ)^a := by
    refine (Real.log_le_log (by positivity) ha).trans ?_
    rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity) h₂
  have hb : Real.log (Real.log N) ≤ a := by
    refine (Real.log_le_log (Real.log_pos hN) h₁).trans ?_
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (by positivity) h₂
  refine (Real.log_le_log hl hb).trans ?_
  simp only [a,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (j:ℝ)+1+1)
  nlinarith

theorem tower_light {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hm : Model σ b g) :
    ∀ᵐ x ∂towerLaw b σ, Light (fun n => Suspension.Signs.displacement b g n x) := by
  filter_upwards [tower_visit_rate hm] with x hx
  intro δ hδ η hη
  have hs : Tendsto (fun j : ℕ => 256/(2:ℝ)^j * (2*(j:ℝ) + 6)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun j : ℕ => (j:ℝ) / 2^j) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1
        (by norm_num : (1:ℝ) < 2)
    have h₂ : Tendsto (fun j : ℕ => (1536:ℝ)/2^j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have h := (h₁.const_mul 512).add h₂
    rw [mul_zero,zero_add] at h
    exact h.congr fun j => by ring
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hx.and (hs.eventually_lt_const hη))
  have hl := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (period J),eventually_gt_atTop 1,
    hl.eventually (eventually_gt_atTop 0)] with N hn hN hl'
  obtain ⟨j,hj,hP,hP'⟩ := last_level hn
  obtain ⟨h₁,h₂⟩ := hJ j hj
  refine ⟨Finset.Icc 1 N,Finset.Subset.refl _,by simpa using hδ.le,fun a => ?_⟩
  have hb := log3_bound hP' (by exact_mod_cast hN) hl'
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  convert (mul_le_mul_of_nonneg_right (h₁ N hP hP' a)
    (by positivity : 0 ≤ 2*(j:ℝ)+6)).trans h₂.le using 1
  congr!

end TowerJump

end StationaryWords.Shift
