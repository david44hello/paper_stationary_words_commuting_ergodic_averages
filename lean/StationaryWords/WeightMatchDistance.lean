-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchPatterns
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open MeasureTheory Filter Topology

/-! Weighted maximum discrepancies. At positive periods the length zero
term vanishes, since there is only one empty pattern. -/

def discrepancy (ν : Law) (p : ℕ) (v : Word) (l : ℕ) : (Fin l → Bool) → ℝ :=
  fun u => freq v p u - patternProb ν u

def distance (ν : Law) (p : ℕ) (v : Word) : ℝ :=
  ∑' l : ℕ, (1/2:ℝ)^l * ‖discrepancy ν p v l‖

variable {ν : Law} [IsProbabilityMeasure ν] {p : ℕ} {v w : Word}

private lemma disc_le (hp : 0 < p) (v : Word) (l : ℕ) :
    ‖discrepancy ν p v l‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro u
  have h₁ : 0 ≤ patternProb ν u := ENNReal.toReal_nonneg
  have h₂ : patternProb ν u ≤ 1 := measureReal_le_one
  obtain ⟨h₃,h₄⟩ := freq_bounds v hp u
  rw [discrepancy, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma geom : Summable (fun l : ℕ => (1/2:ℝ)^l) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma dist_sum (hp : 0 < p) (v : Word) :
    Summable (fun l : ℕ => (1/2:ℝ)^l * ‖discrepancy ν p v l‖) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun l => mul_le_of_le_one_right (by positivity) (disc_le hp v l)) geom

theorem freq_le_dist (hp : 0 < p) {l : ℕ} (u : Fin l → Bool) :
    |freq v p u - patternProb ν u| ≤ 2^l * distance ν p v := by
  have hl : (1/2:ℝ)^l * ‖discrepancy ν p v l‖ ≤ distance ν p v :=
    Summable.le_tsum (dist_sum (ν := ν) hp v) l (by intros; positivity)
  have hn := norm_le_pi_norm (discrepancy ν p v l) u
  rw [Real.norm_eq_abs] at hn
  refine hn.trans ?_
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^l)] at hl
  exact hl

theorem dist_change (hp : 0 < p) (hv : Function.Periodic v p) (hw : Function.Periodic w p)
    {η : ℝ} (hη : 0 ≤ η) (hm : (mismatches v w p : ℝ) ≤ η * p) :
    distance ν p w ≤ distance ν p v + 2 * η := by
  have hx : HasSum (fun l : ℕ => (l:ℝ) * (1/2:ℝ)^l) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1/2:ℝ)‖ < 1) using 1
    norm_num
  have hsum := (dist_sum (ν := ν) hp v).hasSum.add (hx.mul_right η)
  refine le_trans ?_ hsum.tsum_eq.le
  refine (dist_sum (ν := ν) hp w).tsum_le_tsum ?_ hsum.summable
  intro l
  have hd : ‖discrepancy ν p w l - discrepancy ν p v l‖ ≤ l * η := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (l:ℝ)*η)).mpr
    intro u
    simp only [Pi.sub_apply, discrepancy, sub_sub_sub_cancel_right, Real.norm_eq_abs]
    rw [abs_sub_comm]
    exact freq_err hv hw hp hm u
  have hb : ‖discrepancy ν p w l‖ ≤ ‖discrepancy ν p v l‖ + l * η := by
    linarith [norm_sub_norm_le (discrepancy ν p w l) (discrepancy ν p v l)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1/2:ℝ)^l)).trans_eq (by ring)

theorem repeat_limit {v : Word} (h : Generic v ν) :
    Tendsto (fun j => distance ν (P j) (repeatWord (P j) v)) atTop (𝓝 0) := by
  let x := fun j l => discrepancy ν (P j) (repeatWord (P j) v) l
  have hx (l : ℕ) : Tendsto (fun j => x j l) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro u
    have hs : Tendsto (fun j => freq v (P j) u) atTop (𝓝 (patternProb ν u)) :=
      (h l u).comp P_top
    have hl : Tendsto (fun j => (l:ℝ) / P j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp P_top)
    have he : Tendsto (fun j => freq (repeatWord (P j) v) (P j) u)
        atTop (𝓝 (patternProb ν u)) := by
      have hb (j : ℕ) := abs_le.mp (freq_agree (P_pos j) (repeat_first v) u)
      have hlow := hs.sub hl
      have hhigh := hs.add hl
      rw [sub_zero] at hlow
      rw [add_zero] at hhigh
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh ?_ ?_
      · intro j
        dsimp only
        linarith [(hb j).1]
      · intro j
        dsimp only
        linarith [(hb j).2]
    have hsub := he.sub_const (patternProb ν u)
    rw [sub_self] at hsub
    exact hsub
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun j l => (1/2:ℝ)^l * ‖x j l‖) (g := fun _ => 0) geom
    (fun l => by simpa using (hx l).norm.const_mul ((1/2:ℝ)^l))
    (Eventually.of_forall fun j l => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (disc_le (P_pos j) _ _))
  rw [tsum_zero] at ht
  exact ht

theorem repeat_measurable (ν : Law) (j : ℕ) :
    Measurable (fun z => distance ν (P j) (repeatWord (P j) (forward z))) := by
  let read (u : Fin (P j) → Bool) : Word :=
    fun n => u ⟨(n + (P j-1)) % P j, Nat.mod_lt _ (P_pos j)⟩
  have hm : Measurable (fun z : Name => block (forward z) 1 (P j)) :=
    Measurable.of_eval fun i => measurable_pi_apply ((1 + i.val : ℕ) : ℤ)
  have he : (fun z => distance ν (P j) (repeatWord (P j) (forward z))) =
      (fun u => distance ν (P j) (read u)) ∘ (fun z => block (forward z) 1 (P j)) := by
    funext z
    apply congrArg (distance ν (P j))
    funext n
    simp [read, block, repeatWord, add_comm]
  rw [he]
  exact (measurable_of_finite _).comp hm

end StationaryWords.Walks.WeightMatch
