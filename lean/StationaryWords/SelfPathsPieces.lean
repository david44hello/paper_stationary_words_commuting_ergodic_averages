-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SelfPathsMesh
public import StationaryWords.ListIntervals
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.SelfPaths
open Filter Topology
open scoped unitInterval

/-! The exact signed sum up to each mesh endpoint. For each fixed d,
the d+1 normalized sums converge to the greedy levels simultaneously. -/

variable {d N j : ℕ}

def predicted (hd : 0 < d) (e : ℕ → Bool) (N n : ℕ) : ℝ :=
  sign (e (pieceIndex hd N n).val)

def prefixSum (v : ℕ → ℝ) (m : ℕ) := ∑ n ∈ Finset.Icc 1 m, v n

def ideal (hd : 0 < d) (e : ℕ → Bool) (j N : ℕ) :=
  prefixSum (predicted hd e N) (j*N/d) / (N:ℝ)

lemma prefix_diff (v : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    prefixSum v n - prefixSum v m = ∑ k ∈ Finset.Ioc m n, v k := by
  have hs : Finset.Icc 1 m ⊆ Finset.Icc 1 n :=
    fun _ hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2.trans h⟩
  have he : Finset.Ioc m n = Finset.Icc 1 n \ Finset.Icc 1 m := by
    ext
    simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
    omega
  rw [he]
  exact (eq_sub_of_add_eq (Finset.sum_sdiff hs)).symm

private lemma ideal_step (hd : 0 < d) (e : ℕ → Bool) (hN : 0 < N) (hj : j < d) :
    ideal hd e (j+1) N = ideal hd e j N +
      ((((j+1)*N/d : ℕ) : ℝ)/N - ((j*N/d : ℕ) : ℝ)/N) * sign (e j) := by
  have hle : j*N/d ≤ (j+1)*N/d :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))
  have hv (n : ℕ) (hn : n ∈ Finset.Ioc (j*N/d) ((j+1)*N/d)) :
      predicted hd e N n = sign (e j) := by
    have hm : n ∈ (Finset.Icc 1 N).filter (fun n => pieceIndex hd N n = ⟨j,hj⟩) := by
      rw [Lists.piece_indices hd hN]
      exact hn
    rw [predicted, (Finset.mem_filter.mp hm).2]
  rw [add_comm (ideal hd e j N), ← sub_eq_iff_eq_add, ideal, ideal, ← sub_div,
    prefix_diff _ hle, Finset.sum_congr rfl hv, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, Nat.cast_sub hle]
  ring

private theorem piece_ratio (i d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((i*N/d : ℕ) : ℝ) / N) atTop (𝓝 ((i:ℝ)/d)) := by
  have h : Tendsto (fun N : ℕ => (i:ℝ)/d - 1/N) atTop (𝓝 ((i:ℝ)/d)) := by
    simpa using (tendsto_const_nhds (x := (i:ℝ)/d)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have hh : i*N ≤ i*N/d*d+d := by
      have h₁ := Nat.mod_lt (i*N) hd
      have h₂ := Nat.mod_add_div (i*N) d
      rw [Nat.mul_comm d] at h₂
      omega
    have h' : (i:ℝ)*N ≤ ((i*N/d : ℕ) : ℝ)*d+d := by exact_mod_cast hh
    field_simp
    linarith only [h']
  · filter_upwards [eventually_gt_atTop 0] with N hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (i*N) d

theorem ideal_limit (hd : 0 < d) (f : I → ℝ) (hj : j ≤ d) :
    Tendsto (ideal hd (slope f d) j) atTop (𝓝 (level f d j)) := by
  induction j with
  | zero =>
    unfold ideal
    simp [prefixSum, level]
  | succ j ih =>
    have hs := ((piece_ratio (j+1) d hd).sub (piece_ratio j d hd)).mul_const
      (sign (slope f d j))
    have ht := (ih (by omega)).add hs
    have he : level f d j + ((((j+1:ℕ):ℝ)/d - (j:ℝ)/d) * sign (slope f d j)) =
        level f d (j+1) := by
      rw [level_step, Nat.cast_succ]
      ring
    rw [he] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (ideal_step hd _ hN hj).symm

theorem ideal_all (hd : 0 < d) (f : I → ℝ) :
    ∀ᶠ N in atTop, ∀ j ≤ d,
      |ideal hd (slope f d) j N - level f d j| ≤ 1 / (d:ℝ) := by
  have h (i : Fin (d+1)) : ∀ᶠ N in atTop,
      |ideal hd (slope f d) i.val N - level f d i.val| ≤ 1 / (d:ℝ) := by
    have ht := Metric.tendsto_nhds.mp (ideal_limit hd f (Nat.le_of_lt_succ i.isLt))
      (1 / (d:ℝ)) (by positivity)
    exact ht.mono fun _ hn => by rw [← Real.dist_eq]; exact hn.le
  filter_upwards [eventually_all.mpr h] with N hn
  exact fun j hj => hn ⟨j, Nat.lt_succ_of_le hj⟩

end StationaryWords.Shift.SelfPaths
