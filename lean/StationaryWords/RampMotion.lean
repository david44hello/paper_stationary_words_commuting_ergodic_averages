-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Shift
public import StationaryWords.Walks
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal unitInterval

private theorem ramp_usable_self (g : Waves) (j a : ℕ) :
    usable g j a a = 0 := by
  simp [usable]

private theorem ramp_usable_succ (g : Waves) (j a t : ℕ) (hat : a ≤ t) :
    usable g j a (t+1) = usable g j a t +
      (if ∀ r ∈ Finset.Ico 1 j, increment g r t = 0 then 1 else 0) := by
  have hI : Finset.Ico a (t+1) = insert t (Finset.Ico a t) := by
    ext u
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hn : t ∉ ((Finset.Ico a t).filter fun u =>
      ∀ r ∈ Finset.Ico 1 j, increment g r u = 0) := by
    simp
  unfold usable
  rw [hI, Finset.filter_insert]
  by_cases hp : ∀ r ∈ Finset.Ico 1 j, increment g r t = 0
  · simp only [if_pos hp, Finset.card_insert_of_notMem hn]
  · simp only [if_neg hp, Nat.add_zero]

private theorem ramp_period_ge_two (j : ℕ) : 2 ≤ period j := by
  unfold period
  have hn : 0 < (2 : ℕ) ^ ((j+1) * 2^(j+4)) := by
    positivity
  calc
    2 = (2 : ℕ) ^ 1 := (pow_one _).symm
    _ ≤ 2 ^ (2 ^ ((j+1) * 2^(j+4)) : ℕ) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hn)

theorem ramp_motion {g : Waves} (hg : Ramps g) {j t : ℕ}
    (hj : 1 ≤ j) (ht : t < period j)
    (hs : 2^(j-1) ≤ usable g j 0 (period j / 2))
    (he : 2^(j-1) ≤ usable g j (period j / 2) (period j)) :
    |increment g j t| ≤ 1 ∧
      (increment g j t ≠ 0 → ∀ r ∈ Finset.Ico 1 j, increment g r t = 0) := by
  let A : ℕ := 2^(j-1)
  have hper : 2 ≤ period j := ramp_period_ge_two j
  have hhalf : 0 < period j / 2 := by omega
  rw [increment, Nat.mod_eq_of_lt ht]
  by_cases h : t < period j / 2
  · have hnext : g j ((t+1) % period j) =
        A - usable g j 0 (t+1) := by
      have hlt : t+1 < period j := by omega
      rw [Nat.mod_eq_of_lt hlt, hg j hj (t+1) hlt]
      by_cases h' : t+1 < period j / 2
      · rw [if_pos h']
      · have hmid : t+1 = period j / 2 := by omega
        rw [if_neg h', hmid, ramp_usable_self, min_eq_right (Nat.zero_le _)]
        exact (Nat.sub_eq_zero_of_le hs).symm
    rw [hnext, hg j hj t ht, if_pos h,
      ramp_usable_succ g j 0 t (Nat.zero_le t)]
    by_cases hp : ∀ r ∈ Finset.Ico 1 j, increment g r t = 0
    · rw [if_pos hp]
      refine ⟨?_, fun _ => hp⟩
      rw [abs_le]
      dsimp only [A]
      omega
    · rw [if_neg hp, Nat.add_zero]
      dsimp only [A]
      simp
  · have hnext : g j ((t+1) % period j) =
        min A (usable g j (period j / 2) (t+1)) := by
      by_cases hlt : t+1 < period j
      · have h' : ¬ t+1 < period j / 2 := by omega
        rw [Nat.mod_eq_of_lt hlt, hg j hj (t+1) hlt, if_neg h']
      · have hlast : t+1 = period j := by omega
        rw [hlast, Nat.mod_self, hg j hj 0 (by omega), if_pos hhalf,
          ramp_usable_self, Nat.sub_zero]
        exact (min_eq_left he).symm
    rw [hnext, hg j hj t ht, if_neg h,
      ramp_usable_succ g j (period j / 2) t (by omega)]
    by_cases hp : ∀ r ∈ Finset.Ico 1 j, increment g r t = 0
    · rw [if_pos hp]
      refine ⟨?_, fun _ => hp⟩
      rw [abs_le]
      dsimp only [A]
      simp only [min_def]
      split_ifs <;> omega
    · rw [if_neg hp, Nat.add_zero]
      dsimp only [A]
      simp

end StationaryWords.Shift
