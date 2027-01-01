-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Motion
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical

/-- The periodic approximation uses the first j ramps. -/
def totalHeight (g : Waves) (j t : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 j, (g r (t % period r) : ℤ)

def displacement (g : Waves) (s : Residues) (N : ℕ) : ℤ :=
  ∑ t ∈ Finset.range N, jump g (rotate^[t] s)

def hitRamp (g : Waves) (r M : ℕ) : Set Residues :=
  {s | ∃ t < M, increment g r (s r + t) ≠ 0}

def fullVisits (g : Waves) (j : ℕ) (z : ℤ) : ℕ :=
  ((Finset.range (period j)).filter fun t => totalHeight g j t = z).card

def regularPeriod (g : Waves) (j : ℕ) : Prop :=
  ∀ z : ℤ, (fullVisits g j z : ℝ) ≤ 2 * (period j : ℝ) / (2:ℝ)^j

/-- Partial sums of the actual jumps can be compared to one periodic
table whenever the higher levels remain still. -/
theorem shift_add_mod (g : Waves) (j t : ℕ) :
    increment g j (t % period j) = increment g j t := by
  simp [increment, Nat.mod_add_mod]

theorem totalHeight_step (g : Waves) (j t : ℕ) :
    totalHeight g j (t+1) - totalHeight g j t =
    ∑ i ∈ Finset.Icc 1 j, increment g i t := by
  simp only [totalHeight, ← Finset.sum_sub_distrib, increment]

theorem approx_displacement {g : Waves} {s : Residues} (hs : coherent s)
    {j N : ℕ} (_hj : 1 ≤ j)
    (hrot : ∀ t r : ℕ, 1 ≤ r → rotate^[t] s r = (s r+t) % period r)
    (hfreeze : ∀ r > j, s ∉ hitRamp g r N) :
    displacement g s N = totalHeight g j (s j+N) - totalHeight g j (s j) := by
  have heq (t : ℕ) (ht : t ∈ Finset.range N) :
      jump g (rotate^[t] s) = totalHeight g j (s j + (t+1)) - totalHeight g j (s j + t) := by
    rw [← Nat.add_assoc, totalHeight_step, jump, tsum_eq_sum (s := Finset.Icc 1 j)]
    · refine Finset.sum_congr rfl ?_
      intro r hr
      obtain ⟨hr,hrj⟩ := Finset.mem_Icc.mp hr
      rw [ite_eq_right (by omega : r ≠ 0), hrot t r hr, shift_add_mod]
      have hmod : (s j + t) % period r = (s r + t) % period r := by
        rw [Nat.add_mod (s j) t, Nat.add_mod (s r) t, reduce_residue hs hr hrj,
          Nat.mod_eq_of_lt (hs.2 _ hr).1]
      rw [← shift_add_mod g r (s j + t), hmod, shift_add_mod]
    · intro r h
      by_cases hr : r = 0
      · exact ite_eq_left hr
      rw [ite_eq_right hr, hrot t r (by omega), shift_add_mod]
      by_contra hn
      exact hfreeze r (by simp only [Finset.mem_Icc] at h; omega)
        ⟨t, Finset.mem_range.mp ht, hn⟩
  unfold displacement
  rw [Finset.sum_congr rfl heq]
  simpa using Finset.sum_range_sub (fun i => totalHeight g j (s j+i)) N

end StationaryWords.Shift
