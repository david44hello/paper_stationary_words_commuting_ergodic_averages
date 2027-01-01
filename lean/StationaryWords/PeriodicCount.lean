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

private lemma periodic_value_mod (f : ℕ → ℤ) (P : ℕ)
    (hp : ∀ x, f (x+P) = f x) (x : ℕ) :
    f (x % P) = f x := by
  have haux (q : ℕ) : f (x % P) = f (x % P + P * q) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hp]
      exact ih
  have h := haux (x / P)
  rw [Nat.mod_add_div] at h
  exact h

private lemma undo_start_mod (P : ℕ) (hP : 0 < P) (start t : ℕ) :
    ((start + t) % P + (P - start % P)) % P = t % P := by
  let d := P - start % P
  have hd : (start + d) % P = 0 := by
    calc
      (start + d) % P = (start % P + d) % P :=
        (Nat.mod_add_mod _ _ _).symm
      _ = 0 := by
        rw [show start % P + d = P from
          Nat.add_sub_of_le (Nat.mod_lt start hP).le, Nat.mod_self]
  calc
    ((start + t) % P + d) % P = (start + t + d) % P :=
      Nat.mod_add_mod _ _ _
    _ = (start + d + t) % P := by rw [add_right_comm start t d]
    _ = ((start + d) % P + t) % P := (Nat.mod_add_mod _ _ _).symm
    _ = t % P := by rw [hd, Nat.zero_add]

theorem periodic_count (f : ℕ → ℤ) (P : ℕ) (hP : 0 < P)
    (hp : ∀ x, f (x+P) = f x) (start len : ℕ) (z : ℤ) :
    ((Finset.range len).filter fun t => f (start+t) = z).card ≤
      (len / P + 1) * ((Finset.range P).filter fun t => f t = z).card := by
  let hits := (Finset.range P).filter fun t => f t = z
  calc
    _ ≤ (Finset.range (len / P + 1) ×ˢ hits).card := by
      refine Finset.card_le_card_of_injOn
        (fun t : ℕ => (t / P, (start + t) % P)) ?_ ?_
      · intro t ht
        change t ∈ (Finset.range len).filter (fun u => f (start + u) = z) at ht
        obtain ⟨htlen, htz⟩ := Finset.mem_filter.mp ht
        change (t / P, (start + t) % P) ∈
          Finset.range (len / P + 1) ×ˢ hits
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · apply Finset.mem_range.mpr
          apply Nat.lt_succ_of_le
          exact (Nat.le_div_iff_mul_le hP).2
            ((Nat.div_mul_le_self t P).trans (Finset.mem_range.mp htlen).le)
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt (start + t) hP),
              (periodic_value_mod f P hp (start + t)).trans htz⟩
      · intro a _ b _ hab
        have hq : a / P = b / P := congrArg Prod.fst hab
        have hr : (start + a) % P = (start + b) % P := congrArg Prod.snd hab
        have hr' : a % P = b % P := by
          rw [← undo_start_mod P hP start a, ← undo_start_mod P hP start b, hr]
        calc
          a = a % P + P * (a / P) := (Nat.mod_add_div a P).symm
          _ = b % P + P * (b / P) := by rw [hq, hr']
          _ = b := Nat.mod_add_div b P
    _ = _ := by rw [Finset.card_product, Finset.card_range]

end StationaryWords.Shift
