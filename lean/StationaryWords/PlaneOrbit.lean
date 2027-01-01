-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
public import StationaryWords.PlaneData
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
open ProbabilityTheory

private theorem form_zero {k : ℕ} (d : Fin k → ℤ) : form d 0 = 0 := by
  simp [form]

private theorem form_add {k : ℕ} (d : Fin k → ℤ) (v w : Site k) :
    form d (v + w) = form d v + form d w := by
  simp only [form, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

private theorem update_zero_eq_zero {k : ℕ} (i : Fin k) :
    Function.update (0 : Site k) i 0 = 0 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem update_add_zero {k : ℕ} (v w : Site k) (i : Fin k) :
    Function.update (v + w) i 0 = Function.update v i 0 + Function.update w i 0 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem axialProduct_translateAxes {k : ℕ} (v w : Site k) (D : Axes k) :
    axialProduct (translateAxes v D) w = axialProduct D (v + w) := by
  unfold axialProduct translateAxes axialKey
  apply Finset.prod_congr rfl
  intro i _
  rw [add_comm (Function.update w i 0) (Function.update v i 0), ← update_add_zero]

private theorem walk_succ' {k : ℕ} (c : Increments k) (n : ℕ) :
    c 0 + walk (next c) n = walk c (n + 1) := by
  unfold walk next
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_comm]

private theorem signal_zero {k : ℕ} (d : Fin k → ℤ) (s : Env k) :
    value s = signal d 0 s := by
  unfold value signal walk
  simp only [Finset.range_zero, Finset.sum_empty, form_zero, Nat.cast_zero]
  rfl

private theorem signal_evolve {k : ℕ} (d : Fin k → ℤ) (n : ℕ) (s : Env k) :
    signal d n (evolve d s) = signal d (n + 1) s := by
  unfold signal evolve
  dsimp only
  rw [axialProduct_translateAxes, walk_succ']
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold moveFields planeShift
  congr 2
  rw [Prod.mk_add_mk, ← form_add, walk_succ']
  push_cast
  rw [add_comm (1 : ℤ) (n : ℤ)]

theorem signal_iterate {k : ℕ} (d : Fin k → ℤ) (n : ℕ) (s : Env k) :
    value ((evolve d)^[n] s) = signal d n s := by
  induction n generalizing s with
  | zero =>
    simpa only [Function.iterate_zero_apply] using signal_zero d s
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, signal_evolve]

end StationaryWords.Fields.Planes
