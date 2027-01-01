-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma tracking_quadratic (j : ℕ) (hj : 8 ≤ j) :
    2 * j * j + 2 * j + 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    calc
      2 * (j + 1) * (j + 1) + 2 * (j + 1) + 2
          ≤ (2 * j * j + 2 * j + 2) * 2 := by
            nlinarith [Nat.mul_le_mul_right j hj]
      _ ≤ 2 ^ j * 2 := Nat.mul_le_mul_right 2 ih

private lemma tracking_size_bound (p j B : ℕ) (hj : 8 ≤ j) (hB : 2 * B ≤ j)
    (hp : Nat.log 2 p ≤ 2 ^ j) :
    2 * p * (2^(2*j))^j * 2^(2^j + 2*B) ≤ 2^(4*2^j) := by
  have hq := tracking_quadratic j hj
  have hp' : p ≤ 2 ^ (Nat.log 2 p + 1) := by
    apply le_of_lt
    apply Nat.lt_pow_succ_log_self
    decide
  calc
    2 * p * (2^(2*j))^j * 2^(2^j + 2*B)
        ≤ 2 * 2 ^ (Nat.log 2 p + 1) * (2^(2*j))^j * 2^(2^j + 2*B) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hp'))
    _ = 2 ^ (1 + (Nat.log 2 p + 1) + 2 * j * j + (2^j + 2*B)) := by
          simp only [pow_add, pow_mul, pow_one]
    _ ≤ 2 ^ (4 * 2 ^ j) := by
          apply Nat.pow_le_pow_right (by decide : 0 < 2)
          omega

theorem tracking_size {b : Schedule} (hb : Interleaved b) (B : ℕ) :
    ∀ᶠ i in atTop, let j := b.l i; 2 * period (b.r i+1) * (2^(2*j))^j * 2^(2^j + 2*B) ≤ 2^(4*2^j) := by
  have hl : StrictMono b.l := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h₁ := (hb i).2.2.1
    have h₂ := (hb (i + 1)).2.1
    omega
  have hlarge : ∀ᶠ i in atTop, max 8 (2 * B) ≤ b.l i :=
    hl.tendsto_atTop.eventually (eventually_ge_atTop (max 8 (2 * B)))
  filter_upwards [hlarge] with i hi
  exact tracking_size_bound (period (b.r i + 1)) (b.l i) B
    ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi) (hb i).2.2.2

end StationaryWords.Shift
