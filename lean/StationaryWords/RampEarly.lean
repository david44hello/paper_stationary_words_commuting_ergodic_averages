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

private lemma early_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma early_period_lower (r : ℕ) :
    2 ^ (2 * r + 3) ≤ period r := by
  unfold period
  apply Nat.pow_le_pow_right (by decide)
  have h₁ := early_lt_two_pow (r + 4)
  have h₂ := early_lt_two_pow ((r + 1) * 2 ^ (r + 4))
  have h₃ := Nat.mul_le_mul_left (r + 1)
    (show 3 ≤ 2 ^ (r + 4) by omega)
  omega

private lemma early_same_block {a p x y : ℕ} (hp : 0 < p)
    (hx : a ≤ x) (hy : a ≤ y)
    (hq : (x - a) / p = (y - a) / p)
    (hm : x % p = y % p) : x = y := by
  have hx' := Nat.mod_add_div (x - a) p
  have hy' := Nat.mod_add_div (y - a) p
  rw [hq] at hx'
  have hxlt := Nat.mod_lt (x - a) hp
  have hylt := Nat.mod_lt (y - a) hp
  have hxx := Nat.mod_add_div x p
  have hyy := Nat.mod_add_div y p
  rcases lt_trichotomy (x / p) (y / p) with h | h | h
  · have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hh
    omega
  · rw [h] at hxx
    omega
  · have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hh
    omega

private def earlyMoving (g : Waves) (a N r : ℕ) : Finset ℕ :=
  (Finset.Ico a (a + N)).filter fun t => increment g r t ≠ 0

private lemma early_periodic_count {g : Waves} (hg : Ramps g)
    (a N r : ℕ) (hr : 1 ≤ r) (hd : period r ∣ N) :
    (earlyMoving g a N r).card ≤ (N / period r) * 2 ^ r := by
  have hp : 0 < period r := by
    unfold period
    positivity
  let B := (Finset.range (period r)).filter fun t => increment g r t ≠ 0
  calc
    (earlyMoving g a N r).card ≤
        ((Finset.range (N / period r)) ×ˢ B).card := by
      apply Finset.card_le_card_of_injOn
        (fun t : ℕ => ((t - a) / period r, t % period r))
      · intro t ht
        change t ∈ earlyMoving g a N r at ht
        obtain ⟨htI, htne⟩ := Finset.mem_filter.mp ht
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp htI
        apply Finset.mem_product.mpr
        constructor
        · apply Finset.mem_range.mpr
          apply (Nat.div_lt_iff_lt_mul hp).mpr
          rw [Nat.div_mul_cancel hd]
          omega
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
          rw [shift_add_mod]
          exact htne
      · intro x hx y hy hxy
        change x ∈ earlyMoving g a N r at hx
        change y ∈ earlyMoving g a N r at hy
        have hx' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
        have hy' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
        have hq : (x - a) / period r = (y - a) / period r :=
          congrArg Prod.fst hxy
        have hm : x % period r = y % period r :=
          congrArg Prod.snd hxy
        exact early_same_block hp hx' hy' hq hm
    _ ≤ (N / period r) * 2 ^ r := by
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul_left _ (wave_budget hg hr)

private lemma early_moving_bound {g : Waves} (hg : Ramps g)
    (a N r : ℕ) (hr : 1 ≤ r) (hd : period r ∣ N) :
    (earlyMoving g a N r).card ≤ N / 2 ^ (r + 3) := by
  apply (Nat.le_div_iff_mul_le
    (show 0 < (2 : ℕ) ^ (r + 3) by positivity)).mpr
  calc
    (earlyMoving g a N r).card * 2 ^ (r + 3) ≤
        ((N / period r) * 2 ^ r) * 2 ^ (r + 3) :=
      Nat.mul_le_mul_right _ (early_periodic_count hg a N r hr hd)
    _ = (N / period r) * 2 ^ (2 * r + 3) := by
      rw [Nat.mul_assoc, ← pow_add,
        show r + (r + 3) = 2 * r + 3 by omega]
    _ ≤ (N / period r) * period r :=
      Nat.mul_le_mul_left _ (early_period_lower r)
    _ = N := Nat.div_mul_cancel hd

private lemma early_usable_step (g : Waves) (a N k : ℕ) :
    usable g k a (a + N) ≤
      usable g (k + 1) a (a + N) + (earlyMoving g a N k).card := by
  let F := fun j : ℕ => (Finset.Ico a (a + N)).filter fun t =>
    ∀ r ∈ Finset.Ico 1 j, increment g r t = 0
  change (F k).card ≤ (F (k + 1)).card + (earlyMoving g a N k).card
  refine le_trans ?_ (Finset.card_union_le (F (k + 1)) (earlyMoving g a N k))
  apply Finset.card_le_card
  intro t ht
  apply Finset.mem_union.mpr
  simp only [F, earlyMoving, Finset.mem_filter] at ht ⊢
  obtain ⟨htI, htgood⟩ := ht
  by_cases hk : increment g k t = 0
  · left
    refine ⟨htI, ?_⟩
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Ico.mp hr
    by_cases heq : r = k
    · subst r
      exact hk
    · exact htgood r (Finset.mem_Ico.mpr ⟨hr₁, by omega⟩)
  · right
    exact ⟨htI, hk⟩

private lemma early_geometric {g : Waves} (hg : Ramps g)
    (a N k : ℕ)
    (hd : ∀ r : ℕ, 1 ≤ r → r ≤ k → period r ∣ N) :
    N + N / 2 ^ (k + 3) ≤ usable g (k + 1) a (a + N) + N / 8 := by
  induction k with
  | zero =>
    have hu : usable g 1 a (a + N) = N := by
      simp [usable, Nat.card_Ico]
    change N + N / 8 ≤ usable g 1 a (a + N) + N / 8
    rw [hu]
  | succ k ih =>
    have hprev := ih (fun r hr hrk => hd r hr (by omega))
    have hstep := early_usable_step g a N (k + 1)
    have hmove := early_moving_bound hg a N (k + 1) (by omega)
      (hd (k + 1) (by omega) le_rfl)
    have hdiv :
        2 * (N / 2 ^ (k + 1 + 3)) ≤ N / 2 ^ (k + 3) := by
      rw [show k + 1 + 3 = k + 3 + 1 by omega,
        pow_succ, ← Nat.div_div_eq_div_mul]
      omega
    omega

private lemma early_room {g : Waves} (hg : Ramps g) (k a : ℕ) :
    2 ^ k ≤ usable g (k + 1) a (a + period k) := by
  have h := early_geometric hg a (period k) k
    (fun _ _ hrk => nested_periods hrk)
  have h' : period k ≤ usable g (k + 1) a (a + period k) + period k / 8 :=
    (Nat.le_add_right _ _).trans h
  clear h
  have hs : 2 ^ k * 8 ≤ period k := by
    calc
      2 ^ k * 8 = 2 ^ (k + 3) := by
        rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
      _ ≤ 2 ^ (2 * k + 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ period k := early_period_lower k
  omega

private lemma early_stop {g : Waves} (hg : Ramps g)
    {j a t : ℕ} (hj : 1 ≤ j) (h : a + period (j - 1) ≤ t) :
    2 ^ (j - 1) ≤ usable g j a t := by
  have hu := early_room hg (j - 1) a
  rw [Nat.sub_add_cancel hj] at hu
  refine hu.trans ?_
  unfold usable
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  obtain ⟨hi, hgood⟩ := hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hi
  exact ⟨Finset.mem_Ico.mpr ⟨hx₁, lt_of_lt_of_le hx₂ h⟩, hgood⟩

theorem ramp_early {g : Waves} (hg : Ramps g) {j : ℕ} (hj : 2 ≤ j)
    {t : ℕ} (ht : t < period j)
    (he : period (j-1) ≤ t % (period j / 2)) :
    g j t = if t < period j / 2 then 0 else 2^(j-1) := by
  have hj' : 1 ≤ j := by omega
  rw [hg j hj' t ht]
  by_cases h : t < period j / 2
  · rw [if_pos h, if_pos h]
    apply Nat.sub_eq_zero_of_le
    apply early_stop hg hj'
    have hm := Nat.mod_le t (period j / 2)
    omega
  · rw [if_neg h, if_neg h]
    apply min_eq_left
    apply early_stop hg hj'
    rw [Nat.mod_eq_sub_mod (show period j / 2 ≤ t by omega)] at he
    have hm := Nat.mod_le (t - period j / 2) (period j / 2)
    omega

end StationaryWords.Shift
