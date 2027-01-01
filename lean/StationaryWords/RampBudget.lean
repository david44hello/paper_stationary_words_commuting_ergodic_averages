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

private lemma count_increasing_steps (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → ℤ) (a b : ℕ) (hab : a ≤ b)
    (hs : ∀ t, a ≤ t → t < b →
      f t ≤ f (t+1) ∧ (p t → f t < f (t+1))) :
    (((Finset.Ico a b).filter p).card : ℤ) ≤ f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hprev := ih (fun t hat htb => hs t hat (Nat.lt_succ_of_lt htb))
    have hstep := hs b hab (Nat.lt_succ_self b)
    have hsplit : Finset.Ico a (b+1) = insert b (Finset.Ico a b) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : b ∉ (Finset.Ico a b).filter p := by simp
    rw [hsplit, Finset.filter_insert]
    by_cases hp : p b
    · rw [if_pos hp, Finset.card_insert_of_notMem hnot]
      have hlt := hstep.2 hp
      omega
    · rw [if_neg hp]
      have hle := hstep.1
      omega

private lemma usable_monotone_stop (g : Waves) (j a : ℕ) :
    Monotone (usable g j a) := by
  intro s t hst
  have aux (p : ℕ → Prop) [DecidablePred p] :
      ((Finset.Ico a s).filter p).card ≤
        ((Finset.Ico a t).filter p).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hgood⟩ := Finset.mem_filter.mp hi
    obtain ⟨hai, his⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hai, lt_of_lt_of_le his hst⟩, hgood⟩
  unfold usable
  exact @aux (fun i => ∀ r ∈ Finset.Ico 1 j, increment g r i = 0)
    (fun _ => Classical.propDecidable _)

private lemma ramp_cycle_budget (P A : ℕ) (hP : 2 ≤ P)
    (v : ℕ → ℕ) (u : ℕ → ℕ → ℕ)
    (hu0 : ∀ a, u a a = 0)
    (hmono : ∀ a, Monotone (u a))
    (hv : ∀ t < P, v t =
      if t < P / 2 then A - u 0 t else min A (u (P / 2) t)) :
    ((Finset.range P).filter fun t =>
      (v ((t+1) % P) : ℤ) - v (t % P) ≠ 0).card ≤ A + A := by
  let w : ℕ → ℤ := fun t => (v (t % P) : ℤ)
  let p : ℕ → Prop := fun t => w (t+1) - w t ≠ 0
  change ((Finset.range P).filter p).card ≤ A + A
  have hmP : P / 2 < P := by omega
  have hleft_val (t : ℕ) (ht : t < P / 2) :
      w t = ((A - u 0 t : ℕ) : ℤ) := by
    have htP : t < P := by omega
    dsimp only [w]
    rw [Nat.mod_eq_of_lt htP, hv t htP, if_pos ht]
  have hright_val (t : ℕ) (ht : P / 2 ≤ t) (htP : t < P) :
      w t = ((min A (u (P / 2) t) : ℕ) : ℤ) := by
    dsimp only [w]
    rw [Nat.mod_eq_of_lt htP, hv t htP, if_neg (not_lt.mpr ht)]
  have hzero : w 0 = (A : ℤ) := by
    rw [hleft_val 0 (by omega), hu0, Nat.sub_zero]
  have hmid : w (P / 2) = 0 := by
    rw [hright_val (P / 2) le_rfl hmP, hu0]
    simp
  have hwrap : w P = (A : ℤ) := by
    simpa only [w, Nat.mod_self, Nat.zero_mod] using hzero
  have hdown (t : ℕ) (ht : t < P / 2) : w (t+1) ≤ w t := by
    rw [hleft_val t ht]
    by_cases hs : t+1 < P / 2
    · rw [hleft_val (t+1) hs]
      have hu : u 0 t ≤ u 0 (t+1) := hmono 0 (Nat.le_succ t)
      exact Int.ofNat_le.mpr (Nat.sub_le_sub_left hu A)
    · rw [show t+1 = P / 2 by omega, hmid]
      omega
  have hup (t : ℕ) (ht : P / 2 ≤ t) (htP : t < P) :
      w t ≤ w (t+1) := by
    rw [hright_val t ht htP]
    by_cases hs : t+1 < P
    · rw [hright_val (t+1) (by omega) hs]
      have hu : u (P / 2) t ≤ u (P / 2) (t+1) :=
        hmono (P / 2) (Nat.le_succ t)
      exact Int.ofNat_le.mpr (min_le_min le_rfl hu)
    · rw [show t+1 = P by omega, hwrap]
      omega
  have hfall : ∀ t, 0 ≤ t → t < P / 2 →
      -w t ≤ -w (t+1) ∧ (p t → -w t < -w (t+1)) := by
    intro t _ ht
    have h := hdown t ht
    refine ⟨neg_le_neg h, fun hp => ?_⟩
    change w (t+1) - w t ≠ 0 at hp
    omega
  have hrise : ∀ t, P / 2 ≤ t → t < P →
      w t ≤ w (t+1) ∧ (p t → w t < w (t+1)) := by
    intro t ht htP
    have h := hup t ht htP
    refine ⟨h, fun hp => ?_⟩
    change w (t+1) - w t ≠ 0 at hp
    omega
  have hL := count_increasing_steps p (fun t => -w t)
    0 (P / 2) (Nat.zero_le _) hfall
  have hR := count_increasing_steps p w (P / 2) P hmP.le hrise
  simp only [hzero, hmid, hwrap] at hL hR
  have hcover : (Finset.range P).filter p ⊆
      (Finset.Ico 0 (P / 2)).filter p ∪
      (Finset.Ico (P / 2) P).filter p := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    rcases lt_or_ge t (P / 2) with h | h
    · exact Or.inl ⟨⟨Nat.zero_le _, h⟩, ht.2⟩
    · exact Or.inr ⟨⟨h, ht.1⟩, ht.2⟩
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  omega

theorem wave_budget {g : Waves} (hg : Ramps g) {j : ℕ} (hj : 1 ≤ j) :
    ((Finset.range (period j)).filter fun t => increment g j t ≠ 0).card ≤ 2^j := by
  have hP : 2 ≤ period j := by
    unfold period
    apply (pow_one (2 : ℕ)).symm.le.trans
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (by positivity))
  have hu0 : ∀ a, usable g j a a = 0 := by
    intro a
    simp [usable]
  have hA : (2 : ℕ) ^ (j-1) + 2 ^ (j-1) = 2 ^ j := by
    rw [← mul_two, ← pow_succ, Nat.sub_add_cancel hj]
  unfold increment
  exact (ramp_cycle_budget (period j) (2 ^ (j-1)) hP (g j) (usable g j)
    hu0 (usable_monotone_stop g j) (hg j hj)).trans hA.le

end StationaryWords.Shift
