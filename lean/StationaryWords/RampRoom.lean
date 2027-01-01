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

private lemma period_dvd_of_le {r j : ℕ} (h : r ≤ j) :
    period r ∣ period j := by
  unfold period
  apply pow_dvd_pow
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

private lemma ramp_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma period_lower_bound (r : ℕ) :
    2 ^ (2 * r + 3) ≤ period r := by
  unfold period
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have h : 16 ≤ (2 : ℕ) ^ (r + 4) := by
    change (2 : ℕ) ^ 4 ≤ 2 ^ (r + 4)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmul := Nat.mul_le_mul_left (r + 1) h
  have hpow := ramp_lt_two_pow ((r + 1) * 2 ^ (r + 4))
  omega

private def movingEdges (g : Waves) (r N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun t => increment g r t ≠ 0

private lemma periodic_edge_count (g : Waves) (r N : ℕ)
    (hd : period r ∣ N) :
    (movingEdges g r N).card ≤
      (N / period r) * (movingEdges g r (period r)).card := by
  have hp : 0 < period r := by
    unfold period
    positivity
  have hc : (movingEdges g r N).card ≤
      (Finset.range (N / period r) ×ˢ movingEdges g r (period r)).card := by
    unfold movingEdges
    apply Finset.card_le_card_of_injOn
      (fun t : ℕ => (t / period r, t % period r))
    · intro t ht
      obtain ⟨htN, htmove⟩ := Finset.mem_filter.mp ht
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_range.mpr
        change t / period r < N / period r
        rw [Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel hd]
        exact Finset.mem_range.mp htN
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt t hp), ?_⟩
        change increment g r (t % period r) ≠ 0
        simpa only [increment, Nat.mod_add_mod, Nat.mod_mod] using htmove
    · intro x _ y _ he
      have hq : x / period r = y / period r := congrArg Prod.fst he
      have hm : x % period r = y % period r := congrArg Prod.snd he
      calc
        x = x % period r + period r * (x / period r) :=
          (Nat.mod_add_div _ _).symm
        _ = y % period r + period r * (y / period r) := by rw [hq, hm]
        _ = y := Nat.mod_add_div _ _
  rw [Finset.card_product, Finset.card_range] at hc
  exact hc

private lemma movingEdges_bound (g : Waves) (r N : ℕ)
    (hd : period r ∣ N)
    (hb : (movingEdges g r (period r)).card ≤ 2 ^ r) :
    (movingEdges g r N).card ≤ N / 2 ^ (r + 3) := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ) ^ (r + 3))).2
  calc
    (movingEdges g r N).card * 2 ^ (r + 3)
        ≤ (N / period r * 2 ^ r) * 2 ^ (r + 3) :=
      Nat.mul_le_mul_right _
        ((periodic_edge_count g r N hd).trans (Nat.mul_le_mul_left _ hb))
    _ = N / period r * 2 ^ (2 * r + 3) := by
      rw [Nat.mul_assoc, ← pow_add, show r + (r + 3) = 2 * r + 3 by omega]
    _ ≤ N / period r * period r :=
      Nat.mul_le_mul_left _ (period_lower_bound r)
    _ = N := Nat.div_mul_cancel hd

private def blockedEdges (g : Waves) (N k : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun t =>
    ∃ r ∈ Finset.Ico 1 k, increment g r t ≠ 0

private lemma blockedEdges_succ (g : Waves) (N k : ℕ) :
    (blockedEdges g N (k + 1)).card ≤
      (blockedEdges g N k).card + (movingEdges g k N).card := by
  have hsub : blockedEdges g N (k + 1) ⊆
      blockedEdges g N k ∪ movingEdges g k N := by
    intro t ht
    simp only [blockedEdges, movingEdges, Finset.mem_union, Finset.mem_filter] at ht ⊢
    obtain ⟨htN, r, hr, hmove⟩ := ht
    obtain ⟨hr1, hrk⟩ := Finset.mem_Ico.mp hr
    by_cases he : r = k
    · subst r
      exact Or.inr ⟨htN, hmove⟩
    · exact Or.inl ⟨htN, r, Finset.mem_Ico.mpr ⟨hr1, by omega⟩, hmove⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma blockedEdges_geometric (g : Waves) (N k : ℕ) (hk : 1 ≤ k) :
    (∀ r ∈ Finset.Ico 1 k, (movingEdges g r N).card ≤ N / 2 ^ (r + 3)) →
    (blockedEdges g N k).card + N / 2 ^ (k + 2) ≤ N / 8 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    have hempty : blockedEdges g N 1 = ∅ := by
      ext t
      simp [blockedEdges]
    norm_num [hempty]
  | succ k hk ih =>
    intro h
    have hprev : (blockedEdges g N k).card + N / 2 ^ (k + 2) ≤ N / 8 := by
      apply ih
      intro r hr
      obtain ⟨hr1, hrk⟩ := Finset.mem_Ico.mp hr
      exact h r (Finset.mem_Ico.mpr ⟨hr1, by omega⟩)
    have hnext := h k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)
    have hcard := blockedEdges_succ g N k
    have hhalf : N / 2 ^ (k + 3) = N / 2 ^ (k + 2) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    change (blockedEdges g N (k + 1)).card + N / 2 ^ (k + 3) ≤ N / 8
    rw [hhalf] at hnext ⊢
    omega

private lemma blockedEdges_bound {g : Waves}
    (budget : ∀ j : ℕ, 1 ≤ j →
      ((Finset.range (period j)).filter fun t => increment g j t ≠ 0).card ≤ 2^j)
    {j : ℕ} (hj : 1 ≤ j) :
    (blockedEdges g (period j) j).card ≤ period j / 8 := by
  have h : (blockedEdges g (period j) j).card +
      period j / 2 ^ (j + 2) ≤ period j / 8 := by
    apply blockedEdges_geometric g (period j) j hj
    intro r hr
    obtain ⟨hr1, hrj⟩ := Finset.mem_Ico.mp hr
    exact movingEdges_bound g r (period j)
      (period_dvd_of_le hrj.le) (budget r hr1)
  exact (Nat.le_add_right _ _).trans h

private lemma usable_interval_bound (g : Waves) (j N a b A : ℕ)
    (hb : b ≤ N) (hsize : A + N / 8 ≤ b - a)
    (hbad : (blockedEdges g N j).card ≤ N / 8) :
    A ≤ usable g j a b := by
  let good := (Finset.Ico a b).filter fun t =>
    ∀ r ∈ Finset.Ico 1 j, increment g r t = 0
  have hsub : Finset.Ico a b ⊆ good ∪ blockedEdges g N j := by
    intro t ht
    simp only [good, blockedEdges, Finset.mem_union, Finset.mem_filter]
    by_cases h : ∃ r ∈ Finset.Ico 1 j, increment g r t ≠ 0
    · right
      have htN : t < N := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hb
      exact ⟨Finset.mem_range.mpr htN, h⟩
    · left
      refine ⟨ht, ?_⟩
      intro r hr
      by_contra hmove
      exact h ⟨r, hr, hmove⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ico] at hc
  change A ≤ good.card
  omega

theorem ramp_room {g : Waves}
    (budget : ∀ j : ℕ, 1 ≤ j →
      ((Finset.range (period j)).filter fun t => increment g j t ≠ 0).card ≤ 2^j)
    {j : ℕ} (hj : 1 ≤ j) :
    2^(j-1) ≤ usable g j 0 (period j / 2) ∧
    2^(j-1) ≤ usable g j (period j / 2) (period j) := by
  have hbad := blockedEdges_bound budget hj
  have hamp : 2 ^ (j - 1) * 8 ≤ period j := by
    calc
      2 ^ (j - 1) * 8 = 2 ^ (j - 1 + 3) :=
        (pow_add (2 : ℕ) (j - 1) 3).symm
      _ ≤ 2 ^ (2 * j + 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ period j := period_lower_bound j
  constructor
  · exact usable_interval_bound g j (period j) 0 (period j / 2)
      (2 ^ (j - 1)) (by omega) (by omega) hbad
  · exact usable_interval_bound g j (period j) (period j / 2) (period j)
      (2 ^ (j - 1)) le_rfl (by omega) hbad

end StationaryWords.Shift
