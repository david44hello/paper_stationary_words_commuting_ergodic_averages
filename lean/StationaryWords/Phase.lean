-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Visits
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Finset

/-- The j initial residues, each recorded in one of 2^(2*j) equal bins.
The final modulus makes the code total on arbitrary residue sequences. -/
def phaseCode (j : ℕ) (s : Residues) : Fin j → Fin (2^(2*j)) :=
  fun r => ⟨(s (r.val+1) * 2^(2*j) / period (r.val+1)) % 2^(2*j),
    Nat.mod_lt _ (by positivity)⟩

private lemma phase_val {s : Residues} (hs : coherent s) {j : ℕ} (r : Fin j) :
    (phaseCode j s r).val = s (r.val+1) * 2^(2*j) / period (r.val+1) := by
  have hr := (hs.2 (r.val+1) (by omega)).1
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (lt_of_le_of_lt (Nat.zero_le _) hr)).mpr
  rw [Nat.mul_comm (2^(2*j))]
  exact Nat.mul_lt_mul_of_pos_right hr (by positivity)

private lemma phase_equal_bin {s t : Residues} (hs : coherent s) (ht : coherent t)
    {j r : ℕ} (he : phaseCode j s = phaseCode j t) (hr : 1 ≤ r) (hrj : r ≤ j) :
    s r * 2^(2*j) / period r = t r * 2^(2*j) / period r := by
  have h := congrArg Fin.val (congrFun he ⟨r-1, by omega⟩)
  simpa only [phase_val hs, phase_val ht, Nat.sub_add_cancel hr] using h

private lemma phase_gap {a b p Q : ℕ} (hp : 0 < p)
    (he : a*Q / p = b*Q / p) : (b-a)*Q ≤ p := by
  have hb := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (b*Q / p))
  rw [← he, Nat.succ_mul] at hb
  have ha := Nat.div_mul_le_self (a*Q) p
  rw [Nat.sub_mul]
  omega

-- Both the union over translated moving edges and the union over
-- ramp levels use this bound, with different scaling factors.
private lemma phase_union {S I : Finset ℕ} {F : ℕ → Finset ℕ} {w B : ℕ}
    (hsub : S ⊆ I.biUnion F) (h : ∀ i ∈ I, (F i).card * w ≤ B) :
    S.card * w ≤ I.card * B := by
  have hc : S.card ≤ ∑ i ∈ I, (F i).card :=
    (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ (∑ i ∈ I, (F i).card) * w := Nat.mul_le_mul_right _ hc
    _ = ∑ i ∈ I, (F i).card * w := by rw [sum_mul]
    _ ≤ ∑ _i ∈ I, B := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

private def phaseMoves (g : Waves) (r N a : ℕ) : Finset ℕ :=
  (range N).filter fun m => increment g r (a+m) ≠ 0

-- Since a is a residue, a+m visits at most N/P + 2 period blocks.
-- Within each block the quotient and moving residue identify m.
private lemma phase_moves_bound {g : Waves} (hg : Ramps g) {r N a : ℕ}
    (hr : 1 ≤ r) (hN : period r ≤ N) (ha : a < period r) :
    (phaseMoves g r N a).card * period r ≤ 4*N*2^r := by
  have hp : 0 < period r := lt_of_le_of_lt (Nat.zero_le _) ha
  let E := (range (period r)).filter fun x => increment g r x ≠ 0
  have hc : (phaseMoves g r N a).card ≤ ((range (N / period r + 2)) ×ˢ E).card := by
    apply card_le_card_of_injOn (fun m : ℕ => ((a+m) / period r, (a+m) % period r))
    · intro m hm
      change m ∈ phaseMoves g r N a at hm
      obtain ⟨hm, hmove⟩ := mem_filter.mp hm
      have hmN := mem_range.mp hm
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul hp).mpr
        have hq := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (N / period r))
        rw [Nat.succ_mul] at hq
        rw [Nat.add_mul]
        omega
      · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
        rw [shift_add_mod]
        exact hmove
    · intro m _ n _ hmn
      have hq : (a+m) / period r = (a+n) / period r := congrArg Prod.fst hmn
      have he : (a+m) % period r = (a+n) % period r := congrArg Prod.snd hmn
      have hm := Nat.mod_add_div (a+m) (period r)
      rw [hq, he, Nat.mod_add_div] at hm
      omega
  rw [card_product, card_range] at hc
  have hE : E.card ≤ 2^r := wave_budget hg hr
  have hblocks : (N / period r + 2) * period r ≤ 4*N := by
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self N (period r)
    omega
  calc
    _ ≤ (N / period r + 2) * E.card * period r := Nat.mul_le_mul_right _ hc
    _ = (N / period r + 2) * period r * E.card := by rw [mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul hblocks hE

private def phaseBad (g : Waves) (r N a b : ℕ) : Finset ℕ :=
  (range N).filter fun m => g r ((a+m) % period r) ≠ g r ((b+m) % period r)

-- If the endpoint values differ, at least one intervening edge moves.
private lemma phase_cover (g : Waves) (r N : ℕ) {a b : ℕ} (hab : a ≤ b) :
    phaseBad g r N a b ⊆ (Ico a b).biUnion (phaseMoves g r N) := by
  intro m hm
  obtain ⟨hm, hne⟩ := mem_filter.mp hm
  by_contra hn
  apply hne
  have hconst (x : ℕ) (hax : a ≤ x) (hxb : x ≤ b) :
      g r ((a+m) % period r) = g r ((x+m) % period r) := by
    induction x, hax using Nat.le_induction with
    | base => rfl
    | succ x hax ih =>
      have he : increment g r (x+m) = 0 := by
        by_contra hmove
        exact hn (mem_biUnion.mpr ⟨x, mem_Ico.mpr ⟨hax, hxb⟩,
          mem_filter.mpr ⟨hm, hmove⟩⟩)
      rw [ih (by omega), Nat.succ_add]
      unfold increment at he
      exact (Int.ofNat_inj.mp (sub_eq_zero.mp he)).symm
  exact hconst b hab le_rfl

private lemma phase_ordered {g : Waves} (hg : Ramps g) {j r N a b : ℕ}
    (hr : 1 ≤ r) (hrj : r ≤ j) (hN : period r ≤ N)
    (hab : a ≤ b) (hb : b < period r)
    (he : a * 2^(2*j) / period r = b * 2^(2*j) / period r) :
    (phaseBad g r N a b).card * 2^j ≤ 4*N := by
  have hp : 0 < period r := lt_of_le_of_lt (Nat.zero_le _) hb
  have hgap := phase_gap hp he
  have hc : (phaseBad g r N a b).card * period r ≤ (b-a) * (4*N*2^r) := by
    rw [← Nat.card_Ico a b]
    apply phase_union (phase_cover g r N hab)
    intro x hx
    exact phase_moves_bound hg hr hN ((mem_Ico.mp hx).2.trans hb)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^j * period r)
  calc
    _ = (phaseBad g r N a b).card * period r * 2^(2*j) := by
      rw [two_mul j, pow_add]
      ring
    _ ≤ (b-a) * (4*N*2^r) * 2^(2*j) := Nat.mul_le_mul_right _ hc
    _ = 4*N*2^r * ((b-a) * 2^(2*j)) := by ring
    _ ≤ 4*N*2^j * period r := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hrj)) hgap
    _ = 4*N * (2^j * period r) := Nat.mul_assoc _ _ _

private lemma phase_level {g : Waves} (hg : Ramps g) {s t : Residues}
    (hs : coherent s) (ht : coherent t) {j r N : ℕ} (hr : 1 ≤ r) (hrj : r ≤ j)
    (hN : period j ≤ N) (he : phaseCode j s = phaseCode j t) :
    (phaseBad g r N (s r) (t r)).card * 2^j ≤ 4*N := by
  have hp : 0 < period j := by unfold period; positivity
  have hNr := (Nat.le_of_dvd hp (nested_periods hrj)).trans hN
  have hbin := phase_equal_bin hs ht he hr hrj
  rcases le_total (s r) (t r) with h | h
  · exact phase_ordered hg hr hrj hNr h (ht.2 r hr).1 hbin
  · have hsym : phaseBad g r N (s r) (t r) = phaseBad g r N (t r) (s r) := by
      ext m
      simp only [phaseBad, mem_filter]
      rw [ne_comm]
    rw [hsym]
    exact phase_ordered hg hr hrj hNr h (hs.2 r hr).1 hbin.symm

/-- Two coherent starts in the same bins give the same total height
except on a fraction at most 4*j/2^j of any prefix of length at least P_j. -/
theorem phase_estimate {g : Waves} (hg : Ramps g) {s t : Residues}
    (hs : coherent s) (ht : coherent t) {j N : ℕ} (hj : 1 ≤ j)
    (hN : period j ≤ N) (he : phaseCode j s = phaseCode j t) :
    (((Finset.range N).filter fun m =>
      totalHeight g j (s j+m) ≠ totalHeight g j (t j+m)).card : ℝ) / N ≤
        4*(j:ℝ) / (2:ℝ)^j := by
  let D := (range N).filter fun m =>
    totalHeight g j (s j+m) ≠ totalHeight g j (t j+m)
  let F := fun r => phaseBad g r N (s r) (t r)
  have hsub : D ⊆ (Icc 1 j).biUnion F := by
    intro m hm
    obtain ⟨hm, hne⟩ := mem_filter.mp hm
    by_contra hn
    apply hne
    unfold totalHeight
    refine sum_congr rfl ?_
    intro r hr
    obtain ⟨hr₁, hrj⟩ := mem_Icc.mp hr
    have hval : g r ((s r+m) % period r) = g r ((t r+m) % period r) := by
      by_contra h
      exact hn (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hm, h⟩⟩)
    rw [← Nat.mod_add_mod (s j) (period r) m, reduce_residue hs hr₁ hrj,
        ← Nat.mod_add_mod (t j) (period r) m, reduce_residue ht hr₁ hrj, hval]
  have hc : D.card * 2^j ≤ 4*j*N := by
    calc
      _ ≤ (Icc 1 j).card * (4*N) := by
        apply phase_union hsub
        intro r hr
        obtain ⟨hr₁, hrj⟩ := mem_Icc.mp hr
        exact phase_level hg hs ht hr₁ hrj hN he
      _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel]; ring
  have hn : 0 < N := (lt_of_le_of_lt (Nat.zero_le _) (hs.2 j hj).1).trans_le hN
  change (D.card : ℝ) / N ≤ _
  apply (div_le_div_iff₀ (by exact_mod_cast hn : 0 < (N:ℝ)) (by positivity)).mpr
  exact_mod_cast hc

end StationaryWords.Shift
