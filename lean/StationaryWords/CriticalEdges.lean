-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalBase
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open Finset
open scoped Classical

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
    · rw [ite_eq_left hp, Finset.card_insert_of_notMem hnot]
      have hlt := hstep.2 hp
      omega
    · rw [ite_eq_right hp]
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
    rw [Nat.mod_eq_of_lt htP, hv t htP, ite_eq_left ht]
  have hright_val (t : ℕ) (ht : P / 2 ≤ t) (htP : t < P) :
      w t = ((min A (u (P / 2) t) : ℕ) : ℤ) := by
    dsimp only [w]
    rw [Nat.mod_eq_of_lt htP, hv t htP, ite_eq_right (not_lt.mpr ht)]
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

private theorem ramp_usable_self (g : Waves) (j a : ℕ) :
    usable g j a a = 0 := by
  simp [usable]

theorem wave_budget {g : Waves} (hg : Ramps g) {j : ℕ} (hj : 1 ≤ j) :
    ((Finset.range (period j)).filter fun t => increment g j t ≠ 0).card ≤ 2^j := by
  have hA : (2 : ℕ) ^ (j-1) + 2 ^ (j-1) = 2 ^ j := by
    rw [← mul_two, ← pow_succ, Nat.sub_add_cancel hj]
  unfold increment
  exact (ramp_cycle_budget (period j) (2 ^ (j-1)) (period_gt_one j) (g j) (usable g j)
    (ramp_usable_self g j) (usable_monotone_stop g j) (hg j hj)).trans hA.le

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
  · simp only [ite_eq_left hp, Finset.card_insert_of_notMem hn]
  · simp only [ite_eq_right hp, Nat.add_zero]

theorem ramp_motion {g : Waves} (hg : Ramps g) {j t : ℕ}
    (hj : 1 ≤ j) (ht : t < period j)
    (hs : 2^(j-1) ≤ usable g j 0 (period j / 2))
    (he : 2^(j-1) ≤ usable g j (period j / 2) (period j)) :
    |increment g j t| ≤ 1 ∧
      (increment g j t ≠ 0 → ∀ r ∈ Finset.Ico 1 j, increment g r t = 0) := by
  let A : ℕ := 2^(j-1)
  have hper := period_gt_one j
  have hhalf : 0 < period j / 2 := by omega
  rw [increment, Nat.mod_eq_of_lt ht]
  by_cases h : t < period j / 2
  · have hnext : g j ((t+1) % period j) =
        A - usable g j 0 (t+1) := by
      have hlt : t+1 < period j := by omega
      rw [Nat.mod_eq_of_lt hlt, hg j hj (t+1) hlt]
      by_cases h' : t+1 < period j / 2
      · rw [ite_eq_left h']
      · have hmid : t+1 = period j / 2 := by omega
        rw [ite_eq_right h', hmid, ramp_usable_self, min_eq_right (Nat.zero_le _)]
        exact (Nat.sub_eq_zero_of_le hs).symm
    rw [hnext, hg j hj t ht, ite_eq_left h,
      ramp_usable_succ g j 0 t (Nat.zero_le t)]
    by_cases hp : ∀ r ∈ Finset.Ico 1 j, increment g r t = 0
    · rw [ite_eq_left hp]
      refine ⟨?_, fun _ => hp⟩
      rw [abs_le]
      dsimp only [A]
      omega
    · rw [ite_eq_right hp, Nat.add_zero]
      dsimp only [A]
      simp
  · have hnext : g j ((t+1) % period j) =
        min A (usable g j (period j / 2) (t+1)) := by
      by_cases hlt : t+1 < period j
      · have h' : ¬ t+1 < period j / 2 := by omega
        rw [Nat.mod_eq_of_lt hlt, hg j hj (t+1) hlt, ite_eq_right h']
      · have hlast : t+1 = period j := by omega
        rw [hlast, Nat.mod_self, hg j hj 0 (by omega), ite_eq_left hhalf,
          ramp_usable_self, Nat.sub_zero]
        exact (min_eq_left he).symm
    rw [hnext, hg j hj t ht, ite_eq_right h,
      ramp_usable_succ g j (period j / 2) t (by omega)]
    by_cases hp : ∀ r ∈ Finset.Ico 1 j, increment g r t = 0
    · rw [ite_eq_left hp]
      refine ⟨?_, fun _ => hp⟩
      rw [abs_le]
      dsimp only [A]
      simp only [min_def]
      split_ifs <;> omega
    · rw [ite_eq_right hp, Nat.add_zero]
      dsimp only [A]
      simp

theorem cycle_count {P : ℕ} (hP : 0 < P) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ t, f (t+P) ↔ f t) (a N : ℕ) :
    ((range N).filter fun t => f (a+t)).card ≤
      (N / P + 1) * ((range P).filter f).card := by
  have hp (t : ℕ) : (if f (t+P) then (1:ℤ) else 0) = if f t then 1 else 0 := by
    simp only [hf]
  have he (t : ℕ) : (if f t then (1:ℤ) else 0) = 1 ↔ f t := by
    by_cases h : f t <;> simp [h]
  simpa only [he] using periodic_count (fun t => if f t then 1 else 0) P hP hp a N 1

/-- The moving offsets are used both to count available edges and
to compare two starting phases of a ramp. -/
def cycleMoves (g : Waves) (a N r : ℕ) : Finset ℕ :=
  (range N).filter fun m => increment g r (a+m) ≠ 0

theorem cycle_moves_count {g : Waves} (hg : Ramps g) (a N : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    (cycleMoves g a N r).card ≤ (N / period r + 1) * 2^r := by
  have hper (t : ℕ) : increment g r (t + period r) ≠ 0 ↔ increment g r t ≠ 0 := by
    rw [← shift_add_mod g r (t + period r), Nat.add_mod_right, shift_add_mod]
  exact (cycle_count (odometer_period_pos r) (fun t => increment g r t ≠ 0) hper a N).trans
    (Nat.mul_le_mul_left _ (wave_budget hg hr))

-- The additive term pays for a partial cycle, even when P_r exceeds N.
private lemma cycle_moves {g : Waves} (hg : Ramps g) (a N : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    (cycleMoves g a N r).card ≤ N / 2^(r+3) + 2^r := by
  refine (cycle_moves_count hg a N hr).trans ?_
  rw [Nat.add_mul, Nat.one_mul]
  apply Nat.add_le_add_right
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^(r+3))).mpr
  rw [Nat.mul_assoc, ← pow_add, show r+(r+3) = 2*r+3 by omega]
  exact (Nat.mul_le_mul_left _ (period_lower_bound r)).trans (Nat.div_mul_le_self _ _)

private lemma cycle_usable_step (g : Waves) (a N r : ℕ) :
    usable g r a (a+N) ≤ usable g (r+1) a (a+N) + (cycleMoves g a N r).card := by
  classical
  let G := fun k => (Ico a (a+N)).filter fun t =>
    ∀ i ∈ Ico 1 k, increment g i t = 0
  let E := cycleMoves g a N r
  have hsub : G r ⊆ G (r+1) ∪ E.image (fun m => a+m) := by
    intro t ht
    apply mem_union.mpr
    simp only [G, mem_filter] at ht ⊢
    obtain ⟨hi, hgood⟩ := ht
    by_cases he : increment g r t = 0
    · left
      refine ⟨hi, ?_⟩
      intro i h
      obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp h
      rcases eq_or_ne i r with h | h
      · exact h.symm ▸ he
      · exact hgood i (mem_Ico.mpr ⟨hi₁, by omega⟩)
    · right
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hi
      exact mem_image.mpr ⟨t-a, mem_filter.mpr ⟨mem_range.mpr (by omega),
        by rw [Nat.add_sub_of_le hlo]; exact he⟩, Nat.add_sub_of_le hlo⟩
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)

private lemma cycle_usable {g : Waves} (hg : Ramps g) (a N k : ℕ) :
    N + N / 2^(k+3) ≤ usable g (k+1) a (a+N) + N/8 + 2^(k+1) := by
  induction k with
  | zero =>
    have hu : usable g 1 a (a+N) = N := by simp [usable, Nat.card_Ico]
    rw [hu]
    exact Nat.le_add_right _ _
  | succ k ih =>
    have hs := cycle_usable_step g a N (k+1)
    have hm := cycle_moves hg a N (r := k+1) (by omega)
    have hd : 2 * (N / 2^(k+1+3)) ≤ N / 2^(k+3) := by
      rw [show k+1+3 = k+3+1 by omega, pow_succ 2 (k+3), ← Nat.div_div_eq_div_mul]
      omega
    rw [pow_succ 2 (k+1)]
    omega

/-- A single available-edge estimate works for the end of each half,
for the smoothing error, and for the two short transition strips. -/
theorem ramp_stop {g : Waves} (hg : Ramps g) {j a t : ℕ}
    (h : a + 2^j * 4 ≤ t) : 2^j ≤ usable g (j+1) a t := by
  have hu := cycle_usable hg a (2^j * 4) j
  rw [pow_succ 2 j] at hu
  have hu' := (Nat.le_add_right _ _).trans hu
  clear hu
  exact le_trans (by omega : 2^j ≤ usable g (j+1) a (a + 2^j * 4))
    (usable_monotone_stop g (j+1) a h)

theorem ramp_room {g : Waves} (hg : Ramps g) {j : ℕ} (hj : 1 ≤ j) :
    2^(j-1) ≤ usable g j 0 (period j / 2) ∧
    2^(j-1) ≤ usable g j (period j / 2) (period j) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [Nat.add_sub_cancel]
    have hp : 2^j * 8 ≤ period (j+1) :=
      (pow_add (2:ℕ) j 3).symm.le.trans
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans (period_lower_bound (j+1)))
    exact ⟨ramp_stop hg (by omega), ramp_stop hg (by omega)⟩

/-- A later ramp moves only on an edge left unused by every earlier ramp. -/
theorem increment_disjoint {g : Waves} (hg : Ramps g) {s : Residues} (hs : coherent s)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : increment g j (s j) ≠ 0) :
    increment g i (s i) = 0 := by
  have hp : 1 ≤ j := by omega
  obtain ⟨h₁, h₂⟩ := ramp_room hg hp
  rw [← reduce_increment g hs hi hij.le]
  exact (ramp_motion hg hp (hs.2 j hp).1 h₁ h₂).2 hj i (Finset.mem_Ico.mpr ⟨hi,hij⟩)

/-- In particular the infinite sum on the odometer has support of size at
most one, and no convention for nonsummable series is involved. -/
theorem jump_bound {g : Waves} (hg : Ramps g) {s : Residues} (hs : coherent s) :
    Summable (fun j : ℕ => if j = 0 then 0 else increment g j (s j)) ∧ |jump g s| ≤ 1 := by
  let f : ℕ → ℤ := fun j => if j = 0 then 0 else increment g j (s j)
  change Summable f ∧ |∑' j, f j| ≤ 1
  by_cases h : ∀ j, f j = 0
  · rw [show f = (fun _ => 0) from funext h]
    exact ⟨summable_zero, by simp⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hj0 : j ≠ 0 := by rintro rfl; simp [f] at hj
  have he : f j = increment g j (s j) := ite_eq_right hj0
  have hn : increment g j (s j) ≠ 0 := he ▸ hj
  have hu (i : ℕ) (hne : i ≠ j) : f i = 0 := by
    by_cases hi : i = 0
    · exact ite_eq_left hi
    rw [show f i = increment g i (s i) from ite_eq_right hi]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact increment_disjoint hg hs (by omega) hlt hn
    · by_contra hbad
      exact hn (increment_disjoint hg hs (by omega) hgt hbad)
  have hsum := hasSum_single j hu
  have hp : 1 ≤ j := by omega
  obtain ⟨h₁, h₂⟩ := ramp_room hg hp
  rw [hsum.tsum_eq, he]
  exact ⟨hsum.summable, (ramp_motion hg hp (hs.2 j hp).1 h₁ h₂).1⟩

end StationaryWords.Walks.Critical
