-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.AtomicCancellation
public import StationaryWords.AtomicParameters
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset

/-- Symbolic and limiting assumptions on the two integer sequences of §5.7. -/
structure AtomicData (p q : ℕ → ℕ) : Prop where
  step : ∀ j, 0 < p j ∧ p j < q j ∧ p j % 4 = 1 ∧ q j % 4 = 1
  grow : Tendsto p atTop atTop
  sparse : Tendsto (fun j => (p j : ℝ) / q j) atTop (𝓝 0)
  summable : Summable (fun j => (q j : ℝ)⁻¹)

theorem atomic_exists_data {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : ℕ → ℕ, AtomicData p q ∧ (∑' j, (q j : ℝ)⁻¹) < ε / 4 := by
  obtain ⟨p, q, h, hp, hpq, hq, hε'⟩ := atomic_parameters ε hε
  exact ⟨p, q, ⟨h, hp, hpq, hq⟩, hε'⟩

def atomicLen (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => q t * atomicLen q t

/-- False indexes A, true indexes E. Only coordinates below atomicLen q t are
part of the finite tile. Extending the recursion to all naturals simplifies indexing. -/
def atomicTile (p q : ℕ → ℕ) : ℕ → Bool → ℕ → Bool
  | 0, _, _ => true
  | t+1, e, i =>
    let k := i / atomicLen q t
    let n := i % atomicLen q t
    if k < (if e then p t else 1) then atomicTile p q t true n
    else
      let x := atomicTile p q t false n
      if (if e then (k-p t)%4 < 2 else k%2 = 0) then x else !x

def atomicLetter (p q : ℕ → ℕ) (t : ℕ) (e : Bool) (i : ℕ) : ℂ :=
  sign (atomicTile p q t e i)

@[simp] theorem norm_atomicLetter (p q : ℕ → ℕ) (t : ℕ) (e : Bool) (i : ℕ) :
    ‖atomicLetter p q t e i‖ = 1 := by
  simp [atomicLetter, sign]; split <;> simp

theorem atomic_neg_sign (x : Bool) : (sign (!x) : ℂ) = -(sign x : ℂ) := by
  cases x <;> simp [sign]

/-- Compatibility with E prefixes, with no condition on nonpositive coordinates. -/
def AtomicStarts (p q : ℕ → ℕ) (a : Word) : Prop :=
  ∀ t n : ℕ, n < atomicLen q t → a ((n + 1 : ℕ) : ℤ) = atomicTile p q t true n

variable {p q : ℕ → ℕ}

theorem AtomicData.qpos (h : AtomicData p q) (j : ℕ) : 0 < q j :=
  (h.step j).1.trans (h.step j).2.1

theorem AtomicData.len_pos (h : AtomicData p q) (t : ℕ) : 0 < atomicLen q t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih => exact Nat.mul_pos (h.qpos t) ih

theorem AtomicData.len_strict (h : AtomicData p q) : StrictMono (atomicLen q) := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [atomicLen]
  exact lt_mul_of_one_lt_left (h.len_pos t) (lt_of_le_of_lt (h.step t).1 (h.step t).2.1)

theorem atomicLen_dvd {j t : ℕ} (hjt : j ≤ t) (q : ℕ → ℕ) :
    atomicLen q j ∣ atomicLen q t := by
  induction t, hjt using Nat.le_induction with
  | base => exact dvd_refl _
  | succ t _ ih => exact dvd_mul_of_dvd_right ih _

theorem atomic_tile_block (p q : ℕ → ℕ) (t : ℕ) (e : Bool) (k n : ℕ)
    (hn : n < atomicLen q t) :
    atomicTile p q (t+1) e (k * atomicLen q t + n) =
      if k < (if e then p t else 1) then atomicTile p q t true n
      else if (if e then (k-p t)%4 < 2 else k%2 = 0) then atomicTile p q t false n
      else !(atomicTile p q t false n) := by
  have hm : 0 < atomicLen q t := Nat.zero_lt_of_lt hn
  have hd : (k * atomicLen q t + n) / atomicLen q t = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hn, zero_add]
  have hr : (k * atomicLen q t + n) % atomicLen q t = n := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  rw [atomicTile]
  simp only [hd, hr]

theorem atomic_A_block (p q : ℕ → ℕ) (t k n : ℕ) (hk : 0 < k)
    (hn : n < atomicLen q t) :
    atomicLetter p q (t+1) false (k * atomicLen q t + n) =
      (-1 : ℂ)^k * atomicLetter p q t false n := by
  unfold atomicLetter
  rw [atomic_tile_block _ _ _ _ _ _ hn, neg_one_pow_eq_ite]
  simp [Nat.not_lt_of_ge hk, Nat.even_iff]
  split <;> simp [atomic_neg_sign]

theorem atomic_E_run (p q : ℕ → ℕ) (t k n : ℕ) (hk : k < p t)
    (hn : n < atomicLen q t) :
    atomicTile p q (t+1) true (k * atomicLen q t + n) = atomicTile p q t true n := by
  rw [atomic_tile_block _ _ _ _ _ _ hn]
  simp [hk]

theorem atomic_E_group (p q : ℕ → ℕ) (t k n : ℕ) (hn : n < 2 * atomicLen q t) :
    atomicLetter p q (t+1) true ((p t + 4*k) * atomicLen q t + (2*atomicLen q t + n)) =
      -atomicLetter p q (t+1) true ((p t + 4*k) * atomicLen q t + n) := by
  let m := atomicLen q t
  have hm : 0 < m := by unfold m; omega
  have hu : n / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr hn
  have hv := Nat.mod_lt n hm
  let l := p t + 4*k + n/m
  have h1 : (p t + 4*k) * m + n = l * m + n%m := by
    unfold l
    rw [Nat.add_mul (p t + 4*k) (n/m), Nat.add_assoc, Nat.div_add_mod']
  have h2 : (p t + 4*k) * m + (2*m + n) = (l+2) * m + n%m := by
    rw [Nat.add_mul l 2]; omega
  have hnn := Nat.zero_le (n/m)
  have hl : p t ≤ l ∧ (l-p t)%4 < 2 ∧ ¬ (l+2-p t)%4 < 2 := by unfold l; omega
  unfold atomicLetter
  rw [h1, h2, atomic_tile_block _ _ _ _ _ _ hv, atomic_tile_block _ _ _ _ _ _ hv]
  simp [Nat.not_lt_of_ge hl.1, show ¬ l+2 < p t by omega, hl.2.1, hl.2.2, atomic_neg_sign]

theorem AtomicData.E_prefix (h : AtomicData p q) {t u n : ℕ}
    (htu : t ≤ u) (hn : n < atomicLen q t) :
    atomicTile p q u true n = atomicTile p q t true n := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have hu' := atomic_E_run p q u 0 n (h.step u).1 (hn.trans_le (h.len_strict.monotone hu))
    simp only [zero_mul, zero_add] at hu'
    exact hu'.trans ih

theorem AtomicData.exists_starts (h : AtomicData p q) :
    ∃ a : Word, AtomicStarts p q a := by
  refine ⟨fun z => atomicTile p q z.toNat true (z.toNat - 1), ?_⟩
  intro t n hn
  simp only [Int.toNat_natCast, Nat.add_sub_cancel]
  rcases le_total t (n+1) with hu | hu
  · exact h.E_prefix hu hn
  · exact (h.E_prefix hu (lt_of_lt_of_le (Nat.lt_succ_self _) (h.len_strict.id_le _))).symm

theorem AtomicStarts.letter {a : Word} (ha : AtomicStarts p q a) {t n : ℕ}
    (hn : n < atomicLen q t) : atomicWeight a n = atomicLetter p q t true n := by
  simp only [atomicWeight, atomicLetter, ha t n hn]

theorem atomic_signed_block (p q : ℕ → ℕ) (t : ℕ) (e : Bool) (k : ℕ) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ ∃ c : Bool, ∀ n < atomicLen q t,
      atomicLetter p q (t+1) e (k * atomicLen q t + n) = s * atomicLetter p q t c n := by
  by_cases hu : k < (if e then p t else 1)
  · refine ⟨1, norm_one, true, fun n hn => ?_⟩
    simp [atomicLetter, atomic_tile_block p q t e k n hn, hu]
  by_cases hv : (if e then (k-p t)%4 < 2 else k%2 = 0)
  · refine ⟨1, norm_one, false, fun n hn => ?_⟩
    simp only [atomicLetter, atomic_tile_block p q t e k n hn, ite_eq_right hu, ite_eq_left hv, one_mul]
  · refine ⟨-1, by simp, false, fun n hn => ?_⟩
    simp only [atomicLetter, atomic_tile_block p q t e k n hn, ite_eq_right hu, ite_eq_right hv,
      atomic_neg_sign, neg_one_mul]

theorem atomic_inner_A (p q : ℕ → ℕ) (t : ℕ) (e : Bool) (k : ℕ)
    (hp : 0 < p t) (hk : p t ≤ k) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ n < atomicLen q t,
      atomicLetter p q (t+1) e (k * atomicLen q t + n) = s * atomicLetter p q t false n := by
  have hu : ¬k < (if e then p t else 1) := by split <;> omega
  by_cases hv : (if e then (k-p t)%4 < 2 else k%2 = 0)
  · refine ⟨1, norm_one, fun n hn => ?_⟩
    simp only [atomicLetter, atomic_tile_block p q t e k n hn, ite_eq_right hu, ite_eq_left hv, one_mul]
  · refine ⟨-1, by simp, fun n hn => ?_⟩
    simp only [atomicLetter, atomic_tile_block p q t e k n hn, ite_eq_right hu, ite_eq_right hv,
      atomic_neg_sign, neg_one_mul]

theorem AtomicData.aligned (h : AtomicData p q) {j t : ℕ} (hjt : j ≤ t)
    (e : Bool) (b : ℕ) (hb : (b+1) * atomicLen q j ≤ atomicLen q t) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ ∃ c : Bool, ∀ n < atomicLen q j,
      atomicLetter p q t e (b * atomicLen q j + n) = s * atomicLetter p q j c n := by
  induction t, hjt using Nat.le_induction generalizing e b with
  | base =>
    have hb' : b+1 ≤ 1 := le_of_mul_le_mul_right (by simpa using hb) (h.len_pos j)
    have : b = 0 := by omega
    exact ⟨1, norm_one, e, fun n _ => by simp [this]⟩
  | succ t hjt ih =>
    obtain ⟨v, hv⟩ := atomicLen_dvd hjt q
    have hv' : atomicLen q t = v * atomicLen q j := hv.trans (Nat.mul_comm _ _)
    have hv0 : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ h.len_pos t :
      0 < atomicLen q j * v)
    have hr : (b%v + 1) * atomicLen q j ≤ atomicLen q t := by
      rw [hv']
      exact Nat.mul_le_mul_right _ (Nat.mod_lt b hv0)
    obtain ⟨s, hs, c, hc⟩ := atomic_signed_block p q t e (b/v)
    obtain ⟨u, hu, a, ha⟩ := ih c (b%v) hr
    refine ⟨s*u, by rw [norm_mul, hs, hu, mul_one], a, fun n hn => ?_⟩
    have hsmall : b%v * atomicLen q j + n < atomicLen q t := by
      rw [Nat.succ_mul] at hr; omega
    have he : b * atomicLen q j + n =
        b/v * atomicLen q t + (b%v * atomicLen q j + n) := by
      rw [hv', ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, Nat.div_add_mod']
    rw [he, hc _ hsmall, ha _ hn, mul_assoc]

theorem AtomicStarts.aligned {a : Word} (ha : AtomicStarts p q a)
    (h : AtomicData p q) (j b : ℕ) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ ∃ c : Bool, ∀ n < atomicLen q j,
      atomicWeight a (b * atomicLen q j + n) = s * atomicLetter p q j c n := by
  let t := j + (b+1) * atomicLen q j
  have ht : (b+1) * atomicLen q j ≤ atomicLen q t :=
    le_trans (Nat.le_add_left _ _) (h.len_strict.id_le t)
  obtain ⟨s, hs, c, hc⟩ := h.aligned (Nat.le_add_right j _) true b ht
  refine ⟨s, hs, c, fun n hn => ?_⟩
  rw [Nat.succ_mul] at ht
  exact (ha.letter (t := t) (by omega)).trans (hc n hn)

theorem AtomicStarts.A_blocks {a : Word} (ha : AtomicStarts p q a)
    (h : AtomicData p q) (t b k : ℕ) (hp : p t ≤ k) (hk : k < q t) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ n < atomicLen q t,
      atomicWeight a (b * (q t * atomicLen q t) + (k * atomicLen q t + n)) =
        s * atomicLetter p q t false n := by
  obtain ⟨s, hs, c, hc⟩ := ha.aligned h (t+1) b
  obtain ⟨u, hu, ha'⟩ := atomic_inner_A p q t c k (h.step t).1 hp
  refine ⟨s*u, by rw [norm_mul, hs, hu, mul_one], fun n hn => ?_⟩
  have hn' : k * atomicLen q t + n < atomicLen q (t+1) := by
    rw [atomicLen]
    have := Nat.mul_le_mul_right (atomicLen q t) hk
    rw [Nat.succ_mul] at this
    omega
  rw [← show atomicLen q (t+1) = q t * atomicLen q t from rfl, hc _ hn', ha' _ hn, mul_assoc]

end StationaryWords.Shift
