-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.AtomicDiscrepancy
public import StationaryWords.AtomicSupportPoint
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset

variable {p q : ℕ → ℕ} {a : Word}

theorem atomic_iterate (a : Word) (n : ℕ) (i : ℤ) : (S^[n] a) i = a (n + i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S_apply, ih]
    congr 1
    omega

theorem atomic_shift_weight (a : Word) (b i : ℕ) :
    atomicWeight (S^[b] a) i = atomicWeight a (b+i) := by
  simp only [atomicWeight, atomic_iterate]
  congr 3

theorem atomic_sign_inj {x y : Bool} (h : (sign x : ℂ) = (sign y : ℂ)) : x = y := by
  cases x <;> cases y <;> norm_num [sign] at *

theorem atomic_phase_sign {s : ℂ} {x y : Bool}
    (h : (sign x : ℂ) = s * (sign y : ℂ)) : s = 1 ∨ s = -1 := by
  cases x <;> cases y <;> simp [sign] at h <;> grind

theorem AtomicStarts.oriented (ha : AtomicStarts p q a) (h : AtomicData p q) (j b : ℕ) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ c : Bool, ∀ n < atomicLen q j,
      atomicWeight a (b * atomicLen q j + n) = s * atomicLetter p q j c n := by
  obtain ⟨s, _, c, hc⟩ := ha.aligned h j b
  exact ⟨s, atomic_phase_sign (hc 0 (h.len_pos _)), c, hc⟩

def atomicPhase (p : ℕ → ℕ) (j : ℕ) (e : Bool) (k : ℕ) : ℂ :=
  if (if e then (k-p j)%4 < 2 else k%2 = 0) then 1 else -1

theorem atomicPhase_sign (p : ℕ → ℕ) (t : ℕ) (e : Bool) (k : ℕ) :
    atomicPhase p t e k = 1 ∨ atomicPhase p t e k = -1 := by
  unfold atomicPhase
  split <;> split <;> simp

theorem AtomicData.phase_block (h : AtomicData p q) (t : ℕ) (e : Bool) (k : ℕ)
    (hk : p t ≤ k) (n : ℕ) (hn : n < atomicLen q t) :
    atomicLetter p q (t+1) e (k * atomicLen q t + n) =
      atomicPhase p t e k * atomicLetter p q t false n := by
  have hp := (h.step t).1
  have hu : ¬ k < (if e then p t else 1) := by split <;> omega
  unfold atomicLetter atomicPhase
  rw [atomic_tile_block _ _ _ _ _ _ hn, ite_eq_right hu]
  split <;> split <;> simp [atomic_neg_sign]

theorem AtomicData.phase_four (h : AtomicData p q) (t r : ℕ) :
    (atomicPhase p t true (p t + 4*r) = 1 ∧
      atomicPhase p t true (p t + 4*r+1) = 1 ∧
      atomicPhase p t true (p t + 4*r+2) = -1 ∧
      atomicPhase p t true (p t + 4*r+3) = -1) ∧
    (atomicPhase p t false (p t + 4*r) = -1 ∧
      atomicPhase p t false (p t + 4*r+1) = 1 ∧
      atomicPhase p t false (p t + 4*r+2) = -1 ∧
      atomicPhase p t false (p t + 4*r+3) = 1) := by
  have hp := (h.step t).2.2.1
  simp only [atomicPhase, Bool.false_eq_true, ↓reduceIte]
  repeat' constructor
  all_goals split <;> first | rfl | omega

theorem AtomicData.has_phase (h : AtomicData p q) (t : ℕ) (e : Bool)
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ∃ k, p t ≤ k ∧ k < q t ∧ s * atomicPhase p t e k = 1 := by
  have h0 := h.step t
  have h1 : atomicPhase p t e (p t + 1) = 1 := by
    cases e
    · simpa using (h.phase_four t 0).2.2.1
    · simpa using (h.phase_four t 0).1.2.1
  have h2 : atomicPhase p t e (p t + 2) = -1 := by
    cases e
    · simpa using (h.phase_four t 0).2.2.2.1
    · simpa using (h.phase_four t 0).1.2.2.1
  rcases hs with rfl | rfl
  · exact ⟨p t + 1, by omega, by omega, by rw [h1, one_mul]⟩
  · exact ⟨p t + 2, by omega, by omega, by rw [h2]; norm_num⟩

theorem AtomicStarts.return_block (ha : AtomicStarts p q a) (h : AtomicData p q) (t b : ℕ) :
    ∃ d < atomicLen q (t+2), ∀ n < atomicLen q t,
      atomicWeight a (b * atomicLen q (t+2) + (d+n)) = atomicWeight a n := by
  obtain ⟨s, hs, e, he⟩ := ha.oriented h (t+2) b
  obtain ⟨k, hk, hk', hp⟩ := h.has_phase (t+1) e s hs
  have hlen : (k+1) * atomicLen q (t+1) ≤ atomicLen q (t+2) :=
    Nat.mul_le_mul_right _ hk'
  rw [Nat.succ_mul] at hlen
  have hlt := h.len_pos (t+1)
  refine ⟨k * atomicLen q (t+1), by omega, ?_⟩
  intro n hn
  have hn' : n < atomicLen q (t+1) := hn.trans (h.len_strict (Nat.lt_succ_self t))
  have hfirst : atomicLetter p q (t+1) false n = atomicLetter p q t true n := by
    have h0 := atomic_tile_block p q t false 0 n hn
    simp only [zero_mul, zero_add, Bool.false_eq_true, ↓reduceIte, Nat.zero_lt_one] at h0
    simp only [atomicLetter, h0]
  rw [he _ (by omega), h.phase_block (t+1) e k hk _ hn', ← mul_assoc, hp, one_mul, hfirst]
  exact (ha.letter hn).symm

theorem AtomicStarts.returns (ha : AtomicStarts p q a) (h : AtomicData p q) (j : ℕ) :
    ∃ M : ℕ, ∀ b : ℕ, ∃ k ≤ M,
      ∀ i : ℕ, i < j → (S^[b+k] a) ((i+1 : ℕ) : ℤ) = a ((i+1 : ℕ) : ℤ) := by
  let m := atomicLen q (j+2)
  have hm : 0 < m := h.len_pos _
  refine ⟨2*m, fun b => ?_⟩
  obtain ⟨d, hd, hret⟩ := ha.return_block h j (b/m+1)
  change d < m at hd
  have hmod := Nat.mod_lt b hm
  have he := Nat.div_add_mod' b m
  have hmul : (b/m+1)*m = b/m*m + m := Nat.succ_mul _ _
  refine ⟨(b/m+1)*m+d-b, by omega, ?_⟩
  intro i hi
  apply atomic_sign_inj
  change atomicWeight (S^[_] a) i = atomicWeight a i
  rw [atomic_shift_weight, Nat.add_sub_of_le (show b ≤ (b/m+1)*m+d by omega), Nat.add_assoc]
  exact hret i (hi.trans_le (h.len_strict.id_le j))

theorem AtomicStarts.support_cancels (ha : AtomicStarts p q a) (h : AtomicData p q)
    {ν : Law} (hν : Stationary ν) (hK : K ν ⊆ closure (Set.range fun n : ℕ => S^[n] a)) :
    ∃ z ∈ K ν, CancelsL1 z := by
  obtain ⟨z, hz, hz'⟩ := atomic_support_point a ν hν hK (ha.returns h)
  have hu : AtomicStarts p q z := fun t n hn => (hz' n).trans (ha t n hn)
  exact ⟨z, hz, hu.cancels h⟩

end StationaryWords.Shift
