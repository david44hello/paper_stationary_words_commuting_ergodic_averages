-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.AtomicRecurrence
public import StationaryWords.AtomicUniformBlocks
public import StationaryWords.AtomicWindow
public import StationaryWords.AtomicBalance
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset

variable {p q : ℕ → ℕ} {a : Word}

/-- The window estimate tests agreement on positive coordinates 1 through m_t. -/
def atomicModel (p q : ℕ → ℕ) (t : ℕ) (s : ℂ) : Word :=
  fun z => if s * atomicLetter p q t false (z.toNat - 1) = 1 then true else false

theorem atomic_matches_model {x : Word} {s : ℂ} {t i : ℕ}
    (hi : atomicWeight x i = s * atomicLetter p q t false i) :
    x ((i+1 : ℕ) : ℤ) = atomicModel p q t s ((i+1 : ℕ) : ℤ) := by
  simp only [atomicModel, Int.toNat_natCast, Nat.add_sub_cancel, ← hi, atomicWeight]
  cases x ((i+1 : ℕ) : ℤ) <;> norm_num [sign]

def atomicFSum (f : Word → ℝ) (x : Word) (m : ℕ) : ℝ :=
  ∑ n ∈ range m, f (S^[n] x)

theorem atomicFSum_bound (f : Word → ℝ) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Word) (m : ℕ) :
    |atomicFSum f x m| ≤ B * m := by
  unfold atomicFSum
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le_of_le _ (n := fun _ => B) ?_).trans ?_
  · intro i _
    exact (Real.norm_eq_abs _).le.trans (hb _)
  · simp [nsmul_eq_mul, mul_comm]

def AtomicWindowAt (f : Word → ℝ) (η : ℝ) (m : ℕ) : Prop :=
  ∀ x y : Word, (∀ i : ℕ, i < m → x ((i+1 : ℕ) : ℤ) = y ((i+1 : ℕ) : ℤ)) →
    |atomicFSum f x m - atomicFSum f y m| ≤ η*m

def atomicBlock (f : Word → ℝ) (a : Word) (m b k : ℕ) : ℝ :=
  atomicFSum f (S^[b+k*m] a) m

def atomicACost (p q : ℕ → ℕ) (t : ℕ) (f : Word → ℝ) (s : ℂ) :=
  atomicFSum f (atomicModel p q t s) (atomicLen q t)

def atomicCenter (p q : ℕ → ℕ) (t : ℕ) (f : Word → ℝ) :=
  (atomicACost p q t f 1 + atomicACost p q t f (-1)) / 2

theorem AtomicStarts.four_cost (ha : AtomicStarts p q a) (h : AtomicData p q) (t b : ℕ)
    (f : Word → ℝ) {η : ℝ} (hw : AtomicWindowAt f η (atomicLen q t))
    (r : ℕ) (hr : p t + 4*r + 3 < q t) :
    let u := atomicBlock f a (atomicLen q t) (b * atomicLen q (t+1))
    |u (p t+4*r) + u (p t+4*r+1) + u (p t+4*r+2) + u (p t+4*r+3) -
      4 * atomicCenter p q t f| ≤ 4 * (η * atomicLen q t) := by
  obtain ⟨s, hs, c, hc⟩ := ha.oriented h (t+1) b
  let m := atomicLen q t
  let d := b * atomicLen q (t+1)
  let u := atomicBlock f a m d
  let C := atomicACost p q t f
  have hu (k : ℕ) (hk : p t ≤ k) (hk' : k < q t) :
      |u k - C (s * atomicPhase p t c k)| ≤ η * m := by
    apply hw
    intro i hi
    apply atomic_matches_model
    have hi' : k * m + i < atomicLen q (t+1) := by
      have he : (k+1)*m ≤ atomicLen q (t+1) := Nat.mul_le_mul_right m hk'
      rw [Nat.succ_mul] at he
      change i < m at hi
      omega
    rw [atomic_shift_weight, Nat.add_assoc, hc _ hi', h.phase_block t c k hk i hi, mul_assoc]
  have h0 := abs_le.mp (hu (p t+4*r) (by omega) (by omega))
  have h1 := abs_le.mp (hu (p t+4*r+1) (by omega) (by omega))
  have h2 := abs_le.mp (hu (p t+4*r+2) (by omega) (by omega))
  have h3 := abs_le.mp (hu (p t+4*r+3) (by omega) hr)
  change |u _ + u _ + u _ + u _ - 4 * ((C 1 + C (-1)) / 2)| ≤ 4 * (η * m)
  have balance :
      C (s * atomicPhase p t c (p t + 4*r)) + C (s * atomicPhase p t c (p t + 4*r+1)) +
      C (s * atomicPhase p t c (p t + 4*r+2)) + C (s * atomicPhase p t c (p t + 4*r+3)) =
      4 * ((C 1 + C (-1))/2) := by
    obtain ⟨⟨i0,i1,i2,i3⟩,⟨j0,j1,j2,j3⟩⟩ := h.phase_four t r
    cases c
    · rw [j0,j1,j2,j3]
      rcases hs with rfl | rfl <;> simp <;> ring
    · rw [i0,i1,i2,i3]
      rcases hs with rfl | rfl <;> simp <;> ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem atomicFSum_chunks (f : Word → ℝ) (a : Word) (b q m : ℕ) :
    (∑ n ∈ range (q*m), f (S^[b+n] a)) =
      ∑ k ∈ range q, atomicBlock f a m b k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
    congr 1
    unfold atomicBlock atomicFSum
    refine sum_congr rfl fun n _ => ?_
    rw [← Function.iterate_add_apply, Nat.add_comm n, Nat.add_assoc]

def AtomicUniform (a : Word) : Prop :=
  ∀ f : Word → ℝ, Continuous f → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ,
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ,
      |(N : ℝ)⁻¹ * (∑ n ∈ range N, f (S^[b+n] a)) - c| ≤ ε

theorem AtomicStarts.uniform (ha : AtomicStarts p q a) (h : AtomicData p q)
    : AtomicUniform a := by
  intro f hf ε hε
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb (x : Word) : |f x| ≤ B := by simpa using hB x (Set.mem_univ _)
  have hB0 := (abs_nonneg _).trans (hb a)
  let η := ε / 4
  have hη : 0 < η := by unfold η; positivity
  have hsmall : Tendsto (fun t => 2 * B * ((p t : ℝ) / q t)) atTop (𝓝 0) := by
    simpa using h.sparse.const_mul (2*B)
  obtain ⟨t, hw, hsp⟩ := ((h.len_strict.tendsto_atTop.eventually (atomic_window f hf η hη)).and
    (hsmall.eventually (gt_mem_nhds hη))).exists
  let m := atomicLen q t
  let C := atomicCenter p q t f
  have hc : |C| ≤ B * m := by
    have h1 := abs_le.mp (atomicFSum_bound f hb (atomicModel p q t 1) m)
    have h2 := abs_le.mp (atomicFSum_bound f hb (atomicModel p q t (-1)) m)
    change |(atomicFSum f (atomicModel p q t 1) m + atomicFSum f (atomicModel p q t (-1)) m)
      / 2| ≤ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : 0 < m := h.len_pos _
  have hq : 0 < (q t : ℝ) := by exact_mod_cast h.qpos t
  have hs : 2 * (B * m) * p t ≤ η * m * q t := by
    change 2*B*((p t : ℝ) / q t) < η at hsp
    rw [← mul_div_assoc, div_lt_iff₀ hq] at hsp
    linarith [mul_le_mul_of_nonneg_right hsp.le (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨C / m, atomic_uniform_blocks (fun n => f (S^[n] a)) B (fun _ => hb _) _
    ε hε (q t * m) (Nat.mul_pos (h.qpos _) hm) ?_⟩
  intro b
  let u := atomicBlock f a m (b * (q t * m))
  have hu (k : ℕ) (_ : k < p t) : |u k| ≤ B * m := atomicFSum_bound f hb _ _
  have hcost := atomic_balance u C (B*m) (η*m) (p t) (q t) (h.step t).2.1 (h.step t).2.2
    (by positivity) (by positivity) hs hu hc (ha.four_cost h t b f hw)
  rw [atomicFSum_chunks, Nat.cast_mul]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [show (q t : ℝ) * m * (C / m) = q t * C by field_simp]
  refine hcost.trans (le_of_eq ?_)
  unfold η
  ring


end StationaryWords.Shift
