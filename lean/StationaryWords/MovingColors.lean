-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Layers

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

private theorem moving_add_emod {x y d : ℤ} (h : x % d = y % d) (z : ℤ) :
    (x + z) % d = (y + z) % d := by
  rw [Int.add_emod x z d, h, ← Int.add_emod]

private theorem moving_fin_mod {q : ℕ} (c : Fin q) :
    (c.val : ℤ) % (q : ℤ) = (c.val : ℤ) := by
  exact Int.emod_eq_of_lt (by omega) (by omega)

private def movingRotate {q : ℕ} (hq : 0 < q) (d : ℤ) (c : Fin q) : Fin q :=
  ⟨(((c.val : ℤ) + d) % (q : ℤ)).toNat, by
    have h₀ := Int.emod_nonneg ((c.val : ℤ) + d) (show (q : ℤ) ≠ 0 by omega)
    have h₁ := Int.emod_lt_of_pos ((c.val : ℤ) + d) (show (0 : ℤ) < q by omega)
    omega⟩

private theorem movingRotate_val {q : ℕ} (hq : 0 < q) (d : ℤ) (c : Fin q) :
    ((movingRotate hq d c).val : ℤ) = ((c.val : ℤ) + d) % (q : ℤ) := by
  change ((((c.val : ℤ) + d) % (q : ℤ)).toNat : ℤ) = _
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem movingRotate_cancel {q : ℕ} (hq : 0 < q) (d : ℤ) (c : Fin q) :
    movingRotate hq (-d) (movingRotate hq d c) = c := by
  have h : ((movingRotate hq d c).val : ℤ) % (q : ℤ) =
      ((c.val : ℤ) + d) % (q : ℤ) :=
    (moving_fin_mod _).trans (movingRotate_val hq d c)
  have he := movingRotate_val hq (-d) (movingRotate hq d c)
  rw [moving_add_emod h (-d), ← sub_eq_add_neg, add_sub_cancel_right,
    moving_fin_mod c] at he
  apply Fin.ext
  omega

private theorem moving_label_val {k : ℕ} (p : Params k) (u : Site k) (n : ℤ)
    (hn : Allowed p.q n) (hq : 0 < p.q) (c s : Fin p.q)
    (hs : movingRotate hq (linear u) c = s)
    (i : Fin k) (hi : s.val + i.val < p.q) :
    (label p c (vertex u n i)).val =
      if s.val + i.val < p.q / k * k then (s.val + i.val) % k else k - 1 := by
  have hv : linear (vertex u n i) = linear u + ((i.val : ℤ) + 1) * n :=
    form_vertex (fun j : Fin k => (j.val : ℤ) + 1) u n i
  have hn' : n % (p.q : ℤ) = 1 % (p.q : ℤ) := hn
  have hm : (((i.val : ℤ) + 1) * n) % (p.q : ℤ) =
      ((i.val : ℤ) + 1) % (p.q : ℤ) := by
    rw [Int.mul_emod, hn', ← Int.mul_emod, mul_one]
  have hs' : ((c.val : ℤ) + linear u) % (p.q : ℤ) =
      (s.val : ℤ) % (p.q : ℤ) := by
    rw [← movingRotate_val hq (linear u) c, hs, moving_fin_mod s]
  have hlast : ((s.val : ℤ) + (i.val : ℤ)) % (p.q : ℤ) =
      (s.val : ℤ) + (i.val : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hslot : (((c.val : ℤ) + linear (vertex u n i) - 1) % (p.q : ℤ)).toNat =
      s.val + i.val := by
    have e₁ : (c.val : ℤ) + linear (vertex u n i) - 1 =
        ((i.val : ℤ) + 1) * n + ((c.val : ℤ) + linear u - 1) := by
      rw [hv]
      ring
    have e₂ : ((i.val : ℤ) + 1) + ((c.val : ℤ) + linear u - 1) =
        (c.val : ℤ) + linear u + (i.val : ℤ) := by
      ring
    rw [e₁, moving_add_emod hm, e₂, moving_add_emod hs', hlast]
    omega
  by_cases h : s.val + i.val < p.q / k * k
  · simp only [label, hslot, ite_eq_left h]
  · simp only [label, hslot, ite_eq_right h]

theorem moving_colors {k : ℕ} (p : Params k) (u : Site k) (n : ℤ)
    (hn : Allowed p.q n) :
    (Finset.univ.filter fun c : Fin p.q =>
      ∀ i, label p c (vertex u n i) = i).card = p.q / k := by
  have hk := p.hk
  have hq : 0 < p.q := by
    have := p.hq
    omega
  have hle : p.q / k * k ≤ p.q := Nat.div_mul_le_self p.q k
  have hblock (j : ℕ) (hj : j ∈ Finset.range (p.q / k)) :
      j * k + k ≤ p.q / k * k := by
    have hj' : j + 1 ≤ p.q / k := Finset.mem_range.mp hj
    simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right k hj'
  let first (j : ℕ) (hj : j ∈ Finset.range (p.q / k)) : Fin p.q :=
    ⟨j * k, by
      have := hblock j hj
      omega⟩
  let color (j : ℕ) (hj : j ∈ Finset.range (p.q / k)) : Fin p.q :=
    movingRotate hq (-linear u) (first j hj)
  have hcolor (j : ℕ) (hj : j ∈ Finset.range (p.q / k)) :
      movingRotate hq (linear u) (color j hj) = first j hj := by
    simpa only [neg_neg] using movingRotate_cancel hq (-linear u) (first j hj)
  symm
  rw [← Finset.card_range (p.q / k)]
  refine Finset.card_bij color ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i
    have hi : (first j hj).val + i.val < p.q / k * k := by
      change j * k + i.val < p.q / k * k
      have := hblock j hj
      omega
    apply Fin.ext
    rw [moving_label_val p u n hn hq (color j hj) (first j hj)
      (hcolor j hj) i (lt_of_lt_of_le hi hle), ite_eq_left hi]
    change (j * k + i.val) % k = i.val
    have hmod : j * k % k = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨j, Nat.mul_comm j k⟩
    rw [Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
  · intro i hi j hj h
    have he : first i hi = first j hj :=
      (hcolor i hi).symm.trans
        ((congrArg (movingRotate hq (linear u)) h).trans (hcolor j hj))
    have hmul : i * k = j * k := congrArg Fin.val he
    exact mul_right_cancel₀ (show k ≠ 0 by omega) hmul
  · intro c hc
    let s := movingRotate hq (linear u) c
    let i₀ : Fin k := ⟨0, by omega⟩
    have hi₀ : s.val + i₀.val < p.q := by
      change s.val + 0 < p.q
      simpa only [Nat.add_zero] using s.isLt
    have hzero : (label p c (vertex u n i₀)).val = i₀.val :=
      congrArg Fin.val ((Finset.mem_filter.mp hc).2 i₀)
    rw [moving_label_val p u n hn hq c s rfl i₀ hi₀] at hzero
    simp only [i₀, Nat.add_zero] at hzero
    have hlt : s.val < p.q / k * k := by
      by_contra hnot
      rw [ite_eq_right hnot] at hzero
      omega
    rw [ite_eq_left hlt] at hzero
    have heq : s.val / k * k = s.val := by
      rw [Nat.mul_comm]
      simpa only [hzero, Nat.zero_add] using Nat.mod_add_div s.val k
    have hj : s.val / k ∈ Finset.range (p.q / k) := by
      apply Finset.mem_range.mpr
      by_contra hnot
      have hge := Nat.mul_le_mul_right k (le_of_not_gt hnot)
      rw [heq] at hge
      exact (not_lt_of_ge hge) hlt
    refine ⟨s.val / k, hj, ?_⟩
    have he : first (s.val / k) hj = s := by
      apply Fin.ext
      exact heq
    exact (congrArg (movingRotate hq (-linear u)) he).trans
      (movingRotate_cancel hq (linear u) c)

end StationaryWords.Fields
