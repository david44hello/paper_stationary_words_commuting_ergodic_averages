-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory Filter
open scoped ENNReal Topology

private lemma polynomial_fiber_card_le (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (c : ℤ) {N : ℕ} (f : Fin N → ℤ) (hf : Function.Injective f) :
    (Finset.univ.filter fun j => P.eval (f j) = c).card ≤ P.natDegree := by
  let Q := P - Polynomial.C c
  have hQ : Q ≠ 0 := by
    intro h
    have he : P = Polynomial.C c := sub_eq_zero.mp h
    rw [he, Polynomial.natDegree_C] at hP
    exact Nat.lt_irrefl _ hP
  have hd : Q.natDegree ≤ P.natDegree := by
    calc
      Q.natDegree ≤ max P.natDegree (Polynomial.C c).natDegree := by
        apply Polynomial.natDegree_sub_le
      _ ≤ P.natDegree := by simp
  let S := Finset.univ.filter fun j => P.eval (f j) = c
  have hsub : S.image f ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have he : P.eval (f j) = c := (Finset.mem_filter.mp hj).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    change Q.eval (f j) = 0
    simp [Q, he]
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injective S hf).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := by apply Multiset.toFinset_card_le
    _ ≤ Q.natDegree := by apply Polynomial.card_roots'
    _ ≤ P.natDegree := hd

theorem missed_multiplicity {k : ℕ} (b : Lines k) (p : Fin k → Polynomial ℤ)
    (hp : ∀ i, 0 < (p i).natDegree) :
    let v := fun (n : ℕ) (i : Fin k) => vertex (b i) ((p i).eval n) i
    ∃ B : ℕ, 0 < B ∧ ∀ L N : ℕ, ∀ t : Site k,
      (Finset.univ.filter fun j : Fin N =>
        t ∈ Finset.univ.image (v (L + (j.val + 1)))).card ≤ B := by
  dsimp only
  refine ⟨(∑ i, (p i).natDegree) + 1, Nat.succ_pos _, ?_⟩
  intro L N t
  let f : Fin N → ℤ := fun j => ((L + (j.val + 1) : ℕ) : ℤ)
  have hf : Function.Injective f := by
    intro j j' h
    apply Fin.ext
    dsimp only [f] at h
    omega
  let S : Fin k → Finset (Fin N) := fun i =>
    Finset.univ.filter fun j => (p i).eval (f j) = t i - b i i
  have hle : (Finset.univ.biUnion S).card ≤ ∑ i, (p i).natDegree := by
    calc
      (Finset.univ.biUnion S).card ≤ ∑ i, (S i).card := by
        apply Finset.card_biUnion_le
      _ ≤ ∑ i, (p i).natDegree := by
        apply Finset.sum_le_sum
        intro i _
        exact polynomial_fiber_card_le (p i) (hp i) (t i - b i i) f hf
  refine le_trans (Finset.card_le_card ?_) (hle.trans (Nat.le_succ _))
  intro j hj
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
  refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
  change vertex (b i) ((p i).eval (f j)) i = t at he
  have hcoord := congrFun he i
  simp only [vertex, Pi.add_apply, axis, Pi.single_eq_same] at hcoord
  change (p i).eval (f j) = t i - b i i
  omega

end StationaryWords.Fields
