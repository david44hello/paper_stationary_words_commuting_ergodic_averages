-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

private lemma sparse_X_union {A B : Sites k} (hd : Disjoint A B) (y : Field k) :
    X (A ∪ B) y = X A y * X B y := by
  unfold X
  exact Finset.prod_union hd

private lemma sparse_X_split (A B : Sites k) (y : Field k) :
    X A y = X (A \ B) y * X (A ∩ B) y := by
  have hd : Disjoint (A \ B) (A ∩ B) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have he : (A \ B) ∪ (A ∩ B) = A := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  calc
    X A y = X ((A \ B) ∪ (A ∩ B)) y := by rw [he]
    _ = X (A \ B) y * X (A ∩ B) y := sparse_X_union hd y

private lemma sparse_X_mul (A B : Sites k) (y : Field k) :
    X A y * X B y = X ((A \ B) ∪ (B \ A)) y := by
  have hd : Disjoint (A \ B) (B \ A) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hB : X B y = X (B \ A) y * X (A ∩ B) y := by
    rw [sparse_X_split B A y, Finset.inter_comm B A]
  calc
    X A y * X B y =
        (X (A \ B) y * X (A ∩ B) y) *
          (X (B \ A) y * X (A ∩ B) y) := by
            rw [sparse_X_split A B y, hB]
    _ = (X (A \ B) y * X (B \ A) y) * X (A ∩ B) y ^ 2 := by ring
    _ = X ((A \ B) ∪ (B \ A)) y := by
      rw [X_sq, mul_one, sparse_X_union hd y]

private lemma sparse_sdiff_nonempty {A B : Sites k} (hne : A ≠ B) :
    ((A \ B) ∪ (B \ A)).Nonempty := by
  by_contra hempty
  apply hne
  ext x
  constructor
  · intro hx
    by_contra hy
    exact hempty ⟨x, Finset.mem_union.mpr
      (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hy⟩))⟩
  · intro hx
    by_contra hy
    exact hempty ⟨x, Finset.mem_union.mpr
      (Or.inr (Finset.mem_sdiff.mpr ⟨hx, hy⟩))⟩

private lemma sparse_corner_card_le (u : Site k) (n : ℤ) :
    (corner u n).card ≤ k := by
  unfold corner
  calc
    (Finset.univ.image (vertex u n)).card ≤
        (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

private lemma sparse_other_corner {A B C F : Sites k}
    (hd : Disjoint A B) (hu : A ∪ B = C ∪ F)
    (he : A = C) (hb : B.card = k) (hf : F.card = k) :
    B = F := by
  refine Finset.eq_of_subset_of_card_le ?_ (by omega)
  intro x hx
  have hmem : x ∈ C ∪ F := by
    rw [← hu]
    exact Finset.mem_union.mpr (Or.inr hx)
  rcases Finset.mem_union.mp hmem with hc | hF
  · rw [← he] at hc
    exact (Finset.disjoint_left.mp hd hc hx).elim
  · exact hF

theorem gram_sparse {q : ℕ} {μ : Law k} (hm : MomentField q μ)
    (hf : ∀ A : Sites k, A.Nonempty → FairOn μ A → (∫ y, X A y ∂μ) = 0)
    {A B : Sites k} (ha : Index A) (hb : Index B) (hne : A ≠ B)
    (h : gram μ A B ≠ 0) :
    SameStart q A B ∨ ∃ u n m, Mixed q u n m A B := by
  let D : Sites k := (A \ B) ∪ (B \ A)
  have hDne : D.Nonempty := sparse_sdiff_nonempty hne
  have hDnf : ¬ FairOn μ D := by
    intro hfair
    apply h
    unfold gram
    have he : (fun y => X A y * X B y) = X D := by
      funext y
      exact sparse_X_mul A B y
    rw [he]
    exact hf D hDne hfair
  have hDlower : 2 * k ≤ D.card := by
    by_contra hlt
    exact hDnf (hm.2.1 D (by omega))
  have hsub : D ⊆ A ∪ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hx).1)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hx).1)
  have hDle : D.card ≤ (A ∪ B).card := Finset.card_le_card hsub
  have ha_le : A.card ≤ k := ha.2
  have hb_le : B.card ≤ k := hb.2
  have hcount := Finset.card_union_add_card_inter A B
  have hDcard : D.card = 2 * k := by omega
  have hUcard : (A ∪ B).card = 2 * k := by omega
  have hacard : A.card = k := by omega
  have hbcard : B.card = k := by omega
  have hDU : D = A ∪ B :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hdis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have hpos : 0 < (A ∩ B).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
    omega
  obtain ⟨u, n, m, hp⟩ := hm.2.2 D hDcard hDnf
  rw [hDU] at hp
  obtain ⟨hn, hm', hnm, hu⟩ := hp
  have hcorners : (corner u n).card = k ∧ (corner u m).card = k := by
    have hnle := sparse_corner_card_le u n
    have hmle := sparse_corner_card_le u m
    have hsum := Finset.card_union_of_disjoint (disjoint_corners u hnm)
    rw [← hu] at hsum
    omega
  by_cases han : A = corner u n
  · left
    exact ⟨u, n, m, hn, hm', han,
      sparse_other_corner hdis hu han hbcard hcorners.2⟩
  by_cases ham : A = corner u m
  · left
    have hu' : A ∪ B = corner u m ∪ corner u n := by
      rw [hu, Finset.union_comm (corner u n) (corner u m)]
    exact ⟨u, m, n, hm', hn, ham,
      sparse_other_corner hdis hu' ham hbcard hcorners.1⟩
  · right
    exact ⟨u, n, m, ⟨hn, hm', hnm, hu⟩, hdis, hacard, hbcard, han, ham⟩

end StationaryWords.Fields
