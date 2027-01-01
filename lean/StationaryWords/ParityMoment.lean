-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Cross
public import StationaryWords.Geometry
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
variable {k q : ℕ}

private def parityDiff (A B : Sites k) : Sites k :=
  (A \ B) ∪ (B \ A)

private theorem parityDiff_cancel (A B : Sites k) :
    parityDiff (parityDiff A B) B = A := by
  apply Finset.ext
  intro t
  simp only [parityDiff, Finset.mem_union, Finset.mem_sdiff]
  tauto

private theorem parity_X_mul (A B : Sites k) (y : Field k) :
    X A y * X B y = X (parityDiff A B) y := by
  have he : A ∪ B = parityDiff A B ∪ (A ∩ B) := by
    apply Finset.ext
    intro t
    simp only [parityDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hd : Disjoint (parityDiff A B) (A ∩ B) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [parityDiff, Finset.mem_union, Finset.mem_sdiff] at ht
    simp only [Finset.mem_inter] at ht'
    tauto
  calc
    X A y * X B y = X (A ∪ B) y * X (A ∩ B) y := by
      unfold X
      rw [Finset.prod_union_inter]
    _ = (X (parityDiff A B) y * X (A ∩ B) y) * X (A ∩ B) y := by
      rw [he]
      unfold X
      rw [Finset.prod_union hd]
    _ = X (parityDiff A B) y := by
      rw [mul_assoc, ← pow_two, X_sq, mul_one]

private theorem parity_prod (u : Site k) (J : Finset (Steps q)) (y : Field k) :
    (∏ n ∈ J, parities q u y n) = X (J.biUnion fun n => corner u n.val) y := by
  have hd : (↑J : Set (Steps q)).PairwiseDisjoint
      (fun n => corner u n.val) := by
    intro n _ m _ hne
    exact disjoint_corners u (fun h => hne (Subtype.ext h))
  unfold parities Y X
  rw [Finset.prod_biUnion hd]

private theorem parity_whole_sdiff {u : Site k} {A B : Sites k}
    (hA : Whole q u A) (hB : Whole q u B) :
    Whole q u (A \ B) := by
  intro t ht
  obtain ⟨hta, htb⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨n, htn, hn⟩ := hA t hta
  refine ⟨n, htn, ?_⟩
  intro s hs
  refine Finset.mem_sdiff.mpr ⟨hn hs, ?_⟩
  intro hsb
  obtain ⟨m, hsm, hm⟩ := hB s hsb
  have he : n.val = m.val :=
    add_left_cancel ((layer_of_mem_corner hs).symm.trans (layer_of_mem_corner hsm))
  apply htb
  apply hm
  rw [← he]
  exact htn

private theorem parity_whole_diff {u : Site k} {A B : Sites k}
    (hA : Whole q u A) (hB : Whole q u B) :
    Whole q u (parityDiff A B) := by
  intro t ht
  unfold parityDiff at ht
  rcases Finset.mem_union.mp ht with ht | ht
  · obtain ⟨n, htn, hn⟩ := parity_whole_sdiff hA hB t ht
    refine ⟨n, htn, ?_⟩
    intro s hs
    exact Finset.mem_union.mpr (Or.inl (hn hs))
  · obtain ⟨n, htn, hn⟩ := parity_whole_sdiff hB hA t ht
    refine ⟨n, htn, ?_⟩
    intro s hs
    exact Finset.mem_union.mpr (Or.inr (hn hs))

private theorem parity_concurrent_unique {b : Lines k} {u v : Site k}
    (hk : 3 ≤ k) (hu : Concurrent b u) (hv : Concurrent b v) :
    u = v := by
  funext a
  obtain ⟨i, j, hai, _, _⟩ := two_other_indices hk a
  have he : axialKey i u = axialKey i v :=
    ((axialKey_eq_iff i u (b i)).mpr (hu i)).trans
      ((axialKey_eq_iff i v (b i)).mpr (hv i)).symm
  have hf := congrArg (fun z : Fin k × Site k => z.2 a) he
  simpa [axialKey, hai] using hf

private theorem parity_corner_onLines {b : Lines k} {u t : Site k} {n : ℤ}
    (hu : Concurrent b u) (ht : t ∈ corner u n) :
    OnLines b t := by
  unfold corner at ht
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
  refine ⟨i, ?_⟩
  apply (axialKey_eq_iff i t (b i)).mp
  rw [← hi, axialKey_vertex]
  exact (axialKey_eq_iff i u (b i)).mpr (hu i)

theorem parity_moment {μ : Law k} {b : Lines k}
    (hm : LineMoments q μ b) (hk : 3 ≤ k) (hq : k ≤ q) {u : Site k} (hu : Concurrent b u)
    {A : Sites k} (hA : ∀ t ∈ A, OnLines b t) (hp : ¬ Whole q u A)
    (J : Finset (Steps q)) :
    (∫ y, X A y * ∏ n ∈ J, parities q u y n ∂μ) = 0 := by
  let B : Sites k := J.biUnion fun n => corner u n.val
  let D : Sites k := parityDiff A B
  have hB : Whole q u B := by
    intro t ht
    obtain ⟨n, hn, htn⟩ := Finset.mem_biUnion.mp ht
    refine ⟨n, htn, ?_⟩
    intro s hs
    exact Finset.mem_biUnion.mpr ⟨n, hn, hs⟩
  have hD : ¬ Whole q u D := by
    intro hd
    have hw : Whole q u (parityDiff (parityDiff A B) B) :=
      parity_whole_diff hd hB
    rw [parityDiff_cancel] at hw
    exact hp hw
  have hne : D.Nonempty := by
    by_contra h
    apply hD
    intro t ht
    exact (h ⟨t, ht⟩).elim
  have hl : ∀ t ∈ D, OnLines b t := by
    intro t ht
    change t ∈ (A \ B) ∪ (B \ A) at ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hA t (Finset.mem_sdiff.mp ht).1
    · obtain ⟨n, htn, _⟩ := hB t (Finset.mem_sdiff.mp ht).1
      exact parity_corner_onLines hu htn
  have hprod (y : Field k) :
      X A y * ∏ n ∈ J, parities q u y n = X D y := by
    rw [parity_prod]
    exact parity_X_mul A B y
  simp_rw [hprod]
  by_contra h
  obtain ⟨v, hv, hw⟩ := hm D hne hl h
  have he : u = v := parity_concurrent_unique hk hu hv
  rw [← he] at hw
  exact hD hw

end StationaryWords.Fields
