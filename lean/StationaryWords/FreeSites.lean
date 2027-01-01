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

private theorem free_mem_pattern_iff (A : Sites k) (y w : Field k) :
    y ∈ pattern A w ↔ ∀ t ∈ A, y t = w t := by
  rfl

private theorem free_agree_X (A : Sites k) (y w : Field k)
    (h : ∀ t ∈ A, y t = w t) : X A y = X A w := by
  unfold X
  exact Finset.prod_congr rfl fun t ht => congrArg sign (h t ht)

private theorem free_sign_injective : Function.Injective sign := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · norm_num [sign] at hab
  · norm_num [sign] at hab
  · rfl

private theorem free_recover (A : Sites k) (a : Site k) (ha : a ∈ A)
    (y w : Field k) (h : ∀ t ∈ A.erase a, y t = w t)
    (he : X A y = X A w) : y a = w a := by
  have hfac (z : Field k) : sign (z a) * X (A.erase a) z = X A z := by
    unfold X
    exact Finset.mul_prod_erase A (fun t => sign (z t)) ha
  have hne : X (A.erase a) w ≠ 0 := by
    intro hz
    have hs := X_sq (A.erase a) w
    rw [hz] at hs
    norm_num at hs
  rw [← hfac y, ← hfac w, free_agree_X (A.erase a) y w h] at he
  exact free_sign_injective (mul_right_cancel₀ hne he)

private theorem free_corner_onLines {b : Lines k} {u t : Site k}
    (hu : Concurrent b u) {n : ℤ} (ht : t ∈ corner u n) :
    OnLines b t := by
  unfold corner at ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨i, (axialKey_eq_iff i (vertex u n i) (b i)).mp ?_⟩
  exact (axialKey_vertex u i n).trans ((axialKey_eq_iff i u (b i)).mpr (hu i))

theorem choose_free_sites (hk : 3 ≤ k) (hq : k ≤ q) (b : Lines k)
    (u : Site k) (hu : Concurrent b u) (J : Finset (Steps q)) (F : Sites k)
    (hf : ∀ t ∈ F, OnLines b t ∧ residual q u t) :
    ∃ G : Sites k, G.card = (k-1)*J.card + F.card ∧ (∀ t ∈ G, OnLines b t) ∧
      (∀ A : Sites k, A ⊆ G → A.Nonempty → ¬ Whole q u A) ∧
      ∀ w y : Field k, y ∈ pattern ((J.biUnion fun n => corner u n.val) ∪ F) w ↔
        y ∈ pattern G w ∧ ∀ n ∈ J, parities q u y n = parities q u w n := by
  let i : Fin k := ⟨0, by omega⟩
  let p : Steps q → Site k := fun n => vertex u n.val i
  let D : Steps q → Sites k := fun n => (corner u n.val).erase (p n)
  let U : Sites k := J.biUnion D
  have hp (n : Steps q) : p n ∈ corner u n.val := by
    unfold corner
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hD (n : Steps q) : D n ⊆ corner u n.val := by
    exact Finset.erase_subset _ _
  have hdis (n m : Steps q) (hne : n ≠ m) :
      Disjoint (corner u n.val) (corner u m.val) := by
    exact disjoint_corners u (fun he => hne (Subtype.ext he))
  have hpair : (↑J : Set (Steps q)).PairwiseDisjoint D := by
    intro n _ m _ hnm
    exact Disjoint.mono (hD n) (hD m) (hdis n m hnm)
  have hcard (n : Steps q) : (D n).card = k - 1 := by
    dsimp only [D]
    rw [Finset.card_erase_of_mem (hp n),
      corner_card u (allowed_ne_zero (le_trans hk hq) n.property)]
  have hUcard : U.card = (k - 1) * J.card := by
    calc
      U.card = ∑ n ∈ J, (D n).card := Finset.card_biUnion hpair
      _ = ∑ _n ∈ J, (k - 1) := Finset.sum_congr rfl fun n _ => hcard n
      _ = (k - 1) * J.card := by simp [Nat.mul_comm]
  have hUF : Disjoint U F := by
    apply Finset.disjoint_left.mpr
    intro t ht htF
    obtain ⟨n, _, htn⟩ := Finset.mem_biUnion.mp ht
    exact (hf t htF).2 n (hD n htn)
  have hpout (n : Steps q) : p n ∉ U ∪ F := by
    intro h
    rcases Finset.mem_union.mp h with hU | hF
    · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hU
      by_cases he : n = m
      · subst m
        exact (Finset.mem_erase.mp hm).1 rfl
      · exact Finset.disjoint_left.mp (hdis n m he) (hp n) (hD m hm)
    · exact (hf _ hF).2 n (hp n)
  refine ⟨U ∪ F, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hUF, hUcard]
  · intro t ht
    rcases Finset.mem_union.mp ht with hU | hF
    · obtain ⟨n, _, htn⟩ := Finset.mem_biUnion.mp hU
      exact free_corner_onLines hu (hD n htn)
    · exact (hf t hF).1
  · intro A hAG hA hw
    obtain ⟨t, ht⟩ := hA
    obtain ⟨n, _, hs⟩ := hw t ht
    exact hpout n (hAG (hs (hp n)))
  · intro w y
    rw [free_mem_pattern_iff, free_mem_pattern_iff]
    constructor
    · intro h
      constructor
      · intro t ht
        apply h t
        rcases Finset.mem_union.mp ht with hU | hF
        · obtain ⟨n, hn, htn⟩ := Finset.mem_biUnion.mp hU
          exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_biUnion.mpr ⟨n, hn, hD n htn⟩))
        · exact Finset.mem_union.mpr (Or.inr hF)
      · intro n hn
        change X (corner u n.val) y = X (corner u n.val) w
        apply free_agree_X
        intro t ht
        exact h t (Finset.mem_union.mpr
          (Or.inl (Finset.mem_biUnion.mpr ⟨n, hn, ht⟩)))
    · rintro ⟨hG, hpar⟩ t ht
      rcases Finset.mem_union.mp ht with hJ | hF
      · obtain ⟨n, hn, htn⟩ := Finset.mem_biUnion.mp hJ
        have hagree : ∀ s ∈ D n, y s = w s := by
          intro s hs
          exact hG s (Finset.mem_union.mpr
            (Or.inl (Finset.mem_biUnion.mpr ⟨n, hn, hs⟩)))
        by_cases he : t = p n
        · rw [he]
          exact free_recover (corner u n.val) (p n) (hp n) y w hagree (hpar n hn)
        · exact hagree t (Finset.mem_erase.mpr ⟨he, htn⟩)
      · exact hG t (Finset.mem_union.mpr (Or.inr hF))

end StationaryWords.Fields
