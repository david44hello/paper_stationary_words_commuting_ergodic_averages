-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FaceData
public import StationaryWords.Words
public import StationaryWords.Rank
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma card_filter_eq {k m : ℕ} (hk : 1 ≤ k) (i : Vertex k m) (ℓ : Fin k) :
    (Finset.univ.filter (fun v : Vertex k m => v ℓ = i ℓ)).card = m ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hbij : ((Finset.univ.filter (fun v : Vertex (k' + 1) m => v ℓ = i ℓ)) : Finset (Vertex (k' + 1) m)).card =
        (Finset.univ : Finset (Fin k' → Fin m)).card := by
      refine Finset.card_bij (fun v _ => fun j => v (ℓ.succAbove j)) ?_ ?_ ?_
      · intro v _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ h
        have h₁ : v₁ ℓ = i ℓ := (Finset.mem_filter.mp hv₁).2
        have h₂ : v₂ ℓ = i ℓ := (Finset.mem_filter.mp hv₂).2
        funext r
        by_cases hr : r = ℓ
        · rw [hr, h₁, h₂]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
          exact congr_fun h j
      · intro w _
        refine ⟨ℓ.insertNth (i ℓ) w, ?_, ?_⟩
        · simp [Finset.mem_filter]
        · funext j
          simp [Fin.insertNth_apply_succAbove]
    rw [hbij]
    simp [Vertex]

private lemma card_filter_ne {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (i : Vertex k m) (ℓ : Fin k) :
    (Finset.univ.filter (fun v : Vertex k m => v ℓ ≠ i ℓ)).card = faceSize k m := by
  let S := Finset.univ.filter (fun v : Vertex k m => v ℓ = i ℓ)
  let T := Finset.univ.filter (fun v : Vertex k m => v ℓ ≠ i ℓ)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    exact h2 h1
  have hunion : S ∪ T = Finset.univ := by
    ext v
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (v ℓ = i ℓ)
  have hcard : S.card + T.card = (Finset.univ : Finset (Vertex k m)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have huniv : (Finset.univ : Finset (Vertex k m)).card = m ^ k := by
    simp [Vertex]
  have hS : S.card = m ^ (k - 1) := card_filter_eq hk i ℓ
  have hpow : m ^ k = m * m ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  change T.card = faceSize k m
  unfold faceSize
  rw [Nat.sub_mul, one_mul, ← hpow]
  omega

theorem lists_faces {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    ∃ a : FaceList k m, ListsFaces a := by
  have hcard : ∀ (i : Vertex k m) (ℓ : Fin k),
      ((Finset.univ.filter (fun v : Vertex k m => v ℓ ≠ i ℓ)).image toLex).card = faceSize k m := by
    intro i ℓ
    rw [Finset.card_image_of_injective _ toLex.injective]
    exact card_filter_ne hk hm i ℓ
  refine ⟨fun i ℓ j => ofLex (((Finset.univ.filter (fun v : Vertex k m => v ℓ ≠ i ℓ)).image toLex).orderEmbOfFin (hcard i ℓ) j), ?_⟩
  intro i ℓ
  let S := (Finset.univ.filter (fun v : Vertex k m => v ℓ ≠ i ℓ)).image toLex
  let e := S.orderEmbOfFin (hcard i ℓ)
  constructor
  · intro j₁ j₂ hj
    simp only [toLex_ofLex]
    exact e.strictMono hj
  · ext v
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨j, rfl⟩
      have hmem : e j ∈ S := Finset.orderEmbOfFin_mem S (hcard i ℓ) j
      rcases Finset.mem_image.mp hmem with ⟨w, hw, hweq⟩
      have hw' : w ℓ ≠ i ℓ := (Finset.mem_filter.mp hw).2
      have hv : ofLex (e j) = w := by rw [← hweq, ofLex_toLex]
      rw [hv]
      exact hw'
    · intro hv
      have hmem : toLex v ∈ S :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
      have hrange : (S : Set (Lex (Vertex k m))) = Set.range e :=
        (Finset.range_orderEmbOfFin S (hcard i ℓ)).symm
      rw [← Finset.mem_coe, hrange] at hmem
      rcases hmem with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [hj, ofLex_toLex]

end StationaryWords.Words.Grids
