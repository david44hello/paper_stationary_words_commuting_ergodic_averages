-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
theorem piece_sum {j A M : ℕ} {xs : List Word} {v : Fin M → Bool}
    {δ : ℝ} (ha : 0 < A) (hd : 0 < δ)
    (hp : PieceMatches j A δ xs v) {w : Word} (hw : (fun i : Fin M => w (1+i.val)) = v)
    {d : ℕ} (h : 0 < d) (hdj : d ≤ j) (z : Fin d → Word)
    (hz : ∀ i, readable xs j A M δ (z i)) :
    ∃ B : ℕ, 2^j * A ≤ B ∧ B ≤ M ∧
      pieceError h w z B ≤ 2/2^j + 10*δ + d*(3*δ + 1/2^j) := by
  choose x hx hx' using hz
  obtain ⟨B,hlo,hhi,he⟩ := hp d h hdj x hx
  refine ⟨B,hlo,hhi,?_⟩
  have hb : 0 < B := lt_of_lt_of_le (by positivity : 0 < 2^j*A) hlo
  let E := (Finset.Icc 1 B).filter fun n : ℕ => w n ≠ x (pieceIndex h B n) n
  let D := fun i : Fin d => (Finset.Icc 1 B).filter fun n : ℕ => z i n ≠ x i n
  let S := (Finset.Icc 1 B).filter fun n : ℕ => w n ≠ z (pieceIndex h B n) n
  have hsub : S ⊆ E ∪ Finset.univ.biUnion D := by
    intro n hn
    obtain ⟨hn, hne⟩ := Finset.mem_filter.mp hn
    by_cases hf : w n = x (pieceIndex h B n) n
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hn,fun hk => hne (hf.trans hk.symm)⟩⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hf⟩)
  have hs : S.card ≤ E.card + ∑ i, (D i).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hs' : (S.card : ℝ) ≤ (E.card : ℝ) + ∑ i, ((D i).card : ℝ) := by exact_mod_cast hs
  have hu : (∑ i, ((D i).card : ℝ)) ≤ ∑ _i : Fin d, (3*δ + 1/2^j)*(B:ℝ) :=
    Finset.sum_le_sum (fun i _ => hx' i B hlo hhi)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  apply (div_le_iff₀ (by positivity : 0 < (B:ℝ))).mpr
  refine hs'.trans ((add_le_add (he w hw) hu).trans ?_)
  exact le_of_eq (by ring)

end StationaryWords.Shift
