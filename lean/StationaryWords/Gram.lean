-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Geometry
public import StationaryWords.FairMoment
public import StationaryWords.Orthogonal
public import StationaryWords.Gap
public import StationaryWords.BoundRows
public import StationaryWords.Energy
public import StationaryWords.Schur
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

/-- Allowed corners have a uniform gap off the diagonal. The set of doubled
sites has exactly 2k sites and admits no allowed common-start decomposition. -/
theorem allowed_gap {q : ℕ} {μ : Law k} (hk : 3 ≤ k) (hq : k ≤ q)
    (hm : MomentField q μ) {n m : ℤ} (hn : Allowed q n) (hp : Allowed q m)
    (hne : n ≠ m) : |gamma μ n m| ≤ 1 - 1 / (2 * (k : ℝ)) := by
  have : IsProbabilityMeasure μ := hm.1.1
  let E : Sites k := corner 0 n ∪ corner 0 m
  have hE : CornerPair q 0 n m E := ⟨hn, hp, hne, rfl⟩
  obtain ⟨hc, hnot⟩ := doubled_union_geometry hk hq hE
  have hf : FairOn μ (E.image fun t => t + t) := by
    by_contra h
    exact hnot (hm.2.2 _ hc h)
  have hi := integral_X_of_fair (Finset.card_pos.mp (by rw [hc]; omega)) hf
  simp only [X, Finset.prod_image (double_injective k).injOn] at hi
  exact gap_from_doubling hk hq hm hn hp hne hi

/-- Theorem 3.1 including the complex coefficient bounds. -/
theorem cornergram : claimCornergram := by
  intro k q hk hq μ hm
  have : IsProbabilityMeasure μ := hm.1.1
  have hb := gramBlocks_of_sparse hk hq hm (gram_sparse hm fun _ => integral_X_of_fair)
  have hg := fun (n m : ℤ) (hn : Allowed q n) (hp : Allowed q m) (hne : n ≠ m) =>
    allowed_gap hk hq hm hn hp hne
  refine ⟨hb, hg, ?_⟩
  intro S a hs
  have h := gram_schur S a _ (fun A _ => gram_diag A)
    (gram_row_bound hk hb hg S hs)
  rw [← gram_energy S a] at h
  dsimp only
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

end StationaryWords.Fields
