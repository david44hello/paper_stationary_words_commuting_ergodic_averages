-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SceneryMoment
public import StationaryWords.ScenerySquare
public import StationaryWords.PolyFamily
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology

open StationaryWords.Shift.Poly Finset
open scoped BigOperators ComplexConjugate

theorem square_bound {μ : WalkLaw} (hp : CriticalPath 2 μ) :
    UniformMeanSquare (sceneryLaw μ) := by
  have := hp.1
  exact uniform_square hp.2.1.toMeasurePreserving (small_of_rate hp)
    (fun n k => monomial_bound n [k])

theorem translated_mono (r j : ℕ) (A : List ℕ) (x : Name) :
    mono r A (StationaryWords.Shift.S^[j] x) = mono (j+r) (A.map (j+·)) x := by
  simp only [mono, List.map_map, Function.comp_def,iter_coord,Nat.cast_add]

theorem pair_mono (r : ℕ) (A : List ℕ) (j k : ℕ) :
    pair (mono r A) j k = mono (j+r) (pairs r A j k) := by
  funext x
  rw [pair,translated_mono,translated_mono]
  simp only [mono,pairs,List.map_append,List.map_cons,List.prod_append,List.prod_cons,mul_assoc]

theorem norm_total_le (r : ℕ) (A : List ℕ) (x : Name) (P : Polynomial ℝ) {N : ℕ} (hn : 0 < N) :
    ‖total (mono r A) x P N‖ ≤ 1 := by
  apply (avg_norm_bound _ _).trans
  apply expect_le (nonempty_range_iff.mpr hn.ne')
  intro n _
  rw [term_norm,Real.norm_eq_abs,mono_abs]

theorem block_average {t : Finset ℕ} (ht : t.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hsize : 1 / (t.card:ℝ) < δ) {r : ℕ} {A : List ℕ}
    {P : Polynomial ℝ} {x : Name} {N : ℕ} (hn : 0 < N)
    (h : ∀ j ∈ t, ∀ k ∈ t, j ≠ k →
      ‖total (mono (j+r) (pairs r A j k)) x (diff P j k) N‖ < δ) :
    ‖𝔼 n ∈ range N, 𝔼 j ∈ t, term (mono r A) x P (n+j)‖ ^ 2 ≤ δ + δ := by
  have hb := block_sq_bound (nonempty_range_iff.mpr hn.ne') t (term (mono r A) x P)
  simp only [term_pair,pair_mono] at hb
  refine hb.trans (expect_le ht ?_)
  intro j hj
  calc
    _ ≤ 𝔼 k ∈ t, (δ + if j = k then (1:ℝ) else 0) := by
      apply expect_le_expect
      intro k hk
      change ‖total (mono (j+r) (pairs r A j k)) x (diff P j k) N‖ ≤ _
      by_cases he : j = k
      · rw [ite_eq_left he]
        exact (norm_total_le _ _ _ _ hn).trans (le_add_of_nonneg_left hδ.le)
      rw [ite_eq_right he,add_zero]
      exact (h j hj k hk he).le
    _ = δ + 1 / (t.card:ℝ) := by
      rw [expect_add_distrib,expect_const ht,expect_eq_sum_div_card]
      simp [hj]
    _ ≤ _ := add_le_add le_rfl hsize.le

end StationaryWords.Walks.Scenery
