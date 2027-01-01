-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ScenerySmall
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology

/-- A single time works simultaneously for the entire finite set. -/
theorem scenery_escape {μ : WalkLaw} (hp : CriticalPath 2 μ) (D : Finset ℤ) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, μ.real {c | position c n ∈ D} < δ := by
  have := hp.1
  let E (a : ℤ) (n : ℕ) := {c : Increments ℤ | position c n = a}
  have ht (a : ℤ) : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ *
      ∑ n ∈ Finset.range N, μ.real (E a n)) atTop (𝓝 0) :=
    average_collisions hp (w := fun _ => a) measurable_const
  have h := tendsto_finsetSum D (fun a _ => ht a)
  simp only [Finset.sum_const_zero, ← Finset.mul_sum] at h
  obtain ⟨N,hN,he⟩ := ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hd))).exists
  rw [Finset.sum_comm, ← div_eq_inv_mul, div_lt_iff₀ (by positivity)] at he
  by_contra! ha
  apply he.not_ge
  calc
    _ = ∑ _n ∈ Finset.range N, δ := by simp [mul_comm]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun n _ => (ha n).trans ?_
      have hs : {c : Increments ℤ | position c n ∈ D} ⊆ ⋃ a ∈ D, E a n :=
        fun c hc => mem_iUnion₂.mpr ⟨position c n, hc, rfl⟩
      exact (measureReal_mono hs (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)

end StationaryWords.Walks.Scenery
