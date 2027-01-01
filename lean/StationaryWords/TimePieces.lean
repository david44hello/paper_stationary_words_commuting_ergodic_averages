-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TimeUpperStamp
public import StationaryWords.ListPartner
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical unitInterval
namespace Lists

variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {R : Y → Y} {d : ℕ} {a : Word} {y : Y} {z : Fin d → Word} {φ : ℕ → ℕ}

def stepped (θ : Fin d → ProbabilityMeasure (Word × Y)) (f : C(I × Word × Y,ℝ)) : ℝ :=
  ∑ i : Fin d, ∫ t in Ioc (stamp i.val d) (stamp (i.val+1) d),
    ∫ p, f (t,p) ∂(θ i : Measure (Word × Y))

def timed (R : Y → Y) (a : Word) (y : Y) (N : ℕ) (f : C(I × Word × Y,ℝ)) : ℝ :=
  (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (stamp n N,S^[n] a,R^[n] y)

private def mixed (hd : 0 < d) (R : Y → Y) (z : Fin d → Word) (y : Y)
    (N : ℕ) (f : C(I × Word × Y,ℝ)) : ℝ :=
  (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (stamp n N,S^[n] (z (pieceIndex hd N n)),R^[n] y)

private theorem mixed_tendsto (hd : 0 < d) {θ : Fin d → ProbabilityMeasure (Word × Y)}
    (hθ : ∀ i, Tendsto (orbit (joint R) (z i,y)) atTop (𝓝 (θ i)))
    (f : C(I × Word × Y,ℝ)) :
    Tendsto (fun N => mixed hd R z y N f) atTop (𝓝 (stepped θ f)) := by
  have ht := tendsto_finsetSum Finset.univ
    (fun i _ => stamp_orbit_piece (hθ i) f hd i)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  let F (i : Fin d) (n : ℕ) := f (stamp n N,S^[n] (z i),R^[n] y)
  rw [mixed,sum_at_pieces hd F (piece_indices hd hn), Finset.mul_sum]
  simp only [joint,Prod.map_iterate,Prod.map_apply,F]

private theorem timed_bound (hd : 0 < d) (R : Y → Y) (y : Y) (f : C(I × Word × Y,ℝ))
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ N : ℕ, 0 < N →
      |timed R a y N f - mixed hd R z y N f| ≤
        ε + (2*‖f‖) * ((badWindow hd a z L N).card / (N:ℝ)) := by
  let g : C(Word × (I × Y),ℝ) := ⟨fun q => f (q.2.1,q.1,q.2.2), by fun_prop⟩
  obtain ⟨L, hL⟩ := piece_local g he
  refine ⟨L, fun N hn => ?_⟩
  let u (x : Word) (n : ℕ) := f (stamp n N,S^[n] x,R^[n] y)
  change |avg (u a) N - avg (fun n => u (z (pieceIndex hd N n)) n) N| ≤ _
  refine avg_bound hn he.le (by positivity) _ ?_ ?_
  · intro n
    unfold u
    rw [← Real.norm_eq_abs, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  intro n hn' hgood
  refine (hL (S^[n] a) (S^[n] (z (pieceIndex hd N n))) (stamp n N,R^[n] y) ?_).le
  intro r hr
  rw [shift_at,shift_at]
  by_contra h
  exact hgood (Finset.mem_biUnion.mpr ⟨r,Finset.mem_Icc.mpr (abs_le.mp hr),
    Finset.mem_filter.mpr ⟨hn',h⟩⟩)

theorem realize_steps (hd : 0 < d) {θ : Fin d → ProbabilityMeasure (Word × Y)}
    (hθ : ∀ i, Tendsto (orbit (joint R) (z i,y)) atTop (𝓝 (θ i)))
    (hφ : Tendsto φ atTop atTop)
    (h : Tendsto (fun j => pieceError hd a z (φ j)) atTop (𝓝 0))
    (f : C(I × Word × Y,ℝ)) :
    Tendsto (fun j => timed R a y (φ j) f) atTop (𝓝 (stepped θ f)) := by
  have hm := (mixed_tendsto hd hθ f).comp hφ
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨L, hL⟩ := timed_bound (a := a) (z := z) hd R y f hp
  have hb := (tendsto_const_nhds (x := 2*‖f‖)).mul (badWindow_small hd L hφ h)
  rw [mul_zero] at hb
  filter_upwards [hφ.eventually (eventually_gt_atTop 0), hb.eventually (gt_mem_nhds hp),
    Metric.tendsto_nhds.mp hm _ hp] with j hn hsmall hclose
  simp only [Function.comp_apply, Real.dist_eq] at hclose ⊢
  refine (abs_sub_le _ (mixed hd R z y (φ j) f) _).trans_lt ?_
  linarith only [hL (φ j) hn, hsmall, hclose]

end Lists

end StationaryWords.Shift
