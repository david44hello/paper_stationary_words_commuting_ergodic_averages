-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FaceData
public import StationaryWords.Words

noncomputable section
namespace StationaryWords.Words.Grids

open Set MeasureTheory Filter Topology

namespace FaceTests

variable {k m : ℕ} {R : ℝ} {P : Set Seq}

/-- Compactness bounds evaluation at zero. Forward shifts transfer this one
bound to every coordinate used in the positive-prefix averages. -/
private theorem multiplier_bound (hp : MultiplierWW k m R P) :
    ∃ B : ℝ, 0 < B ∧ ∀ c ∈ P, ∀ n : ℕ, ‖c n‖ ≤ B := by
  have he : Continuous (fun c : Seq => c 0) := continuous_apply 0
  obtain ⟨b, hb⟩ := hp.1.exists_bound_of_continuousOn he.continuousOn
  refine ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro c hc n
  have hs : shift n c ∈ P := by
    induction n with
    | zero =>
      have hz : shift 0 c = c := by funext j; simp [shift]
      rwa [Nat.cast_zero, hz]
    | succ n ih =>
      have step : shift (n.succ : ℤ) c = shift 1 (shift n c) := by
        funext j
        simp only [shift, Nat.cast_succ, add_assoc]
      rw [step]
      exact hp.2.1.subset ⟨_, ih, rfl⟩
  simpa only [shift, add_zero] using (hb _ hs).trans (le_max_left b 1)

private def averages (x : Face k m R) (c : Seq) (g : C(Face k m R, ℂ)) :=
  avg (fun n => c n * g (together n x))

/-- The bound is independent of the length, the face point and the multiplier. -/
private theorem averages_dist (x : Face k m R) {c : Seq} {B : ℝ} (hB : 0 < B)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ B) (f g : C(Face k m R, ℂ)) (N : ℕ) :
    dist (averages x c f N) (averages x c g N) ≤ B * dist f g := by
  by_cases hN : N = 0
  · simpa [averages, avg, hN] using mul_nonneg hB.le (dist_nonneg (x := f) (y := g))
  rw [dist_eq_norm, dist_eq_norm, averages, averages, avg, avg, ← sub_div,
    ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by positivity : (0 : ℝ) < N)]
  refine (norm_sum_le_of_le _ (n := fun _ => B * ‖f - g‖) ?_).trans ?_
  · intro n _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (hc n) ((f - g).norm_coe_le_norm (together n x)) (norm_nonneg _) hB.le
  · simp [Nat.card_Icc, mul_comm]

/-- Approximate the same test at both ends of the Cauchy estimate. -/
private theorem converges_of_dense {D : Set C(Face k m R, ℂ)} (hd : Dense D)
    (x : Face k m R) {c : Seq} {B : ℝ} (hB : 0 < B) (hc : ∀ n : ℕ, ‖c n‖ ≤ B)
    (hD : ∀ g ∈ D, Converges (fun n => c n * g (together n x))) (f : C(Face k m R, ℂ)) :
    Converges (fun n => c n * f (together n x)) := by
  change ∃ z, Tendsto (averages x c f) atTop (𝓝 z)
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp (hd f) (ε / 3 / B) (by positivity)
  have close : B * dist f g < ε / 3 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp hfg
  obtain ⟨z, hz⟩ := hD g hg
  have hC : CauchySeq (averages x c g) := hz.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hC (ε / 3) (by positivity)
  refine ⟨N, fun j hj l hl => ?_⟩
  have hj' := (averages_dist x hB hc f g j).trans_lt close
  have hl' := (averages_dist x hB hc f g l).trans_lt close
  rw [dist_comm] at hl'
  refine (dist_triangle4 _ (averages x c g j) (averages x c g l) _).trans_lt ?_
  linarith only [hj', hN j hj l hl, hl']

end FaceTests

open FaceTests in
/-- A single conull set works for every continuous face test and every multiplier. -/
public theorem all_tests {k m : ℕ} {R : ℝ} {P : Set Seq} (hp : MultiplierWW k m R P)
    {η : Measure (Face k m R)} (hη : Stationary (together 1) η) :
    ∀ᵐ x ∂η, AllTests P x := by
  obtain ⟨B, hB, hb⟩ := multiplier_bound hp
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense C(Face k m R, ℂ)
  let : Countable D := hD.to_subtype
  have hall := ae_all_iff.mpr (fun g : D => hp.2.2 η hη g.val)
  filter_upwards [hall] with x hx
  intro f c hc
  exact converges_of_dense hd x hB (hb c hc) (fun g hg => hx ⟨g, hg⟩ c hc) f

end StationaryWords.Words.Grids
