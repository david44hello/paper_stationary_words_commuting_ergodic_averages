-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FiberPairs

@[expose] public section
noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology Asymptotics

universe u

variable {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ}

/-- Undo the common time origin in the equality of two aligned words. -/
private theorem shift_pair_iff (a b : Word R) (s t : ℤ) :
    shift (-s) a = shift (-t) b ↔ b = shift (t - s) a := by
  constructor
  · intro h
    funext n
    simpa only [shift, neg_add_cancel_left, show -s + (t + n) = t - s + n by abel]
      using (congrFun h (t + n)).symm
  · rintro rfl
    funext n
    simp only [shift, show t - s + (-t + n) = -s + n by abel]

/-- A pair at ordered times has the mass of the match at their lag. -/
private theorem cross_mass_of_le (X : Model k R Y) {C : Set Y} (hC : MeasurableSet C)
    (i : Fin k) {s t : ℕ} (hst : s ≤ t) :
    X.μ.real (cross X C i s t) = X.μ.real (matchesAt X C i (t - s)) := by
  have he : cross X C i s t = (X.T i)^[s] ⁻¹' matchesAt X C i (t - s) := by
    ext y
    simp only [cross, mem_ofPred_eq, mem_preimage, matchesAt, shift_pair_iff,
      ← Function.iterate_add_apply, Nat.sub_add_cancel hst, Nat.cast_sub hst]
  have hT := (X.T i).measurable.iterate (t - s)
  have hm : MeasurableSet (matchesAt X C i (t - s)) :=
    hC.inter ((hC.preimage hT).inter
      (measurableSet_eq_fun (X.measurable_word.comp hT)
        ((measurable_shift ((t - s : ℕ) : ℤ)).comp X.measurable_word)))
  rw [he, ((X.preserves i).iterate s).measureReal_preimage hm.nullMeasurableSet]

/-- Reflect the new column to list each positive lag up to H once. -/
private theorem cross_column (X : Model k R Y) {C : Set Y} (hC : MeasurableSet C)
    (i : Fin k) (H : ℕ) :
    (∑ s ∈ Finset.range H, X.μ.real (cross X C i s H)) = H * matchRate X C i H := by
  let f (d : ℕ) := X.μ.real (matchesAt X C i d)
  calc
    _ = ∑ s ∈ Finset.range H, f (H - s) :=
      Finset.sum_congr rfl fun _ hs => cross_mass_of_le X hC i (Finset.mem_range.mp hs).le
    _ = ∑ d ∈ Finset.Icc 1 H, f d := by
      have hi : Finset.Ico 1 (H + 1) = Finset.Icc 1 H := Finset.Ico_succ_right_eq_Icc 1 H
      rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_reflect f 0 (Nat.le_succ H),
        show H + 1 - H = 1 by omega, Nat.sub_zero, hi]
    _ = _ := by
      by_cases h : H = 0
      · simp [h]
      change _ = (H : ℝ) * ((∑ d ∈ Finset.Icc 1 H, f d) / H)
      field_simp

/-- Group a symmetric square by the larger of its two indices. -/
private theorem sum_square_by_max (a : ℕ → ℕ → ℝ) (ha : ∀ s t, a s t = a t s) (H : ℕ) :
    (∑ s : Fin H, ∑ t : Fin H, a s t) =
      ∑ d ∈ Finset.range H, (a d d + 2 * ∑ s ∈ Finset.range d, a s d) := by
  rw [Fin.sum_univ_eq_sum_range (fun s => ∑ t : Fin H, a s t) H]
  simp_rw [Fin.sum_univ_eq_sum_range (a _) H]
  induction H with
  | zero => simp
  | succ H ih =>
    have hrow : (∑ t ∈ Finset.range H, a H t) = ∑ t ∈ Finset.range H, a t H :=
      Finset.sum_congr rfl fun t _ => ha H t
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, hrow]
    ring

private theorem square_eq_sum (X : Model k R Y) {C : Set Y} (hC : MeasurableSet C)
    (i : Fin k) (H : ℕ) :
    square X C i H =
      (∑ d ∈ Finset.range H, (X.μ.real C + 2 * d * matchRate X C i d)) / (H : ℝ)^2 := by
  have hsymm (s t : ℕ) : cross X C i s t = cross X C i t s := by
    ext y
    simp only [cross, mem_ofPred_eq]
    exact ⟨fun ⟨hs, ht, e⟩ => ⟨ht, hs, e.symm⟩, fun ⟨ht, hs, e⟩ => ⟨hs, ht, e.symm⟩⟩
  unfold square
  rw [sum_square_by_max (fun s t => X.μ.real (cross X C i s t))
    (fun s t => congrArg X.μ.real (hsymm s t))]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have hdiag : X.μ.real (cross X C i d d) = X.μ.real C := by
    have hd : cross X C i d d = (X.T i)^[d] ⁻¹' C := by
      ext y
      simp [cross]
    rw [hd, ((X.preserves i).iterate d).measureReal_preimage hC.nullMeasurableSet]
  rw [hdiag, cross_column X hC i, mul_assoc]

/-- The layer with largest index d has weight 2d + 1. Its mean is
f d + (c - f d) / (2d + 1), so the accumulated error is little-o of H². -/
private theorem square_sum_limit {f : ℕ → ℝ} {p : ℝ} (hf : Tendsto f atTop (𝓝 p)) (c : ℝ) :
    Tendsto (fun H : ℕ =>
      (∑ d ∈ Finset.range H, (c + 2 * d * f d)) / (H : ℝ)^2) atTop (𝓝 p) := by
  let w (d : ℕ) : ℝ := 2 * d + 1
  let a (d : ℕ) : ℝ := c + 2 * d * f d
  have hw (d : ℕ) : 0 < w d := by unfold w; positivity
  have hwTop : Tendsto w atTop atTop := by
    refine tendsto_atTop_mono (f := fun d : ℕ => (d : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro d
    unfold w
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hsum (H : ℕ) : ∑ d ∈ Finset.range H, w d = (H : ℝ)^2 := by
    induction H with
    | zero => simp
    | succ H ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      unfold w
      ring
  have hsumTop : Tendsto (fun H => ∑ d ∈ Finset.range H, w d) atTop atTop := by
    simp_rw [hsum]
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have he : (fun d => a d - p * w d) =o[atTop] w := by
    refine (isLittleO_iff_tendsto (fun d hd => ((hw d).ne' hd).elim)).mpr ?_
    have ht := (hf.sub (tendsto_const_nhds (x := p))).add
      (((tendsto_const_nhds (x := c)).sub hf).div_atTop hwTop)
    rw [sub_self, zero_add] at ht
    refine ht.congr' (Eventually.of_forall fun d => ?_)
    dsimp [a, w]
    field_simp
    ring
  have h := (he.sum_range (fun d => (hw d).le) hsumTop).tendsto_div_nhds_zero
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at h
  apply tendsto_sub_nhds_zero_iff.mp
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  dsimp [a]
  rw [sub_div, mul_div_cancel_right₀ _ (by positivity)]

/-- The squared norm of the normalized fiber counts has the same limit as the match rate. -/
theorem square_limit (X : Model k R Y) {C : Set Y} (hC : MeasurableSet C)
    (i : Fin k) {p : ℝ} (hp : Tendsto (matchRate X C i) atTop (𝓝 p)) :
    Tendsto (square X C i) atTop (𝓝 p) := by
  exact (square_sum_limit hp (X.μ.real C)).congr'
    (Eventually.of_forall fun H => (square_eq_sum X hC i H).symm)

end StationaryWords.Words.Grids
