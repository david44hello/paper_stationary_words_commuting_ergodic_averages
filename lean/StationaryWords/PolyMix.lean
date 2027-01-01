-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
public import StationaryWords.PolyBlock
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Poly
open Filter MeasureTheory Topology Finset
open scoped BigOperators

variable {ν : Law} {f : Word → ℝ}

def pair (f : Word → ℝ) (j k : ℕ) (x : Word) : ℝ :=
  f (S^[j] x) * f (S^[k] x)

lemma pair_cont (hf : Continuous f) (j k : ℕ) : Continuous (pair f j k) :=
  (hf.comp (continuous_S.iterate j)).mul (hf.comp (continuous_S.iterate k))

def moment (ν : Law) (f : Word → ℝ) (j k : ℕ) : ℝ :=
  ∫ x, pair f j k x ∂(ν : Measure Word)

def tensor (f : Word → ℝ) (p : Word × Word) : ℝ := f p.1 * f p.2

lemma tensor_cont (hf : Continuous f) : Continuous (tensor f) :=
  (hf.comp continuous_fst).mul (hf.comp continuous_snd)

lemma tensor_integral (ν : Law) (f : Word → ℝ) :
    (∫ p, tensor f p ∂(ν : Measure Word).prod ν) =
      (∫ x, f x ∂(ν : Measure Word)) ^ 2 := by
  rw [sq]
  exact integral_prod_mul f f

def moving (f : Word → ℝ) (H : ℕ) (p : Word × Word) : ℝ :=
  𝔼 j ∈ range H, tensor f (square^[j] p)

lemma moving_eq (f : Word → ℝ) (H : ℕ) (p : Word × Word) :
    moving f H p = birkhoffAverage ℝ square (tensor f) H p := by
  rw [moving, expect_eq_sum_div_card, card_range, birkhoffAverage, smul_eq_mul,
    ← div_eq_inv_mul]
  rfl

lemma avg_cont {X : Type} [TopologicalSpace X] (s : Finset ℕ) {g : ℕ → X → ℝ}
    (hg : ∀ j, Continuous (g j)) : Continuous (fun x => 𝔼 j ∈ s, g j x) := by
  simp only [expect_eq_sum_div_card]
  exact (continuous_finsetSum s fun j _ => hg j).div_const _

lemma integral_avg {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (s : Finset ℕ) {g : ℕ → X → ℝ} (hg : ∀ j, Continuous (g j)) :
    (∫ x, 𝔼 j ∈ s, g j x ∂μ) = 𝔼 j ∈ s, ∫ x, g j x ∂μ := by
  simp only [expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun j _ =>
    (hg j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

lemma moving_sq (f : Word → ℝ) (H : ℕ) (p : Word × Word) :
    moving f H p ^ 2 = 𝔼 j ∈ range H, 𝔼 k ∈ range H, tensor (pair f j k) p := by
  rw [sq, moving, expect_mul]
  refine expect_congr rfl fun j _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun k _ => ?_
  rcases p with ⟨x,y⟩
  simp only [tensor, pair, square, Prod.map_iterate, Prod.map_apply]
  ring

/-- Expanding the square on the product system and integrating separates the two
coordinates. The diagonal terms are included in the double average. -/
lemma moment_energy (ν : Law) (hf : Continuous f) (H : ℕ) :
    (∫ p, moving f H p ^ 2 ∂(ν : Measure Word).prod ν) =
      𝔼 j ∈ range H, 𝔼 k ∈ range H, moment ν f j k ^ 2 := by
  simp_rw [moving_sq]
  rw [integral_avg _ _ (g := fun j p => 𝔼 k ∈ range H, tensor (pair f j k) p)
    (fun j => avg_cont _ fun k => tensor_cont (pair_cont hf j k))]
  refine expect_congr rfl fun j _ => ?_
  rw [integral_avg _ _ (g := fun k => tensor (pair f j k))
    (fun k => tensor_cont (pair_cont hf j k))]
  exact expect_congr rfl fun k _ => tensor_integral ν (pair f j k)

/-- Square ergodicity makes the mean square of the entire correlation matrix small. -/
theorem moment_limit (hw : WeakMixing ν) (hf : Continuous f)
    (h0 : (∫ x, f x ∂(ν : Measure Word)) = 0) :
    Tendsto (fun H => 𝔼 j ∈ range H, 𝔼 k ∈ range H, moment ν f j k ^ 2) atTop (𝓝 0) := by
  let μ := (ν : Measure Word).prod (ν : Measure Word)
  have hB := Ergodic.ae_tendsto_birkhoffAverage hw
    ((tensor_cont hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [tensor_integral, h0, zero_pow (by decide : 2 ≠ 0)] at hB
  obtain ⟨C, hC⟩ := (isCompact_range (tensor_cont hf)).isBounded.exists_norm_le
  have hc (H : ℕ) : Continuous (fun p => (moving f H p)^2) := by
    simp_rw [moving_sq]
    exact avg_cont _ fun j => avg_cont _ fun k => tensor_cont (pair_cont hf j k)
  have hb (H : ℕ) (p : Word × Word) : ‖moving f H p ^ 2‖ ≤ C^2 := by
    by_cases hz : H = 0
    · simp [hz, moving, expect_eq_sum_div_card, sq_nonneg]
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    have ht := nonempty_range_iff.mpr hz
    have h (j : ℕ) : |tensor f (square^[j] p)| ≤ C := hC _ ⟨_, rfl⟩
    exact ⟨le_expect ht (fun j _ => (abs_le.mp (h j)).1),
      expect_le ht (fun j _ => (abs_le.mp (h j)).2)⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun H p => moving f H p ^ 2) (f := fun _ => 0)
    (fun _ => C^2) (fun H => (hc H).aestronglyMeasurable) (integrable_const _)
    (fun H => ae_of_all _ (hb H)) (by
      filter_upwards [hB] with p hp
      simpa only [moving_eq, zero_pow (by decide : 2 ≠ 0)] using hp.pow 2)
  simpa only [μ, integral_zero, moment_energy ν hf] using h

lemma small_block (hw : WeakMixing ν) (hf : Continuous f)
    (h0 : (∫ x, f x ∂(ν : Measure Word)) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset ℕ, t.Nonempty ∧ (𝔼 j ∈ t, 𝔼 k ∈ t, |moment ν f j k|) < δ := by
  obtain ⟨H, hH, h⟩ := ((eventually_gt_atTop 0).and
    ((moment_limit hw hf h0).eventually (gt_mem_nhds (pow_pos hδ 2)))).exists
  have ht := nonempty_range_iff.mpr hH.ne'
  refine ⟨_, ht, ?_⟩
  have hh := avg_sq ht (fun j => 𝔼 k ∈ range H, |moment ν f j k|)
  have hu := hh.trans (expect_le_expect (fun j _ =>
    avg_sq ht (fun k => |moment ν f j k|)))
  simp only [sq_abs] at hu
  nlinarith

end StationaryWords.Shift.Poly
