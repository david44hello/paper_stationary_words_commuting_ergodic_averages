-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.OddWalsh
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private lemma abs_sign_eq_one (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

private lemma measurable_sign : Measurable sign :=
  measurable_of_countable sign

private lemma walsh_flip (E : Finset ℤ) (D : Word) :
    walsh E (fun j => !(D j)) = (-1 : ℝ) ^ E.card * walsh E D := by
  unfold walsh
  simp only [sign_not]
  rw [Finset.prod_neg]

private lemma abs_walsh_eq_one (E : Finset ℤ) (D : Word) :
    |walsh E D| = 1 := by
  unfold walsh
  rw [Finset.abs_prod]
  simp [abs_sign_eq_one]

private lemma measurable_walsh (E : Finset ℤ) : Measurable (walsh E) := by
  unfold walsh
  apply Finset.measurable_prod
  intro j _
  exact measurable_sign.comp (measurable_pi_apply j)

private lemma measurable_approx
    {F : State → Bool} (hF : Measurable F)
    {d : ℕ} {E : Fin d → Finset ℤ} {a : Fin d → Base → ℝ}
    (ha : ∀ i, Measurable (a i) ∧ ∃ C : ℝ, ∀ x, |a i x| ≤ C) :
    Measurable (fun p : State => |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2|) := by
  apply Measurable.abs
  apply Measurable.sub (measurable_sign.comp hF)
  apply Finset.measurable_sum
  intro i _
  exact ((ha i).1.comp measurable_fst).mul ((measurable_walsh (E i)).comp measurable_snd)

private lemma integrable_approx {μ : Measure State} [IsProbabilityMeasure μ]
    {F : State → Bool} (hF : Measurable F)
    {d : ℕ} {E : Fin d → Finset ℤ} {a : Fin d → Base → ℝ}
    (ha : ∀ i, Measurable (a i) ∧ ∃ C : ℝ, ∀ x, |a i x| ≤ C) :
    Integrable (fun p : State => |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2|) μ := by
  have h_meas : AEStronglyMeasurable
      (fun p : State => |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2|) μ :=
    (measurable_approx hF ha).aestronglyMeasurable
  choose C hC using fun i => (ha i).2
  refine Integrable.of_bound h_meas (1 + ∑ i : Fin d, |C i|) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  calc |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2|
      ≤ |sign (F p)| + |∑ i, a i p.1 * walsh (E i) p.2| := abs_sub _ _
    _ ≤ 1 + ∑ i, |a i p.1 * walsh (E i) p.2| := by
        rw [abs_sign_eq_one]
        exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) 1
    _ = 1 + ∑ i, |a i p.1| := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_walsh_eq_one, mul_one]
    _ ≤ 1 + ∑ i, |C i| := by
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro i _
        exact (hC i p.1).trans (le_abs_self _)

private lemma integral_comp_measurePreserving {μ : Measure State} {f : State → State}
    (hf : MeasurePreserving f μ μ) {g : State → ℝ} (hg : Measurable g) :
    ∫ p, g (f p) ∂μ = ∫ p, g p ∂μ := by
  have hmap : μ.map f = μ := hf.map_eq
  calc ∫ p, g (f p) ∂μ
      = ∫ y, g y ∂(μ.map f) := (integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂μ := by rw [hmap]

theorem odd_projection {σ : Measure Residues} {b : Schedule} {F : State → Bool}
    (h : WalshApprox) (hf : OddSign (law b σ) F)
    (hflip : MeasurePreserving flip (law b σ) (law b σ))
    (ρ : Measure Base) [IsProbabilityMeasure ρ] (he : law b σ = ρ.prod (Walks.fair ℤ)) :
    Expanded b σ F := by
  intro ε hε
  obtain ⟨d, E, a, ha, h_int⟩ := h ρ F hf.1 ε hε
  let E' : Fin d → Finset ℤ := fun i => if (E i).Nonempty then E i else {0}
  let a' : Fin d → Base → ℝ := fun i x =>
    if (E i).Nonempty then ((1 - (-1 : ℝ) ^ (E i).card) / 2) * a i x else 0
  have ha' : ∀ i, Measurable (a' i) ∧ ∃ C : ℝ, ∀ x, |a' i x| ≤ C := by
    intro i
    dsimp [a']
    split_ifs with hi
    · obtain ⟨hmeas, C, hC⟩ := ha i
      refine ⟨hmeas.const_mul _, |((1 - (-1 : ℝ) ^ (E i).card) / 2)| * |C|, fun x => ?_⟩
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hC x).trans (le_abs_self C)) (abs_nonneg _)
    · exact ⟨measurable_const, 0, fun _ => by simp⟩
  refine ⟨d, E', a', ?_, ha', ?_⟩
  · intro i
    dsimp [E']
    split_ifs with hi
    · exact hi
    · exact Finset.singleton_nonempty 0
  · haveI : IsProbabilityMeasure (law b σ) := by
      rw [he]
      infer_instance
    let g : State → ℝ := fun p => |sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2|
    let g' : State → ℝ := fun p => |sign (F p) - ∑ i, a' i p.1 * walsh (E' i) p.2|
    have h_sum_eq : ∀ p : State,
        ∑ i, a' i p.1 * walsh (E' i) p.2 =
          ((∑ i, a i p.1 * walsh (E i) p.2) - (∑ i, a i (flip p).1 * walsh (E i) (flip p).2)) / 2 := by
      intro p
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [a', E', flip]
      split_ifs with hi
      · rw [walsh_flip]
        ring
      · have hE0 : E i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
        rw [hE0]
        simp [walsh]
    have h_ae : ∀ᵐ p ∂(law b σ), g' p ≤ (g p + g (flip p)) / 2 := by
      filter_upwards [hf.2] with p hp
      dsimp [g', g]
      rw [h_sum_eq p]
      have hsign : sign (F (flip p)) = -sign (F p) := by
        rw [hp, sign_not]
      have h_id : sign (F p) - ((∑ i, a i p.1 * walsh (E i) p.2) - (∑ i, a i (flip p).1 * walsh (E i) (flip p).2)) / 2 =
          ((sign (F p) - ∑ i, a i p.1 * walsh (E i) p.2) - (sign (F (flip p)) - ∑ i, a i (flip p).1 * walsh (E i) (flip p).2)) / 2 := by
        rw [hsign]
        ring
      rw [h_id, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
    have hmeas_g : Measurable g := measurable_approx hf.1 ha
    have hint_g : Integrable g (law b σ) := integrable_approx hf.1 ha
    have hint_gflip : Integrable (fun p => g (flip p)) (law b σ) :=
      hflip.integrable_comp_of_integrable hint_g
    have hint_g' : Integrable g' (law b σ) := integrable_approx hf.1 ha'
    have h_le : ∫ p, g' p ∂(law b σ) ≤ ∫ p, (g p + g (flip p)) / 2 ∂(law b σ) :=
      integral_mono_ae hint_g' ((hint_g.add hint_gflip).div_const 2) h_ae
    have h_eq_int : ∫ p, (g p + g (flip p)) / 2 ∂(law b σ) = ∫ p, g p ∂(law b σ) := by
      rw [integral_div, integral_add hint_g hint_gflip]
      have h_pres : ∫ p, g (flip p) ∂(law b σ) = ∫ p, g p ∂(law b σ) :=
        integral_comp_measurePreserving hflip hmeas_g
      rw [h_pres]
      ring
    calc ∫ p, g' p ∂(law b σ)
        ≤ ∫ p, (g p + g (flip p)) / 2 ∂(law b σ) := h_le
      _ = ∫ p, g p ∂(law b σ) := h_eq_int
      _ = ∫ p, g p ∂(ρ.prod (Walks.fair ℤ)) := by rw [he]
      _ < ε := h_int

end StationaryWords.Shift
