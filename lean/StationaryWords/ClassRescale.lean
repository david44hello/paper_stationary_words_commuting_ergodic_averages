-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Returns
public import StationaryWords.ClassData
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma exists_pos_unit_rescale {X : Type} [MeasurableSpace X] {f : X → ℂ}
    (hf : BoundedReading f) :
    ∃ (c : ℝ) (f' : X → ℂ), 0 < c ∧ UnitReading f' ∧ ∀ x, f x = (c : ℂ) * f' x := by
  rcases hf with ⟨hm, C, hC⟩
  let c : ℝ := max C 0 + 1
  have hc_pos : 0 < c := by positivity
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  refine ⟨c, fun x => (c : ℂ)⁻¹ * f x, hc_pos, ?_, ?_⟩
  · refine ⟨hm.const_mul _, fun x => ?_⟩
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg (le_of_lt hc_pos)]
    have hx : ‖f x‖ ≤ c := by
      calc ‖f x‖ ≤ C := hC x
        _ ≤ max C 0 := le_max_left C 0
        _ ≤ max C 0 + 1 := le_add_of_nonneg_right zero_le_one
    rw [inv_mul_eq_div, div_le_one hc_pos]
    exact hx
  · intro x
    rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]

private lemma weight_rescale {X : Type} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) (c : Fin k → ℝ) (f' : Fin k → X → ℂ)
    (f : Fin k → X → ℂ) (hf : ∀ i x, f i x = (c i : ℂ) * f' i x)
    (x : X) (n : ℤ) :
    weight T f x n = (∏ i, (c i : ℂ)) * weight T f' x n := by
  simp only [weight, hf, Finset.prod_mul_distrib]

private lemma productAverages_rescale {r s : ℕ} {B : Base} (Y : System r s B)
    (cf : Fin r → ℝ) (f' : Fin r → Y.X.Ω → ℂ) (f : Fin r → Y.X.Ω → ℂ)
    (hcf : ∀ i x, f i x = (cf i : ℂ) * f' i x)
    (cg : Fin s → ℝ) (g' : Fin s → Y.X.Ω → ℂ) (g : Fin s → Y.X.Ω → ℂ)
    (hcg : ∀ j x, g j x = (cg j : ℂ) * g' j x)
    (x : Y.X.Ω) (N : ℕ) :
    productAverages Y f g x N =
      ((∏ i, (cf i : ℂ)) * (∏ j, (cg j : ℂ))) * productAverages Y f' g' x N := by
  unfold productAverages mean
  have hterm : ∀ n : ℕ,
      weight (first Y) f x n * weight (extra Y) g x n =
      ((∏ i, (cf i : ℂ)) * (∏ j, (cg j : ℂ))) *
        (weight (first Y) f' x n * weight (extra Y) g' x n) := by
    intro n
    rw [weight_rescale (first Y) cf f' f hcf x n,
        weight_rescale (extra Y) cg g' g hcg x n]
    ring
  simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]

private lemma converges_const_mul (K : ℂ) {z : ℕ → ℂ} (hz : Converges z) :
    Converges (fun N => K * z N) := by
  rcases hz with ⟨l, hl⟩
  exact ⟨K * l, hl.const_mul K⟩

theorem positive_returns_of_classes (h : claimPositiveClasses)
    (hc : ∀ {s : ℕ} {B : Base} (C : Clocks s B),
      ∃ P : Partitions s B, ∀ b j m n, (P.part b j).r m n ↔ C.site j b m = C.site j b n)
    (hn : ∀ {s : ℕ} {B : Base} (C : Clocks s B) (P : Partitions s B),
      (∀ b j m n, (P.part b j).r m n ↔ C.site j b m = C.site j b n) →
      (∀ᵐ b ∂B.μ, ∀ j, 0 < upperFreq (fun n => C.site j b n = 1)) →
      B.μ (badEvent P) = 0) : claimPositiveReturns := by
  intro r s hr hs hav B Y C f g hf hg hcons hfreq
  rcases hc C with ⟨P, hP⟩
  have hbad : B.μ (badEvent P) = 0 := hn C P hP hfreq
  have hrf : ∀ i, ∃ (c : ℝ) (f' : Y.X.Ω → ℂ), 0 < c ∧ UnitReading f' ∧
      ∀ x, f i x = (c : ℂ) * f' x := fun i => exists_pos_unit_rescale (hf i)
  choose cf f' hcf_pos hf'_unit hcf_eq using hrf
  have hrg : ∀ j, ∃ (c : ℝ) (g' : Y.X.Ω → ℂ), 0 < c ∧ UnitReading g' ∧
      ∀ x, g j x = (c : ℂ) * g' x := fun j => exists_pos_unit_rescale (hg j)
  choose cg g' hcg_pos hg'_unit hcg_eq using hrg
  have hp : ConstantAlongClasses Y P g' := by
    filter_upwards [hcons] with x hx j m n hmn
    have hsite : C.site j (Y.π x) m = C.site j (Y.π x) n := (hP (Y.π x) j m n).mp hmn
    have hgeq : g j (step (extra Y j) m x) = g j (step (extra Y j) n x) := hx j m n hsite
    rw [hcg_eq j, hcg_eq j] at hgeq
    have hcg_ne : (cg j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hcg_pos j))
    exact mul_left_cancel₀ hcg_ne hgeq
  have hfix := fixed_path_averages Y P f' g' hg'_unit hp
  have hpos := h r s hr hs hav B Y P f' hf'_unit
  filter_upwards [hfix, hpos] with x hx_fix hx_pos
  rcases hx_fix with ⟨a, ha⟩
  have hconv_a : Converges (averages (fun n => weight (first Y) f' x n) a) :=
    (hx_pos a).2 hbad
  have hconv' : Converges (productAverages Y f' g' x) := by
    rwa [ha]
  have heq : productAverages Y f g x =
      fun N => ((∏ i, (cf i : ℂ)) * (∏ j, (cg j : ℂ))) * productAverages Y f' g' x N := by
    ext N
    exact productAverages_rescale Y cf f' f hcf_eq cg g' g hcg_eq x N
  rw [heq]
  exact converges_const_mul _ hconv'

end StationaryWords.Returns.Classes
