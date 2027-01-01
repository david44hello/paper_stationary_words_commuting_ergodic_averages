-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import StationaryWords.MonomialData
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids

open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
open scoped Manifold ContDiff

/-- All translated factors come from the same nilrotation. Change only
the continuous observable on its quotient. -/
theorem basic_monomial {s : ℕ} {b : Seq} (hb : BasicNil s b) (l : Monomial) :
    BasicNil s (monoSeq l b) := by
  obtain ⟨d,G,grp,top,charts,t2,count,lie,hstep,Γ,disc,comp,g,x,F,hF⟩ := hb
  let : IsTopologicalGroup G :=
    topologicalGroup_of_lieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
  let p : G ⧸ Γ → Seq := fun y j => F ((g ^ j) • y)
  have hp : Continuous p := continuous_pi fun j => F.continuous.comp (continuous_const_smul (g ^ j))
  refine ⟨d,G,grp,top,charts,t2,count,lie,hstep,Γ,disc,comp,g,x,
    ⟨monoValue l ∘ p,(continuous_monoValue l).comp hp⟩,?_⟩
  intro n
  change monoValue l (shift n b) = monoValue l (p ↑(g ^ n * x))
  congr 1
  funext j
  change b (n + j) = F ↑(g ^ j * (g ^ n * x))
  rw [hF, add_comm n j, zpow_add, mul_assoc]

private theorem letter_unit {c : Seq} (hc : ∀ n, ‖c n‖ = 1) (v : ℤ × Bool) :
    ‖letter v c‖ = 1 := by
  unfold letter
  split <;> simp [hc]

private theorem mono_unit {c : Seq} (hc : ∀ n, ‖c n‖ = 1) (l : Monomial) :
    ‖monoValue l c‖ = 1 := by
  induction l with
  | nil => exact norm_one
  | cons v l ih =>
    change ‖letter v c * monoValue l c‖ = 1
    rw [norm_mul, letter_unit hc, ih, one_mul]

private theorem approx_monomial (l : Monomial) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c b : Seq, (∀ j, ‖c j‖ = 1) → (∀ j, ‖c j - b j‖ < δ) →
      ‖monoValue l c - monoValue l b‖ < ε := by
  induction l generalizing ε with
  | nil => exact ⟨1, one_pos, fun _ _ _ _ => by simpa [monoValue]⟩
  | cons v l ih =>
    obtain ⟨δ,hd,ht⟩ := ih (ε/3) (by positivity)
    refine ⟨min δ (min 1 (ε/3)), by positivity, ?_⟩
    intro c b hc hb
    have hdiff : ‖letter v c - letter v b‖ < min 1 (ε/3) := by
      have h := (lt_min_iff.mp (hb v.1)).2
      unfold letter
      split <;> simpa only [← star_sub, norm_star] using h
    have hhead := lt_min_iff.mp hdiff
    have htail := ht c b hc (fun j => (lt_min_iff.mp (hb j)).1)
    have htwo : ‖letter v b‖ ≤ 2 := by
      have h := norm_sub_norm_le (letter v b) (letter v c)
      rw [norm_sub_rev, letter_unit hc] at h
      linarith only [h,hhead.1]
    change ‖letter v c * monoValue l c - letter v b * monoValue l b‖ < ε
    rw [show letter v c * monoValue l c - letter v b * monoValue l b =
        (letter v c - letter v b) * monoValue l c +
        letter v b * (monoValue l c - monoValue l b) by ring]
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul, norm_mul, mono_unit hc, mul_one]
    have h := mul_le_mul_of_nonneg_right htwo (norm_nonneg (monoValue l c - monoValue l b))
    linarith only [h,hhead.2,htail]

theorem nil_monomial {c : Seq} (hn : Nilsequence c) (hc : ∀ n, ‖c n‖ = 1) (l : Monomial) :
    Nilsequence (monoSeq l c) := by
  obtain ⟨s,hs,ha⟩ := hn
  refine ⟨s,hs,fun ε hε => ?_⟩
  obtain ⟨δ,hd,ht⟩ := approx_monomial l ε hε
  obtain ⟨b,hb,he⟩ := ha δ hd
  exact ⟨_, basic_monomial hb l, fun n =>
    ht (shift n c) (shift n b) (fun j => hc (n+j)) (fun j => he (n+j))⟩

theorem mono_multipliers {k m : ℕ} {R : ℝ} (hww : NilWW) {P : Set Seq}
    (hp : IsCompact P) (hs : shift 1 '' P = P)
    (hn : ∀ c ∈ P, Nilsequence c ∧ ∀ n, ‖c n‖ = 1) (l : Monomial) :
    MultiplierWW k m R (insert 0 (monoSeq l '' P)) := by
  refine ⟨(hp.image (continuous_monoSeq l)).insert _, ?_, ?_⟩
  · have he : shift 1 ∘ monoSeq l = monoSeq l ∘ shift 1 := by
      funext c n
      change monoValue l (shift (1+n) c) = monoValue l (shift n (shift 1 c))
      have h : shift (1+n) c = shift n (shift 1 c) := by funext j; simp [shift, add_assoc]
      rw [h]
    rw [Set.image_insert_eq, ← Set.image_comp, he, Set.image_comp, hs]
    rfl
  · intro η hη g
    filter_upwards [hww η hη g] with x hx
    rintro c (rfl | ⟨b,hb,rfl⟩)
    · refine ⟨0, ?_⟩
      unfold avg
      simp
    · exact hx _ (nil_monomial (hn b hb).1 (hn b hb).2 l)

end StationaryWords.Words.Grids
