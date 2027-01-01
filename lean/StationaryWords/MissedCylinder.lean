-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory Filter
open scoped ENNReal Topology

private lemma cylinderCover {k : ℕ} (q : ℕ) (u : Site k) {b : Lines k}
    (T : Sites k) (hT : ∀ t ∈ T, OnLines b t) :
    ∃ (S : Finset (Steps q)) (F : Sites k),
      (∀ t ∈ F, OnLines b t ∧ residual q u t) ∧
      T ⊆ (S.biUnion fun n => corner u n.val) ∪ F := by
  classical
  let R := T.filter fun t => ¬ residual q u t
  have hex : ∀ t : ↥R, ∃ n : Steps q, t.val ∈ corner u n.val := by
    intro t
    by_contra hn
    exact (Finset.mem_filter.mp t.property).2 (fun n ht => hn ⟨n, ht⟩)
  choose s hs using hex
  refine ⟨Finset.univ.image s, T.filter (residual q u), ?_, ?_⟩
  · intro t ht
    obtain ⟨htT, hr⟩ := Finset.mem_filter.mp ht
    exact ⟨hT t htT, hr⟩
  · intro t ht
    by_cases hr : residual q u t
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht, hr⟩))
    · let a : ↥R := ⟨t, Finset.mem_filter.mpr ⟨ht, hr⟩⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
        ⟨s a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, hs a⟩))

private def flipSite {k : ℕ} (t : Site k) (y : Field k) : Field k :=
  fun s => if s = t then !(y s) else y s

private lemma X_flipSite {k : ℕ} (A : Sites k) (t : Site k) (y : Field k) :
    X A (flipSite t y) = if t ∈ A then -X A y else X A y := by
  classical
  by_cases ht : t ∈ A
  · rw [ite_eq_left ht]
    have hsign : sign (flipSite t y t) = -sign (y t) := by
      unfold flipSite
      rw [ite_eq_left rfl]
      cases y t <;> simp [sign]
    have hrest :
        (∏ s ∈ A.erase t, sign (flipSite t y s)) =
          ∏ s ∈ A.erase t, sign (y s) := by
      refine Finset.prod_congr rfl ?_
      intro s hs
      simp [flipSite, (Finset.mem_erase.mp hs).1]
    unfold X
    rw [← Finset.mul_prod_erase A (fun s => sign (flipSite t y s)) ht,
      ← Finset.mul_prod_erase A (fun s => sign (y s)) ht,
      hrest, hsign, neg_mul]
  · rw [ite_eq_right ht]
    unfold X
    refine Finset.prod_congr rfl ?_
    intro s hs
    have hst : s ≠ t := by
      intro he
      exact ht (he ▸ hs)
    simp [flipSite, hst]

private lemma missedFlip {k q : ℕ} (u : Site k) (S : Finset (Steps q))
    (T A : Sites k) (hTA : T ⊆ A)
    (hCA : ∀ n ∈ S, corner u n.val ⊆ A)
    (hmiss : ∃ t ∈ T, ∀ n : Steps q, t ∈ corner u n.val → ¬ corner u n.val ⊆ T) :
    ∃ f : Field k → Field k,
      Function.Involutive f ∧
      (∀ y s, s ∉ A → f y s = y s) ∧
      (∀ y, X T (f y) = -X T y) ∧
      (∀ y, ∀ n ∈ S, parities q u (f y) n = parities q u y n) := by
  classical
  obtain ⟨t, ht, hm⟩ := hmiss
  have htA : t ∈ A := hTA ht
  by_cases hcorner : ∃ n ∈ S, t ∈ corner u n.val
  · obtain ⟨n, hn, htn⟩ := hcorner
    have hex : ∃ r ∈ corner u n.val, r ∉ T := by
      by_contra h
      apply hm n htn
      intro r hr
      by_contra hrt
      exact h ⟨r, hr, hrt⟩
    obtain ⟨r, hr, hrt⟩ := hex
    have hrA : r ∈ A := hCA n hn hr
    refine ⟨fun y => flipSite t (flipSite r y), ?_, ?_, ?_, ?_⟩
    · intro y
      funext s
      change flipSite t (flipSite r (flipSite t (flipSite r y))) s = y s
      simp only [flipSite]
      split_ifs <;> simp
    · intro y s hs
      have hst : s ≠ t := by
        intro he
        exact hs (he.symm ▸ htA)
      have hsr : s ≠ r := by
        intro he
        exact hs (he.symm ▸ hrA)
      simp [flipSite, hst, hsr]
    · intro y
      simp only [X_flipSite, ite_eq_left ht, ite_eq_right hrt]
    · intro y m _
      by_cases he : m = n
      · subst m
        simp only [parities, Y, X_flipSite, ite_eq_left htn, ite_eq_left hr, neg_neg]
      · have hv : m.val ≠ n.val := fun e => he (Subtype.ext e)
        have hd := Finset.disjoint_left.mp (disjoint_corners u hv)
        have htm : t ∉ corner u m.val := fun h => hd h htn
        have hrm : r ∉ corner u m.val := fun h => hd h hr
        simp only [parities, Y, X_flipSite, ite_eq_right htm, ite_eq_right hrm]
  · refine ⟨flipSite t, ?_, ?_, ?_, ?_⟩
    · intro y
      funext s
      simp only [flipSite]
      split_ifs <;> simp
    · intro y s hs
      have hst : s ≠ t := by
        intro he
        exact hs (he.symm ▸ htA)
      simp [flipSite, hst]
    · intro y
      simp only [X_flipSite, ite_eq_left ht]
    · intro y n hn
      have htn : t ∉ corner u n.val := fun h => hcorner ⟨n, hn, h⟩
      simp only [parities, Y, X_flipSite, ite_eq_right htn]

private def patternField {k : ℕ} (A : Sites k) (a : ↥A → Bool) : Field k :=
  fun t => if h : t ∈ A then a ⟨t, h⟩ else false

private lemma patternField_at {k : ℕ} (A : Sites k) (a : ↥A → Bool) (t : ↥A) :
    patternField A a t.val = a t := by
  simp [patternField, t.property]

private lemma mem_pattern_at {k : ℕ} (A : Sites k) (y z : Field k) :
    y ∈ pattern A z ↔ ∀ t ∈ A, y t = z t := by
  rfl

private lemma measurableSet_pattern_aux {k : ℕ} (A : Sites k) (z : Field k) :
    MeasurableSet (pattern A z) := by
  classical
  have he : pattern A z = ⋂ t : ↥A, {y : Field k | y t.val = z t.val} := by
    ext y
    rw [mem_pattern_at, Set.mem_iInter]
    exact ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t, ht⟩⟩
  rw [he]
  refine MeasurableSet.iInter fun t => ?_
  have hev : Measurable (fun y : Field k => y t.val) := measurable_pi_apply t.val
  exact hev (measurableSet_singleton (z t.val))

private lemma integral_patterns {k : ℕ} (μ : Law k) [IsProbabilityMeasure μ]
    (E : Set (Field k)) (T A : Sites k) (hTA : T ⊆ A) :
    (∫ y in E, X T y ∂μ) =
      ∑ a : ↥A → Bool, μ.real (E ∩ pattern A (patternField A a)) *
        X T (patternField A a) := by
  classical
  let g : (↥A → Bool) → Field k → ℝ := fun a =>
    (pattern A (patternField A a)).indicator
      (fun _ : Field k => X T (patternField A a))
  have hx : X T = fun y => ∑ a : ↥A → Bool, g a y := by
    funext y
    let a : ↥A → Bool := fun t => y t.val
    have hy : y ∈ pattern A (patternField A a) := by
      rw [mem_pattern_at]
      intro t ht
      exact (patternField_at A a ⟨t, ht⟩).symm
    rw [Finset.sum_eq_single a]
    · simp only [g, Set.indicator, ite_eq_left hy]
      unfold X
      refine Finset.prod_congr rfl ?_
      intro t ht
      exact congrArg sign ((mem_pattern_at A y (patternField A a)).mp hy t (hTA ht))
    · intro c _ hca
      have hny : y ∉ pattern A (patternField A c) := by
        intro hc
        apply hca
        funext t
        have he := (mem_pattern_at A y (patternField A c)).mp hc t.val t.property
        exact (patternField_at A c t).symm.trans he.symm
      simp only [g, Set.indicator, ite_eq_right hny]
    · simp
  have hi (a : ↥A → Bool) : Integrable (g a) (μ.restrict E) := by
    exact (integrable_const (X T (patternField A a))).indicator
      (measurableSet_pattern_aux A (patternField A a))
  calc
    (∫ y in E, X T y ∂μ) =
        ∫ y in E, ∑ a : ↥A → Bool, g a y ∂μ :=
      congrArg (fun f : Field k → ℝ => ∫ y in E, f y ∂μ) hx
    _ = ∑ a : ↥A → Bool, ∫ y in E, g a y ∂μ := by
      rw [integral_finsetSum]
      intro a _
      exact hi a
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro a _
      have hp := measurableSet_pattern_aux A (patternField A a)
      have hres :
          (μ.restrict E).real (pattern A (patternField A a)) =
            μ.real (E ∩ pattern A (patternField A a)) := by
        change ((μ.restrict E) (pattern A (patternField A a))).toReal =
          (μ (E ∩ pattern A (patternField A a))).toReal
        rw [Measure.restrict_apply hp, Set.inter_comm]
      dsimp only [g]
      rw [integral_indicator hp, setIntegral_const, hres, smul_eq_mul]

private lemma negating_pattern_sum {k : ℕ} (A : Sites k) (G : Field k → ℝ)
    (f : Field k → Field k) (hf : Function.Involutive f)
    (hout : ∀ y s, s ∉ A → f y s = y s)
    (hneg : ∀ y, G (f y) = -G y) :
    (∑ a : ↥A → Bool, G (patternField A a)) = 0 := by
  classical
  let p : (↥A → Bool) → (↥A → Bool) :=
    fun a s => f (patternField A a) s.val
  have hp (a : ↥A → Bool) : patternField A (p a) = f (patternField A a) := by
    funext s
    by_cases hs : s ∈ A
    · exact patternField_at A (p a) ⟨s, hs⟩
    · rw [hout (patternField A a) s hs]
      simp [patternField, hs]
  have hi : Function.Involutive p := by
    intro a
    funext s
    change f (patternField A (p a)) s.val = a s
    rw [hp a, hf (patternField A a), patternField_at]
  let e : Equiv.Perm (↥A → Bool) := ⟨p, p, hi, hi⟩
  have he (a : ↥A → Bool) :
      G (patternField A (e a)) = -G (patternField A a) := by
    change G (patternField A (p a)) = -G (patternField A a)
    rw [hp a, hneg]
  have hs :
      (∑ a : ↥A → Bool, G (patternField A (e a))) =
        ∑ a : ↥A → Bool, G (patternField A a) :=
    Equiv.sum_comp e (fun a => G (patternField A a))
  simp only [he, Finset.sum_neg_distrib] at hs
  linarith

theorem missed_cylinder {k q : ℕ} {μ : Law k} [IsProbabilityMeasure μ]
    {b : Lines k} {u : Site k} (hg : ConditionalGroups q μ b u)
    (T : Sites k) (hT : ∀ t ∈ T, OnLines b t)
    (hmiss : ∃ t ∈ T, ∀ n : Steps q, t ∈ corner u n.val → ¬ corner u n.val ⊆ T)
    (H : Set (Steps q → ℝ)) (hH : MeasurableSet H) :
    (∫ y in parities q u ⁻¹' H, X T y ∂μ) = 0 := by
  classical
  obtain ⟨S, F, hF, hTA⟩ := cylinderCover q u T hT
  let A := (S.biUnion fun n => corner u n.val) ∪ F
  let E := parities q u ⁻¹' H
  have hCA : ∀ n ∈ S, corner u n.val ⊆ A := by
    intro n hn t ht
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨n, hn, ht⟩))
  obtain ⟨f, hi, hout, hneg, hpar⟩ := missedFlip u S T A hTA hCA hmiss
  have hmass (y : Field k) :
      μ.real (E ∩ pattern A (f y)) = μ.real (E ∩ pattern A y) := by
    have hset :
        {z : Field k | ∀ n ∈ S, parities q u z n = parities q u (f y) n} =
          {z : Field k | ∀ n ∈ S, parities q u z n = parities q u y n} := by
      ext z
      constructor
      · intro hz n hn
        exact (hz n hn).trans (hpar y n hn)
      · intro hz n hn
        exact (hz n hn).trans (hpar y n hn).symm
    have h₁ := hg S F hF (f y) H hH
    have h₂ := hg S F hF y H hH
    rw [hset] at h₁
    exact h₁.trans h₂.symm
  rw [integral_patterns μ E T A hTA]
  refine negating_pattern_sum A
    (fun y => μ.real (E ∩ pattern A y) * X T y) f hi hout ?_
  intro y
  rw [hmass y, hneg y, mul_neg]

end StationaryWords.Fields
