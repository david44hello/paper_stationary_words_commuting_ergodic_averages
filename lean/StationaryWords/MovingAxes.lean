-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Layers

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

abbrev MovingStart (k : ℕ) := {v : Site k // layer v = 0}

def movingFlip {k : ℕ} (i : Fin k) (u : Site k) (D : Axes k) : Axes k :=
  fun j => if j = axialKey i u then !(D j) else D j

theorem movingFlip_preserving {k : ℕ} (i : Fin k) (u : Site k) :
    MeasurePreserving (movingFlip i u) (axesLaw k) (axesLaw k) :=
  layer_flip_preserving (axialKey i u)

theorem moving_axial_measurable {k : ℕ} (u : Site k) :
    Measurable (fun D : Axes k => axialProduct D u) := by
  unfold axialProduct
  fun_prop

theorem moving_axial_sign {k : ℕ} (u : Site k) (D : Axes k) :
    axialProduct D u = 1 ∨ axialProduct D u = -1 := by
  have h : axialProduct D u ^ 2 = 1 := by
    unfold axialProduct
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro j _
    cases D (axialKey j u) <;> norm_num [sign]
  have he : (axialProduct D u - 1) * (axialProduct D u + 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp he with hz | hz
  · exact Or.inl (sub_eq_zero.mp hz)
  · right
    linarith

theorem movingFlip_neg {k : ℕ} (i : Fin k) (u : Site k) (D : Axes k) :
    axialProduct (movingFlip i u D) u = -axialProduct D u := by
  let f : Fin k → ℝ := fun j => sign (D (axialKey j u))
  let g : Fin k → ℝ := fun j => sign (movingFlip i u D (axialKey j u))
  have hi : g i = -f i := by
    simp only [g, f, movingFlip]
    cases D (axialKey i u) <;> norm_num [sign]
  have hrest : (∏ j ∈ Finset.univ.erase i, g j) =
      ∏ j ∈ Finset.univ.erase i, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hkey : axialKey j u ≠ axialKey i u := by
      intro he
      exact hji (congrArg Prod.fst he)
    simp only [g, f, movingFlip, ite_eq_right hkey]
  change (∏ j, g j) = -(∏ j, f j)
  rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ f (Finset.mem_univ i), hi, hrest, neg_mul]

private theorem moving_keys_ne {k : ℕ} {u v : MovingStart k} (hne : v ≠ u)
    (i j : Fin k) : axialKey j v.val ≠ axialKey i u.val := by
  intro he
  have hji : j = i := congrArg Prod.fst he
  subst j
  have hl : layer v.val = layer u.val := v.property.trans u.property.symm
  exact hne (Subtype.ext (axialKey_injective_on_layer i hl he))

theorem movingFlip_other {k : ℕ} (i : Fin k) {u v : MovingStart k}
    (hne : v ≠ u) (D : Axes k) :
    axialProduct (movingFlip i u.val D) v.val = axialProduct D v.val := by
  unfold axialProduct
  apply Finset.prod_congr rfl
  intro j _
  simp only [movingFlip, ite_eq_right (moving_keys_ne hne i j)]

private theorem moving_split {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {B E : Set Ω}
    (hB : MeasurableSet B) (hflip : T ⁻¹' B = Bᶜ)
    (hE : MeasurableSet E) (hinv : T ⁻¹' E = E) :
    μ (B ∩ E) = μ B * μ E := by
  have hsum (A : Set Ω) (ha : MeasurableSet A) (hi : T ⁻¹' A = A) :
      μ (B ∩ A) + μ (B ∩ A) = μ A := by
    have hp : μ (T ⁻¹' (B ∩ A)) = μ (B ∩ A) := by
      rw [← Measure.map_apply hT.measurable (hB.inter ha), hT.map_eq]
    rw [Set.preimage_inter, hflip, hi] at hp
    have hd : Disjoint (B ∩ A) (Bᶜ ∩ A) := by
      exact Set.disjoint_left.mpr fun _ hx hy => hy.1 hx.1
    have hu : (B ∩ A) ∪ (Bᶜ ∩ A) = A := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    have he := measure_union (μ := μ) hd (hB.compl.inter ha)
    rw [hu, hp] at he
    exact he.symm
  have hb : μ B + μ B = 1 := by
    simpa using hsum Set.univ MeasurableSet.univ rfl
  calc
    μ (B ∩ E) = (μ B + μ B) * μ (B ∩ E) := by rw [hb, one_mul]
    _ = μ B * μ E := by rw [add_mul, ← mul_add, hsum E hE hinv]

private theorem moving_event_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f)
    (hval : ∀ x, f x = 1 ∨ f x = -1) (hneg : ∀ x, f (T x) = -f x)
    {C : Set ℝ} (hC : MeasurableSet C) {E : Set Ω}
    (hE : MeasurableSet E) (hinv : T ⁻¹' E = E) :
    μ ((f ⁻¹' C) ∩ E) = μ (f ⁻¹' C) * μ E := by
  by_cases h : (1 : ℝ) ∈ C ↔ (-1 : ℝ) ∈ C
  · have hc : ∀ x, f x ∈ C ↔ (1 : ℝ) ∈ C := by
      intro x
      rcases hval x with hx | hx
      · rw [hx]
      · rw [hx]
        exact h.symm
    by_cases hone : (1 : ℝ) ∈ C
    · have hall : f ⁻¹' C = Set.univ := by
        ext x
        simp [hc, hone]
      simp [hall]
    · have hempty : f ⁻¹' C = ∅ := by
        ext x
        simp [hc, hone]
      simp [hempty]
  · have hflip : T ⁻¹' (f ⁻¹' C) = (f ⁻¹' C)ᶜ := by
      ext x
      change f (T x) ∈ C ↔ f x ∉ C
      rw [hneg]
      rcases hval x with hx | hx
      · rw [hx]
        tauto
      · rw [hx, neg_neg]
        tauto
    exact moving_split hT (hf hC) hflip hE hinv

private theorem moving_axes_inter {k : ℕ} (i : Fin k)
    (s : Finset (MovingStart k)) (sets : MovingStart k → Set ℝ)
    (hm : ∀ u ∈ s, MeasurableSet (sets u)) :
    axesLaw k (⋂ u ∈ s, (fun D : Axes k => axialProduct D u.val) ⁻¹' sets u) =
      ∏ u ∈ s, axesLaw k ((fun D : Axes k => axialProduct D u.val) ⁻¹' sets u) := by
  have : IsProbabilityMeasure (axesLaw k) := by
    unfold axesLaw
    infer_instance
  let B : MovingStart k → Set (Axes k) :=
    fun u => (fun D : Axes k => axialProduct D u.val) ⁻¹' sets u
  suffices h : MeasurableSet (⋂ u ∈ s, B u) ∧
      axesLaw k (⋂ u ∈ s, B u) = ∏ u ∈ s, axesLaw k (B u) from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    have hm' : ∀ v ∈ s, MeasurableSet (sets v) :=
      fun v hv => hm v (Finset.mem_insert_of_mem hv)
    obtain ⟨hE, hprod⟩ := ih hm'
    have hBu : MeasurableSet (B u) :=
      (moving_axial_measurable u.val) (hm u (Finset.mem_insert_self u s))
    have hinter : (⋂ v ∈ insert u s, B v) = B u ∩ ⋂ v ∈ s, B v := by
      ext D
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.forall_mem_insert]
    rw [hinter, Finset.prod_insert hu, ← hprod]
    refine ⟨hBu.inter hE, ?_⟩
    have hinv : movingFlip i u.val ⁻¹' (⋂ v ∈ s, B v) = ⋂ v ∈ s, B v := by
      ext D
      have hfix : ∀ v ∈ s, movingFlip i u.val D ∈ B v ↔ D ∈ B v := by
        intro v hv
        have hne : v ≠ u := by
          intro he
          subst v
          exact hu hv
        change axialProduct (movingFlip i u.val D) v.val ∈ sets v ↔
          axialProduct D v.val ∈ sets v
        rw [movingFlip_other i hne D]
      simp only [Set.mem_preimage, Set.mem_iInter]
      exact ⟨fun h v hv => (hfix v hv).mp (h v hv),
        fun h v hv => (hfix v hv).mpr (h v hv)⟩
    exact moving_event_mul (movingFlip_preserving i u.val)
      (moving_axial_measurable u.val) (moving_axial_sign u.val)
      (movingFlip_neg i u.val) (hm u (Finset.mem_insert_self u s)) hE hinv

private theorem moving_axes_independent {k : ℕ} (i : Fin k) :
    iIndepFun (fun (u : MovingStart k) (D : Axes k) =>
      axialProduct D u.val) (axesLaw k) := by
  have : IsProbabilityMeasure (axesLaw k) := by
    unfold axesLaw
    infer_instance
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hm
  exact moving_axes_inter i s sets hm

private theorem moving_axes_centered {k : ℕ} (i : Fin k) (u : Site k) :
    (∫ D, axialProduct D u ∂axesLaw k) = 0 := by
  have hp := movingFlip_preserving i u
  have he : (∫ D, axialProduct D u ∂axesLaw k) =
      -(∫ D, axialProduct D u ∂axesLaw k) := by
    calc
      (∫ D, axialProduct D u ∂axesLaw k) =
          ∫ D, axialProduct D u ∂((axesLaw k).map (movingFlip i u)) := by
            rw [hp.map_eq]
      _ = ∫ D, axialProduct (movingFlip i u D) u ∂axesLaw k :=
        integral_map hp.measurable.aemeasurable
          (moving_axial_measurable u).aestronglyMeasurable
      _ = -(∫ D, axialProduct D u ∂axesLaw k) := by
        simp only [movingFlip_neg, integral_neg]
  linarith

theorem moving_axes {k : ℕ} (hk : 3 ≤ k) :
    iIndepFun (fun (u : {v : Site k // layer v = 0}) (D : Axes k) =>
      axialProduct D u.val) (axesLaw k) ∧
    ∀ u : Site k, (∫ D, axialProduct D u ∂axesLaw k) = 0 := by
  let i : Fin k := ⟨0, by omega⟩
  exact ⟨moving_axes_independent i, moving_axes_centered i⟩

end StationaryWords.Fields
