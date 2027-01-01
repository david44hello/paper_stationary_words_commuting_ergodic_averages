-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ClassCount
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y}

def bump : Label ≃ᵐ Label where
  toFun := slide
  invFun z i := z (i-1)
  left_inv z := by funext j; simp [slide]
  right_inv z := by funext j; simp [slide]
  measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply (i+1)
  measurable_invFun := Measurable.of_eval fun i => measurable_pi_apply (i-1)

def liftMap (T : Y ≃ᵐ Y) : (Y × Label) ≃ᵐ (Y × Label) :=
  T.prodCongr bump

theorem lift_iterate (T : Y ≃ᵐ Y) (y : Y) (z : Label) (n : ℕ) :
    (liftMap T)^[n] (y,z) = (T^[n] y, fun j => z (j+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    apply Prod.ext
    · rfl
    · funext j
      change z (j+1+n) = z (j + (↑n.succ : ℤ))
      congr 1; omega

def Compatible (A : Bundle Y) (T : Y ≃ᵐ Y) (μ : Measure Y) : Prop :=
  ∀ᵐ y ∂μ, ∀ m n, (A.rel (T y)).r m n ↔ (A.rel y).r (m+1) (n+1)

variable (A : Bundle Y) (T : Y ≃ᵐ Y)

theorem count_ae {P : Y → Prop} (h : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ p ∂counting μ A, P p.1 := by
  apply Measure.ae_sum_iff.mpr
  intro n
  apply ae_restrict_of_ae
  have hm : Measurable (Prod.fst : Y × Label → Y) := measurable_fst
  have hq : MeasurePreserving Prod.fst (sheetLaw μ A (Equiv.intEquivNat.symm n)) μ := by
    refine ⟨hm,?_⟩
    rw [sheetLaw,Measure.map_map hm (measurable_sectionMap A _)]
    exact Measure.map_id
  exact hq.quasiMeasurePreserving.ae h

theorem shift_word (hc : Compatible A T μ) :
    ∀ᵐ y ∂μ, ∀ t, atTime A t (T y) = slide (atTime A (t+1) y) := by
  filter_upwards [hc] with y hy
  intro t
  funext n
  exact decide_eq_decide.mpr (hy t n)

theorem count_preserving (ht : MeasurePreserving T μ μ) (hc : Compatible A T μ) :
    MeasurePreserving (liftMap T) (counting μ A) (counting μ A) := by
  let V := liftMap T
  have hp : ∀ᵐ p ∂counting μ A, ∀ t, V p ∈ sheet A t ↔ p ∈ sheet A (t+1) := by
    filter_upwards [count_ae A (shift_word A T hc)] with p hp
    intro t
    change atTime A t (T p.1) = bump p.2 ↔ atTime A (t+1) p.1 = p.2
    rw [hp t]
    exact ⟨fun h => bump.injective h,fun h => congrArg bump h⟩
  have hm (t : ℤ) : (sheetLaw μ A (t+1)).map V = sheetLaw μ A t := by
    have he : V ∘ sectionMap A (t+1) =ᵐ[μ] sectionMap A t ∘ T := by
      filter_upwards [shift_word A T hc] with y hy
      exact Prod.ext rfl (hy t).symm
    rw [sheetLaw,Measure.map_map V.measurable (measurable_sectionMap A _),
      Measure.map_congr he,← Measure.map_map (measurable_sectionMap A _) T.measurable,ht.map_eq]
    rfl
  refine ⟨V.measurable,?_⟩
  have hu : V ⁻¹' (⋃ t, sheet A t) =ᵐ[counting μ A] univ := by
    filter_upwards [hp,ae_sheets μ A] with p hp hs
    obtain ⟨t,ht⟩ := mem_iUnion.mp hs
    exact ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr
      ⟨t-1,(hp _).mpr (by simpa using ht)⟩⟩
  have he : ((counting μ A).map V).restrict (⋃ t, sheet A t) =
      (counting μ A).restrict (⋃ t, sheet A t) := by
    apply Measure.restrict_iUnion_congr.mpr
    intro t
    have hs : V ⁻¹' sheet A t =ᵐ[counting μ A] sheet A (t+1) :=
      hp.mono fun p h => (h t)
    rw [Measure.restrict_map V.measurable (measurable_sheet A t), Measure.restrict_congr_set hs,
      counting_restrict, hm, counting_restrict]
  rw [Measure.restrict_map V.measurable (MeasurableSet.iUnion (measurable_sheet A)),
    Measure.restrict_congr_set hu,Measure.restrict_univ,
    Measure.restrict_eq_self_of_ae_mem (ae_sheets μ A)] at he
  exact he

end StationaryWords.Returns.Classes
