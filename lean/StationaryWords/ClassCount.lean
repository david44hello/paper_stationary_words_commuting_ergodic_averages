-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ClassData
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {Y : Type} [MeasurableSpace Y]

structure Bundle (Y : Type) [MeasurableSpace Y] where
  rel : Y → Setoid ℤ
  test : ∀ m n, MeasurableSet {y | (rel y).r m n}

variable (μ : Measure Y) (A : Bundle Y)

def atTime (h : ℤ) (y : Y) := classWord (A.rel y) h

theorem measurable_atTime (h : ℤ) : Measurable (atTime A h) := by
  apply Measurable.of_eval
  intro n
  have he : (fun y => atTime A h y n) =
      fun y => if (A.rel y).r h n then true else false := by
    funext y
    simp [atTime,classWord,decide_eq_true_eq]
  rw [he]
  exact Measurable.ite (A.test h n) measurable_const measurable_const

def sectionMap (h : ℤ) (y : Y) : Y × Label := (y, atTime A h y)

theorem measurable_sectionMap (h : ℤ) : Measurable (sectionMap A h) :=
  measurable_id.prodMk (measurable_atTime A h)

def sheet (h : ℤ) : Set (Y × Label) :=
  {p | atTime A h p.1 = p.2}

theorem measurable_sheet (h : ℤ) : MeasurableSet (sheet A h) :=
  measurableSet_eq_fun ((measurable_atTime A h).comp measurable_fst) measurable_snd

def sheetLaw (h : ℤ) : Measure (Y × Label) :=
  μ.map (sectionMap A h)

/-- The two graph measures agree on their intersection. -/
theorem overlap (a b : ℤ) :
    (sheetLaw μ A a).restrict (sheet A b) =
      (sheetLaw μ A b).restrict (sheet A a) := by
  ext1 s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, sheetLaw, sheetLaw,
    Measure.map_apply (measurable_sectionMap A a) (hs.inter (measurable_sheet A b)),
    Measure.map_apply (measurable_sectionMap A b) (hs.inter (measurable_sheet A a))]
  congr 1
  ext y
  change ((y, atTime A a y) ∈ s ∧ atTime A b y = atTime A a y) ↔
    ((y, atTime A b y) ∈ s ∧ atTime A a y = atTime A b y)
  constructor
  · rintro ⟨hy, he⟩
    exact ⟨he.symm ▸ hy, he.symm⟩
  · rintro ⟨hy, he⟩
    exact ⟨he.symm ▸ hy, he.symm⟩

def sheets (n : ℕ) := sheet A (Equiv.intEquivNat.symm n)

/-- Each pair belongs to the piece indexed by the first occurrence of its word. -/
def counting : Measure (Y × Label) :=
  Measure.sum fun n =>
    (sheetLaw μ A (Equiv.intEquivNat.symm n)).restrict (disjointed (sheets A) n)

theorem measurable_piece (n : ℕ) : MeasurableSet (disjointed (sheets A) n) :=
  MeasurableSet.disjointed (fun j => measurable_sheet A (Equiv.intEquivNat.symm j)) n

theorem sheets_union :
    (⋃ n, sheets A n) = ⋃ h, sheet A h :=
  Equiv.intEquivNat.symm.surjective.iUnion_comp (sheet A)

theorem ae_sheets : ∀ᵐ p ∂counting μ A, p ∈ ⋃ h, sheet A h := by
  apply Measure.ae_sum_iff.mpr
  intro n
  exact (ae_restrict_mem (measurable_piece A n)).mono fun _ hp =>
    mem_iUnion.mpr ⟨Equiv.intEquivNat.symm n, disjointed_subset (sheets A) n hp⟩

/-- Counting gives exactly one copy of the base measure on every sheet, even
if the word there was already counted on a previous sheet. -/
theorem counting_restrict (h : ℤ) :
    (counting μ A).restrict (sheet A h) = sheetLaw μ A h := by
  have hfull : (sheetLaw μ A h).restrict (⋃ n, disjointed (sheets A) n) =
      sheetLaw μ A h := by
    rw [iUnion_disjointed, sheets_union, sheetLaw, Measure.restrict_map
      (measurable_sectionMap A h) (MeasurableSet.iUnion (measurable_sheet A))]
    have hu : sectionMap A h ⁻¹' (⋃ a, sheet A a) = univ :=
      eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨h, rfl⟩
    rw [hu, Measure.restrict_univ]
  refine Eq.trans ?_ hfull
  rw [counting, Measure.restrict_sum _ (measurable_sheet A h),
    Measure.restrict_iUnion (disjoint_disjointed _) (measurable_piece A)]
  apply Measure.sum_congr
  intro n
  rw [Measure.restrict_comm (measurable_sheet A h), overlap]
  exact Measure.restrict_restrict_of_subset (disjointed_subset (sheets A) n)

variable [IsProbabilityMeasure μ]

theorem sheet_finite (h : ℤ) : counting μ A (sheet A h) < ∞ := by
  have := (inferInstance : IsProbabilityMeasure μ)
  rw [← Measure.restrict_apply_univ, counting_restrict, sheetLaw]
  exact measure_lt_top _ _

theorem sigmaFinite_counting : SigmaFinite (counting μ A) := by
  let Z := ⋃ h, sheet A h
  have hnull : counting μ A Zᶜ = 0 := ae_iff.mp (ae_sheets μ A)
  refine ⟨⟨⟨fun n => sheets A n ∪ Zᶜ, fun _ => mem_univ _, ?_, ?_⟩⟩⟩
  · intro n
    exact measure_union_lt_top (sheet_finite μ A (Equiv.intEquivNat.symm n))
      (by rw [hnull]; exact ENNReal.zero_lt_top)
  · rw [← iUnion_union, sheets_union]
    exact union_compl_self Z



theorem atTime_ae {P : Y × Label → Prop} (h : ∀ᵐ p ∂counting μ A, P p) :
    ∀ᵐ y ∂μ, ∀ t : ℤ, P (y,atTime A t y) := by
  apply ae_all_iff.mpr
  intro t
  have ht := ae_restrict_of_ae (s := sheet A t) h
  rw [counting_restrict, sheetLaw] at ht
  exact ae_of_ae_map (measurable_sectionMap A t).aemeasurable ht

theorem origin_finite : counting μ A {p | p.2 0 = true} < ∞ := by
  refine lt_of_le_of_lt ?_ (sheet_finite μ A 0)
  apply measure_mono_ae
  filter_upwards [ae_sheets μ A] with p hp
  obtain ⟨h,he⟩ := mem_iUnion.mp hp
  intro h0
  have e : atTime A h p.1 = p.2 := he
  have hh : (A.rel p.1).r h 0 := of_decide_eq_true (by rw [← e] at h0; exact h0)
  change atTime A 0 p.1 = p.2
  rw [← e]
  funext j
  exact decide_eq_decide.mpr ⟨(A.rel p.1).trans hh,
    (A.rel p.1).trans ((A.rel p.1).symm hh)⟩

end StationaryWords.Returns.Classes
