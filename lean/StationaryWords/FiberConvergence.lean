-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FiberPairs
public import StationaryWords.FiberData
public import StationaryWords.Words
public import StationaryWords.Aligned

@[expose] public section
noncomputable section
namespace StationaryWords.Words.Grids

open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

universe u
variable {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ}

/-! Section 6.2. Count distinct aligned words in each fiber, using all integer
times. On the overlap of two graphs both parametrizations give the same measure.
This makes the counting measure independent of the order of enumeration. -/

namespace ReturnFiber

variable (X : Model k R Y) (i : Fin k)

private def atTime (h : ℤ) (y : Y) : Word R :=
  shift (-h) (X.word (power (X.T i) h y))

private theorem measurable_atTime (h : ℤ) : Measurable (atTime X i h) :=
  (measurable_shift (-h)).comp (X.measurable_word.comp (measurable_power (X.T i) h))

private theorem atTime_zero (y : Y) : atTime X i 0 y = X.word y := by
  funext j
  simp only [atTime, shift, neg_zero, zero_add]
  rfl

private def sectionMap (h : ℤ) (y : Y) : Y × Word R := (y, atTime X i h y)

private theorem measurable_sectionMap (h : ℤ) : Measurable (sectionMap X i h) :=
  measurable_id.prodMk (measurable_atTime X i h)

private def sheet (h : ℤ) : Set (Y × Word R) :=
  {p | atTime X i h p.1 = p.2}

private theorem measurable_sheet (h : ℤ) : MeasurableSet (sheet X i h) :=
  measurableSet_eq_fun ((measurable_atTime X i h).comp measurable_fst) measurable_snd

private def sheetLaw (h : ℤ) : Measure (Y × Word R) :=
  X.μ.map (sectionMap X i h)

/-- The two graph measures agree on their intersection. -/
private theorem overlap (a b : ℤ) :
    (sheetLaw X i a).restrict (sheet X i b) =
      (sheetLaw X i b).restrict (sheet X i a) := by
  ext1 s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, sheetLaw, sheetLaw,
    Measure.map_apply (measurable_sectionMap X i a) (hs.inter (measurable_sheet X i b)),
    Measure.map_apply (measurable_sectionMap X i b) (hs.inter (measurable_sheet X i a))]
  congr 1
  ext y
  change ((y, atTime X i a y) ∈ s ∧ atTime X i b y = atTime X i a y) ↔
    ((y, atTime X i b y) ∈ s ∧ atTime X i a y = atTime X i b y)
  constructor
  · rintro ⟨hy, he⟩
    exact ⟨he.symm ▸ hy, he.symm⟩
  · rintro ⟨hy, he⟩
    exact ⟨he.symm ▸ hy, he.symm⟩

private def sheets (n : ℕ) := sheet X i (Equiv.intEquivNat.symm n)

/-- Each pair belongs to the piece indexed by the first occurrence of its word. -/
private def counting : Measure (Y × Word R) :=
  Measure.sum fun n =>
    (sheetLaw X i (Equiv.intEquivNat.symm n)).restrict (disjointed (sheets X i) n)

private theorem measurable_piece (n : ℕ) : MeasurableSet (disjointed (sheets X i) n) :=
  MeasurableSet.disjointed (fun j => measurable_sheet X i (Equiv.intEquivNat.symm j)) n

private theorem sheets_union :
    (⋃ n, sheets X i n) = ⋃ h, sheet X i h :=
  Equiv.intEquivNat.symm.surjective.iUnion_comp (sheet X i)

private theorem ae_sheets : ∀ᵐ p ∂counting X i, p ∈ ⋃ h, sheet X i h := by
  apply Measure.ae_sum_iff.mpr
  intro n
  exact (ae_restrict_mem (measurable_piece X i n)).mono fun _ hp =>
    mem_iUnion.mpr ⟨Equiv.intEquivNat.symm n, disjointed_subset (sheets X i) n hp⟩

/-- Counting gives exactly one copy of the base measure on every sheet, even
if the word there was already counted on a previous sheet. -/
private theorem counting_restrict (h : ℤ) :
    (counting X i).restrict (sheet X i h) = sheetLaw X i h := by
  have hfull : (sheetLaw X i h).restrict (⋃ n, disjointed (sheets X i) n) =
      sheetLaw X i h := by
    rw [iUnion_disjointed, sheets_union, sheetLaw, Measure.restrict_map
      (measurable_sectionMap X i h) (MeasurableSet.iUnion (measurable_sheet X i))]
    have hu : sectionMap X i h ⁻¹' (⋃ a, sheet X i a) = univ :=
      eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨h, rfl⟩
    rw [hu, Measure.restrict_univ]
  refine Eq.trans ?_ hfull
  rw [counting, Measure.restrict_sum _ (measurable_sheet X i h),
    Measure.restrict_iUnion (disjoint_disjointed _) (measurable_piece X i)]
  apply Measure.sum_congr
  intro n
  rw [Measure.restrict_comm (measurable_sheet X i h), overlap]
  exact Measure.restrict_restrict_of_subset (disjointed_subset (sheets X i) n)

private theorem sheet_finite (h : ℤ) : counting X i (sheet X i h) < ∞ := by
  have := X.prob
  rw [← Measure.restrict_apply_univ, counting_restrict, sheetLaw]
  exact measure_lt_top _ _

private theorem sigmaFinite_counting : SigmaFinite (counting X i) := by
  let Z := ⋃ h, sheet X i h
  have hnull : counting X i Zᶜ = 0 := ae_iff.mp (ae_sheets X i)
  refine ⟨⟨⟨fun n => sheets X i n ∪ Zᶜ, fun _ => mem_univ _, ?_, ?_⟩⟩⟩
  · intro n
    exact measure_union_lt_top (sheet_finite X i (Equiv.intEquivNat.symm n))
      (by rw [hnull]; exact ENNReal.zero_lt_top)
  · rw [← iUnion_union, sheets_union]
    exact union_compl_self Z

private def advancePair (p : Y × Word R) : Y × Word R :=
  (X.T i p.1, shift 1 p.2)

private theorem measurable_advancePair : Measurable (advancePair X i) :=
  ((X.T i).measurable.comp measurable_fst).prodMk ((measurable_shift 1).comp measurable_snd)

private theorem atTime_step (h : ℤ) (y : Y) :
    atTime X i h (X.T i y) = shift 1 (atTime X i (1 + h) y) := by
  funext j
  simp only [atTime, power_step, shift]
  rw [show -(1 + h) + (1 + j) = -h + j by omega]

private theorem preimage_sheet (h : ℤ) :
    advancePair X i ⁻¹' sheet X i h = sheet X i (1 + h) := by
  ext p
  change atTime X i h (X.T i p.1) = shift 1 p.2 ↔ atTime X i (1 + h) p.1 = p.2
  rw [atTime_step]
  constructor
  · intro he
    funext j
    simpa only [shift, add_neg_cancel_left] using congrFun he (-1 + j)
  · exact congrArg (shift 1)

private theorem advance_sheetLaw (h : ℤ) :
    (sheetLaw X i (1 + h)).map (advancePair X i) = sheetLaw X i h := by
  have step : advancePair X i ∘ sectionMap X i (1 + h) = sectionMap X i h ∘ X.T i := by
    funext y
    simp only [Function.comp_apply, advancePair, sectionMap, atTime_step]
  rw [sheetLaw, Measure.map_map (measurable_advancePair X i) (measurable_sectionMap X i _),
    step, ← Measure.map_map (measurable_sectionMap X i h) (X.T i).measurable,
    (X.preserves i).map_eq]
  rfl

/-- The lifted dynamics permute the full sheets. Equality of the two measures
on each sheet gives equality on their countable union. -/
private theorem preserves_counting :
    MeasurePreserving (advancePair X i) (counting X i) (counting X i) := by
  refine ⟨measurable_advancePair X i, ?_⟩
  have hu : advancePair X i ⁻¹' (⋃ h, sheet X i h) = ⋃ h, sheet X i h := by
    rw [preimage_iUnion]
    simp_rw [preimage_sheet]
    exact (Equiv.addLeft (1 : ℤ)).surjective.iUnion_comp (sheet X i)
  have he : ((counting X i).map (advancePair X i)).restrict (⋃ h, sheet X i h) =
      (counting X i).restrict (⋃ h, sheet X i h) := by
    apply Measure.restrict_iUnion_congr.mpr
    intro h
    rw [Measure.restrict_map (measurable_advancePair X i) (measurable_sheet X i h),
      preimage_sheet, counting_restrict, advance_sheetLaw, counting_restrict]
  rw [Measure.restrict_map (measurable_advancePair X i)
    (MeasurableSet.iUnion (measurable_sheet X i)), hu,
    Measure.restrict_eq_self_of_ae_mem (ae_sheets X i)] at he
  exact he

private theorem advancePair_iterate (y : Y) (z : Word R) (n : ℕ) :
    (advancePair X i)^[n] (y, z) = ((X.T i)^[n] y, shift n z) := by
  induction n with
  | zero =>
    have hz : shift (0 : ℤ) z = z := by funext j; simp [shift]
    simp only [Function.iterate_zero_apply, Nat.cast_zero, hz]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    apply Prod.ext
    · rfl
    · funext j
      simp only [advancePair, shift, Nat.cast_succ, add_assoc]

private def observation (C : Set Y) : Set (Y × Word R) :=
  {p | p.1 ∈ C ∧ X.word p.1 = p.2}

private theorem measurable_observation {C : Set Y} (hc : MeasurableSet C) :
    MeasurableSet (observation X C) :=
  (hc.preimage measurable_fst).inter
    (measurableSet_eq_fun (X.measurable_word.comp measurable_fst) measurable_snd)

private theorem observation_finite (C : Set Y) : counting X i (observation X C) ≠ ∞ := by
  refine (lt_of_le_of_lt (measure_mono ?_) (sheet_finite X i 0)).ne
  intro p hp
  change atTime X i 0 p.1 = p.2
  rw [atTime_zero]
  exact hp.2

private theorem indicator_advance (C : Set Y) (y : Y) (z : Word R) (n : ℕ) :
    (observation X C).indicator (fun _ => (1 : ℝ)) ((advancePair X i)^[n] (y, z)) =
      hit X C i y z n := by
  rw [advancePair_iterate, hit]
  split
  · apply Set.indicator_of_mem
    assumption
  · apply Set.indicator_of_notMem
    assumption

end ReturnFiber

open ReturnFiber in
/-- Section 6.2. Ordinary Birkhoff for finite-measure indicators on sigma-finite
spaces gives convergence of the return frequencies on the observation graph. -/
theorem return_convergence {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ}
    (X : Model k R Y) {C : Set Y} (hc : MeasurableSet C) (i : Fin k)
    (hb : IndicatorBirkhoff.{u}) : Convergent X C i := by
  have h := hb (Y × Word R) (counting X i) (sigmaFinite_counting X i)
    (advancePair X i) (preserves_counting X i) (observation X C)
    (measurable_observation X hc) (observation_finite X i C)
  have hz := ae_restrict_of_ae (s := sheet X i 0) h
  rw [counting_restrict, sheetLaw] at hz
  have hy := ae_of_ae_map (measurable_sectionMap X i 0).aemeasurable hz
  apply ae_restrict_of_ae
  filter_upwards [hy] with y hlim
  simp only [sectionMap, atTime_zero, indicator_advance] at hlim
  exact hlim

end StationaryWords.Words.Grids
