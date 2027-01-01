-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridData
public import StationaryWords.AlignedActions
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}
    {B : Set Y} {t : Choices k m}

/-- Record all the observations of each type separately. The ambient
factors can live in the full complex product space. -/
abbrev Records (k m : ℕ) := Fin k → Vertex k m → ℤ → ℂ

def observations (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y)
    (t : Choices k m) (y : Y) : Records k m := fun i v j =>
  X.g i (V (Pi.single i (-total t v + j) + position t v) y)

theorem measurable_observations (h : Acts X V) (t : Choices k m) :
    Measurable (observations X V t) :=
  Measurable.of_eval fun i => Measurable.of_eval fun v => Measurable.of_eval fun j =>
    (X.meas i).comp (h.1 _).measurable

private def readGrid (z : Grid k m R) : Vertex k m → ℤ → ℂ := fun v => raw (z v)
private def combine (w : Records k m) : Vertex k m → ℤ → ℂ := fun v j => ∏ i, w i v j

private theorem continuous_read : Continuous (readGrid : Grid k m R → _) := by
  unfold readGrid raw
  fun_prop

private theorem continuous_combine : Continuous (combine : Records k m → _) := by
  unfold combine
  fun_prop

private theorem read_injective : Function.Injective (readGrid : Grid k m R → _) := by
  intro z w h
  funext v j
  exact Subtype.ext (congrFun (congrFun h v) j)

private theorem at_shift (h : Acts X V) (t : Choices k m) (y : Y) (n : ℕ) :
    readGrid (together n (aligned X V t y)) =
      combine (fun i => observations X V t ((X.T i)^[n] y) i) := by
  funext v j
  change X.product (V (position t v) y) (-total t v + (n + j)) = _
  unfold System.product combine observations
  refine Finset.prod_congr rfl fun i _ => ?_
  have hn : (X.T i)^[n] = V (Pi.single i (n:ℤ)) := by rw [h.2.2.2]; rfl
  dsimp only
  rw [hn, ← h.2.2.2]
  have he : Pi.single i (-total t v + (n + j)) + position t v =
      Pi.single i (-total t v + j) + position t v + Pi.single i (n:ℤ) := by
    rw [show -total t v + ((n:ℤ) + j) = -total t v + j + n by abel, Pi.single_add]
    abel
  simp only [← Function.comp_apply (f := V _) (g := V _), ← h.2.2.1,he]

/-- A box in the space of observations suffices. The open target in
the grid space is recovered by avoiding the compact image of its complement. -/
theorem recurrence_box (h : Acts X V) (hB : MeasurableSet B) {y : Y}
    (hy : observations X V t y ∈
      ((X.μ.restrict (event V B t)).map (observations X V t)).support)
    {U : Set (Grid k m R)} (ho : IsOpen U) (hu : aligned X V t y ∈ U) :
    ∃ A : Set Y, MeasurableSet A ∧ 0 < X.μ A ∧ A ⊆ event V B t ∧
      ∀ n : ℕ, ∀ w ∈ simultaneous X.T A n, together n (aligned X V t w) ∈ U := by
  let W := combine ⁻¹' (readGrid '' Uᶜ)ᶜ
  have hW : IsOpen W :=
    ((ho.isClosed_compl.isCompact.image continuous_read).isClosed.isOpen_compl).preimage
      continuous_combine
  have hmem : observations X V t y ∈ W := by
    have he : readGrid (aligned X V t y) = combine (observations X V t y) := by
      have he₀ : together 0 (aligned X V t y) = aligned X V t y := by
        funext v j
        simp [together,shift]
      simpa only [Nat.cast_zero,he₀,Function.iterate_zero_apply] using at_shift h t y 0
    rintro ⟨z,hz,hz'⟩
    exact hz ((read_injective (hz'.trans he.symm)).symm ▸ hu)
  obtain ⟨I,O,hO,hsub⟩ := isOpen_pi_iff.mp hW _ hmem
  let D := (↑I : Set (Fin k)).pi O
  have hd : IsOpen D := isOpen_set_pi I.finite_toSet (fun i hi => (hO i hi).1)
  have hm := measurable_observations h t
  have hp := (Measure.mem_support_iff_forall _).mp hy D
    (hd.mem_nhds (fun i hi => (hO i hi).2))
  rw [Measure.map_apply hm hd.measurableSet, Measure.restrict_apply (hm hd.measurableSet)] at hp
  refine ⟨_, (hm hd.measurableSet).inter (measurable_event h hB _), hp, inter_subset_right, ?_⟩
  intro n w hw
  have hbox : (fun i => observations X V t ((X.T i)^[n] w) i) ∈ D :=
    fun i hi => (mem_iInter.mp hw.2 i).1 i hi
  by_contra hu'
  exact hsub hbox ⟨_,hu',at_shift h t w n⟩

end StationaryWords.Words.Grids
