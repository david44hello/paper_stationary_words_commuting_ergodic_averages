-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalWindows
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open Set MeasureTheory Filter Topology

/-! A two-sided observation of the base rotation. We transfer a countable
window assertion to the path law before taking any arbitrary scenery. -/

theorem measurable_jump (g : Waves) : Measurable (jump g) := by
  unfold jump
  apply Measurable.tsum
  intro j
  exact (measurable_of_countable (fun t => if j = 0 then 0 else increment g j t)).comp
    (measurable_pi_apply j)

def process (g : Waves) (s : Residues) : Increments ℤ := fun i =>
  if 0 ≤ i then jump g (rotate^[i.toNat] s) else jump g (back^[(-i).toNat] s)

theorem measurable_process (g : Waves) : Measurable (process g) := by
  apply Measurable.of_eval
  intro i
  unfold process
  by_cases hi : 0 ≤ i
  · simp only [ite_eq_left hi]
    exact (measurable_jump g).comp (measurable_rotate.iterate i.toNat)
  · simp only [ite_eq_right hi]
    exact (measurable_jump g).comp (measurable_back.iterate (-i).toNat)

theorem process_rotate (g : Waves) {s : Residues} (hs : coherent s) :
    process g (rotate s) = shift (process g s) := by
  funext i
  change process g (rotate s) i = process g s (1+i)
  unfold process
  by_cases hi : 0 ≤ i
  · have hi' : 0 ≤ 1 + i := by omega
    have he : (1+i).toNat = i.toNat + 1 := by omega
    rw [ite_eq_left hi, ite_eq_left hi', he, Function.iterate_succ_apply]
  · have he : (-i).toNat = (-(1+i)).toNat + 1 := by omega
    rw [ite_eq_right hi, he, Function.iterate_succ_apply, hs.back_rotate]
    by_cases hz : 1+i = 0
    · simp [hz]
    · rw [ite_eq_right (show ¬ 0 ≤ 1+i by omega)]

theorem process_ergodic {σ : Measure Residues} (hσ : Odometer σ) (g : Waves) :
    Ergodic shift (σ.map (process g)) := by
  have hm := measurable_process g
  have ht : Measurable (shift (A := ℤ)) :=
    Measurable.of_eval fun i => measurable_pi_apply (1+i)
  have hp : MeasurePreserving shift (σ.map (process g)) (σ.map (process g)) := by
    refine ⟨ht, ?_⟩
    calc
      _ = σ.map (shift ∘ process g) := Measure.map_map ht hm
      _ = σ.map (process g ∘ rotate) :=
        Measure.map_congr (hσ.2.1.mono fun _ hs => (process_rotate g hs).symm)
      _ = (σ.map rotate).map (process g) := (Measure.map_map hm measurable_rotate).symm
      _ = _ := by rw [hσ.preserving.map_eq]
  apply Ergodic.of_preimage_eq hp
  intro A hA hinv
  have he : rotate ⁻¹' (process g ⁻¹' A) =ᵐ[σ] process g ⁻¹' A := by
    filter_upwards [hσ.2.1] with s hs
    change process g (rotate s) ∈ A ↔ process g s ∈ A
    rw [process_rotate g hs]
    exact Set.ext_iff.mp hinv (process g s)
  have ha := hσ.ergodic.aeconst_set (hA.preimage hm).nullMeasurableSet he
  rw [eventuallyEmptyOrUniv_iff] at ha ⊢
  exact ha.imp (ae_map_iff hm.aemeasurable hA).mpr (ae_map_iff hm.aemeasurable hA.compl).mpr

theorem process_bounded {σ : Measure Residues} (hσ : Odometer σ)
    {g : Waves} (hg : Ramps g) :
    ∀ᵐ c ∂σ.map (process g), ∀ i, c i ∈ Set.Icc (-1) 1 := by
  rw [ae_all_iff]
  intro i
  rw [ae_map_iff (measurable_process g).aemeasurable
    ((Set.to_countable (Set.Icc (-1 : ℤ) 1)).measurableSet.preimage (measurable_pi_apply i))]
  by_cases hi : 0 ≤ i
  · filter_upwards [(hσ.preserving.iterate i.toNat).quasiMeasurePreserving.ae hσ.2.1] with s hs
    simp only [process, ite_eq_left hi]
    exact abs_le.mp (jump_bound hg hs).2
  · filter_upwards [(hσ.back_preserving.iterate (-i).toNat).quasiMeasurePreserving.ae hσ.2.1]
      with s hs
    simp only [process, ite_eq_right hi]
    exact abs_le.mp (jump_bound hg hs).2

theorem position_process (g : Waves) (s : Residues) (n : ℕ) :
    position (process g s) n = displacement g s n := by
  simp [position, process, displacement]

/-- Only the starting coordinate is needed to describe a finite window.
Its membership in the image of coherent points is independent of the walk. -/
def possibleStart (j a : ℕ) : Prop := ∃ s, coherent s ∧ s j = a

def Fits (g : Waves) (c : Increments ℤ) (j : ℕ) : Prop :=
  ∃ a : ℕ, possibleStart j a ∧ ∀ n ≤ Nat.sqrt (period (j+1)),
    position c n = totalHeight g j (a+n) - totalHeight g j a

private theorem measurable_fits (g : Waves) :
    MeasurableSet {c | ∀ᶠ j in atTop, Fits g c j} := by
  simp only [eventually_atTop, Fits, ofPred_exists, ofPred_forall, ofPred_and]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun a =>
      (MeasurableSet.const _).inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_)
  exact measurableSet_eq_fun (by unfold position; fun_prop) measurable_const

theorem process_fits {σ : Measure Residues} (hσ : Odometer σ) {g : Waves} (hg : Ramps g) :
    ∀ᵐ c ∂σ.map (process g), ∀ᶠ j in atTop, Fits g c j := by
  rw [ae_map_iff (measurable_process g).aemeasurable (measurable_fits g)]
  filter_upwards [short_walk hσ hg, hσ.2.1] with s hs hc
  filter_upwards [hs] with j hj
  exact ⟨s j, ⟨s, hc, rfl⟩, fun n hn => (position_process g s n).trans (hj n hn)⟩

end StationaryWords.Walks.Critical
