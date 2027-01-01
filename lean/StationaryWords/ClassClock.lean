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

private theorem step_one {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) :
    step T 1 x = T x := by
  simp [step]

theorem clock_partitions {s : ℕ} {B : Base} (C : Clocks s B) :
    ∃ P : Partitions s B, ∀ b j m n, (P.part b j).r m n ↔ C.site j b m = C.site j b n := by
  refine ⟨{
    part := fun b j => Setoid.ker (C.site j b)
    comparisons := fun j m n => by
      have heq : {b : B.Ω | (Setoid.ker (C.site j b)).r m n} =
          ⋃ g : C.G j, ({b | C.site j b m = g} ∩ {b | C.site j b n = g}) := by
        ext b
        simp only [Setoid.ker_def, mem_setOf_eq, mem_iUnion, mem_inter_iff]
        exact ⟨fun h => ⟨C.site j b m, rfl, h.symm⟩, fun ⟨g, hm, hn⟩ => hm.trans hn.symm⟩
      rw [heq]
      exact MeasurableSet.iUnion fun g => (C.measurable j m g).inter (C.measurable j n g)
    shift := fun b j m n => by
      simp only [Setoid.ker_def]
      have hm := C.cocycle j b 1 m
      have hn := C.cocycle j b 1 n
      rw [add_comm 1 m, step_one] at hm
      rw [add_comm 1 n, step_one] at hn
      rw [hm, hn, mul_right_inj]
  }, fun b j m n => Iff.rfl⟩

theorem no_bad {s : ℕ} {B : Base} (C : Clocks s B) (P : Partitions s B)
    (hp : ∀ b j m n, (P.part b j).r m n ↔ C.site j b m = C.site j b n)
    (h : ∀ᵐ b ∂B.μ, ∀ j, 0 < upperFreq (fun n => C.site j b n = 1)) :
    B.μ (badEvent P) = 0 := by
  rw [ae_iff] at h
  refine measure_mono_null (fun b hb => ?_) h
  simp only [badEvent, mem_setOf_eq, marked] at hb
  simp only [mem_setOf_eq, not_forall, not_lt]
  rcases hb with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have hvis : classVisits (P.part b j) (classAt (P.part b j) 0) =
      (fun n : ℕ => C.site j b n = 1) := by
    ext n
    simp only [classVisits, classAt, Quotient.eq]
    rw [hp b j n 0, C.zero j b]
  change classFreq (P.part b j) (classAt (P.part b j) 0) = 0 at hj
  unfold classFreq at hj
  rw [hvis] at hj
  exact hj.le

end StationaryWords.Returns.Classes
