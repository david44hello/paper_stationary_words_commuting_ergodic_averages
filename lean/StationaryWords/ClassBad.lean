-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shared
public import StationaryWords.ClassVisit
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes

open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {s : ℕ} {B : Base}

theorem measurable_rare (P : Partitions s B) (m : ℕ) : MeasurableSet (rare P m) := by
  change MeasurableSet {b | ∃ j, classFreq (P.part b j) (classAt _ 0) < 1/((m:ℝ)+1)}
  simp only [setOf_exists,classFreq_eq]
  apply MeasurableSet.iUnion
  intro j
  exact measurableSet_lt (Measurable.limsup (f := fun n b => freq (atTime (oneSlot P j) 0 b) n)
    (fun n => (measurable_freq n).comp (measurable_atTime (oneSlot P j) 0))) measurable_const

theorem shifted_freq
    (hu : ∀ z : Label, limsup (freq (slide z)) atTop = limsup (freq z) atTop)
    (P : Partitions s B) (b : B.Ω) (j : Fin s) (n : ℕ) (t : ℤ) :
    classFreq (P.part (B.S^[n] b) j) (classAt _ t) =
      classFreq (P.part b j) (classAt _ (t+n)) := by
  induction n generalizing b t with
  | zero => simp
  | succ n ih =>
    have step (c : B.Ω) (t : ℤ) : classWord (P.part (B.S c) j) t =
        slide (classWord (P.part c j) (t+1)) := by
      funext a
      exact decide_eq_decide.mpr (P.shift c j t a)
    rw [Function.iterate_succ_apply',classFreq_eq,step,hu, ← classFreq_eq,ih]
    rw [show t+1+n = t+(n.succ : ℤ) by omega]

theorem discarded_limit (hb : BaseBirkhoff)
    (hu : ∀ z : Label, limsup (freq (slide z)) atTop = limsup (freq z) atTop)
    (P : Partitions s B) :
    ∀ᵐ b ∂B.μ, ∀ m, Tendsto (discarded (P.part b) m) atTop (𝓝 (forecast P m b)) := by
  refine ae_all_iff.mpr fun m => ?_
  filter_upwards [hb B _ (measurable_rare P m)] with b h
  have he : (fun n : ℕ => B.S^[n] b ∈ rare P m) = fun n : ℕ => small (P.part b) m n := by
    funext n
    simp only [rare,mem_setOf_eq,small,shifted_freq hu P,zero_add]
  rw [he] at h
  exact h

end StationaryWords.Returns.Classes
