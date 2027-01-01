-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Returns
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {s : ℕ} {B : Base}

/-- Equality in the common refinement of the partitions. -/
def same (F : Family s) (n m : ℤ) : Prop :=
  ∀ j, (F j).r n m

def weightedClass (F : Family s) (w : ℕ → ℂ) (t : ℤ) : ℕ → ℂ :=
  mean fun n => if same F t n then w n else 0

def small (F : Family s) (m : ℕ) (n : ℤ) : Prop :=
  ∃ j, classFreq (F j) (classAt (F j) n) < 1 / ((m : ℝ)+1)

def rare (P : Partitions s B) (m : ℕ) : Set B.Ω :=
  {b | small (P.part b) m 0}

def discarded (F : Family s) (m : ℕ) : ℕ → ℝ :=
  proportion (fun n => small F m n)

def truncated {F : Family s} (w : ℕ → ℂ) (a : Assignment F disk) (m : ℕ) : ℕ → ℂ :=
  mean (fun n => if small F m n then 0 else w n * reading a n)

def forecast (P : Partitions s B) (m : ℕ) : B.Ω → ℝ :=
  condExp (MeasurableSpace.invariants B.S) B.μ ((rare P m).indicator (fun _ => (1 : ℝ)))

/-- A moving setoid is coded by the graph of each of its classes. -/
abbrev Label := ℤ → Bool

def slide (z : Label) : Label := fun i => z (i+1)

def freq (z : Label) : ℕ → ℝ := proportion fun n => z n = true

def good (m : ℕ) : Set Label :=
  {z | 1 / ((m : ℝ)+1) ≤ liminf (freq z) atTop}

def classWord (R : Setoid ℤ) (t : ℤ) : Label :=
  fun i => decide (R.r t i)

def common (F : Family s) : Setoid ℤ where
  r := same F
  iseqv := ⟨fun n j => (F j).refl n,fun h j => (F j).symm (h j),
    fun h h' j => (F j).trans (h j) (h' j)⟩

end StationaryWords.Returns.Classes
