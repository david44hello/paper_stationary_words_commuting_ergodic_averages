-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FaceData
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

abbrev Monomial := List (ℤ × Bool)

def letter (v : ℤ × Bool) (z : Seq) : ℂ := if v.2 then star (z v.1) else z v.1

def monoValue (l : Monomial) (z : Seq) : ℂ := (l.map (fun v => letter v z)).prod

theorem continuous_monoValue (l : Monomial) : Continuous (monoValue l) := by
  induction l with
  | nil => exact continuous_const (y := (1:ℂ))
  | cons v l ih =>
    have hl : Continuous (letter v) := by
      unfold letter
      cases v.2 <;> simp <;> fun_prop
    exact hl.mul ih

def monoTest (R : ℝ) (l : Monomial) : C(Word R,ℂ) :=
  ⟨fun z => monoValue l (raw z), (continuous_monoValue l).comp (by unfold raw; fun_prop)⟩

def monoSeq (l : Monomial) (c : Seq) : Seq := fun n => monoValue l (shift n c)

theorem continuous_monoSeq (l : Monomial) : Continuous (monoSeq l) :=
  continuous_pi fun n => (continuous_monoValue l).comp (continuous_pi fun j => continuous_apply (n+j))

end StationaryWords.Words.Grids
