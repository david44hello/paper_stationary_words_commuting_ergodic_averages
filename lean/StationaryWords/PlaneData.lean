-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
open ProbabilityTheory

variable {k q : ℕ}

abbrev PlaneTuple (k : ℕ) := Fin k → Plane
abbrev Env (k : ℕ) := Increments k × PlaneTuple k × Axes k

def sampleLaw (k : ℕ) (π : Measure Plane) : Measure (PlaneTuple k) :=
  Measure.infinitePi (fun _ => π)

def envLaw (ρ : Measure (Increments k)) (π : Measure Plane) : Measure (Env k) :=
  ρ.prod ((sampleLaw k π).prod (axesLaw k))

def translateAxes (v : Site k) (D : Axes k) : Axes k :=
  fun p => D (p.1, p.2 + Function.update v p.1 0)

def moveFields (d : Fin k → ℤ) (v : Site k) (x : PlaneTuple k) : PlaneTuple k :=
  fun i => planeShift (form d v,1) (x i)

def evolve (d : Fin k → ℤ) (s : Env k) : Env k :=
  (next s.1, moveFields d (s.1 0) s.2.1, translateAxes (s.1 0) s.2.2)

def value (s : Env k) : ℝ :=
  axialProduct s.2.2 0 * ∏ i, sign (s.2.1 i 0)

def signal (d : Fin k → ℤ) (n : ℕ) (s : Env k) : ℝ :=
  axialProduct s.2.2 (walk s.1 n) * ∏ i, sign (s.2.1 i (form d (walk s.1 n), n))

def masked (q : ℕ) (s : ZMod q × Env k) : ℝ :=
  if s.1 = 1 then value s.2 else 0

def rot (q : ℕ) (d : Fin k → ℤ) : ZMod q × Env k → ZMod q × Env k :=
  Prod.map (fun a => a + 1) (evolve d)

def rawcorr (π : Measure Plane) (t : ℤ × ℤ) : ℝ :=
  ∫ x, sign (x 0) * sign (x t) ∂π

def mean (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, u n) / N

end StationaryWords.Fields.Planes
