-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Rank

@[expose] public section
noncomputable section

namespace StationaryWords.Words

open Filter MeasureTheory
open scoped Topology ENNReal

universe u

/-- General nonergodic Birkhoff, in its convergence form. No invertibility or
ergodicity is required. This formulation uses the conventional 0,…,N−1 times. -/
def NonergodicBirkhoff : Prop :=
  ∀ {Z : Type u} [MeasurableSpace Z] (ν : Measure Z) (T : Z → Z) (f : Z → ℂ),
    IsProbabilityMeasure ν → MeasurePreserving T ν ν → Integrable f ν →
    ∀ᵐ z ∂ν, ∃ l : ℂ,
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f (T^[n] z)) / (N : ℂ)) atTop (𝓝 l)

namespace StationaryTests

theorem sum_pos {E : Type*} [AddCommMonoid E] (F : ℕ → E) (N : ℕ) :
    (∑ n ∈ Finset.range N, F (n + 1)) = ∑ n ∈ Finset.Icc 1 N, F n := by
  apply Finset.sum_bij (fun n _ => n + 1)
  · simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  · intros
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

theorem shift_iterate {A : Type*} (z : ℤ → A) (n : ℕ) :
    (shift 1)^[n] z = shift n z := by
  induction n with
  | zero =>
    funext t
    change z t = z (0 + t)
    rw [zero_add]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    simp [shift, add_assoc]

theorem continuous_shift {A : Type*} [TopologicalSpace A] (t : ℤ) :
    Continuous (shift (A := A) t) :=
  continuous_pi fun j => continuous_apply (t + j)

theorem reindex {R : ℝ} (f : C(Word R, ℂ)) (z : Word R) (N : ℕ) :
    (∑ n ∈ Finset.range N, f (shift 1 ((shift 1)^[n] z))) / (N : ℂ) =
      avg (testSeq f z) N := by
  have he (n : ℕ) : shift 1 ((shift 1)^[n] z) = shift (↑(n + 1 : ℕ)) z := by
    simpa only [Function.iterate_succ_apply'] using shift_iterate z (n + 1)
  simp only [he]
  exact congrArg (fun s : ℂ => s / (N : ℂ)) (sum_pos (fun n => f (shift n z)) N)

end StationaryTests

/-- The Borel full sets in 6.4 use the forward shift for both stationary laws.
Applying Birkhoff to f ∘ S implements the positive-prefix convention exactly. -/
theorem stationaryTests_of_birkhoff (birkhoff : NonergodicBirkhoff.{0}) :
    claimStationaryTests := by
  apply stationaryTests_of_ae
  intro R ν f hν
  let _ := hν.1
  have hf : Continuous (fun z : Word R => f (shift 1 z)) :=
    f.continuous.comp (StationaryTests.continuous_shift 1)
  have hi := hf.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  filter_upwards [birkhoff ν (shift 1) (fun z => f (shift 1 z)) hν.1 hν.2 hi] with z hz
  simpa only [Converges, StationaryTests.reindex] using hz

end StationaryWords.Words
