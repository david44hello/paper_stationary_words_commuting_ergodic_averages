-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Markers
public import StationaryWords.Suspension
public import StationaryWords.Odometer
public import StationaryWords.Schedule
public import StationaryWords.NameOrbit
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal
namespace Markers
end Markers
open Markers

private theorem translate_pullback_ae {μ : Measure State} {U : State → State}
    (hU : MeasurePreserving U μ μ) {P : State → Prop}
    (hP : ∀ᵐ p ∂μ, P p) :
    ∀ᵐ p ∂μ, P (U p) := by
  have hmap : ∀ᵐ p ∂μ.map U, P p := by
    rw [hU.map_eq]
    exact hP
  exact ae_of_ae_map hU.measurable.aemeasurable hmap

private theorem translate_iterate_ae {μ : Measure State} {U : State → State}
    (N : State → Word) (z : ℤ) (hU : MeasurePreserving U μ μ)
    (h : ∀ᵐ p ∂μ, ∀ r : ℤ, N (U p) r = N p (z + r)) :
    ∀ᵐ p ∂μ, ∀ (n : ℕ) (r : ℤ),
      N (U^[n] p) r = N p ((n : ℤ) * z + r) := by
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero =>
    exact Eventually.of_forall fun p r => by simp
  | succ n ih =>
    filter_upwards [translate_pullback_ae hU ih, h] with p hi hp
    intro r
    rw [Function.iterate_succ_apply, hi r, hp]
    apply congrArg (N p)
    rw [Nat.cast_succ]
    ring

theorem translate_name {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hm : Model σ b g) {F : State → Bool} (hF : Measurable F) :
    ∀ᵐ p ∂law b σ, ∀ t r : ℤ,
      name b g F (if 0 ≤ t then (T b g)^[t.toNat] p else (Tback b g)^[(-t).toNat] p) r =
        name b g F p (t+r) := by
  have hT := Suspension.T_preserving b g hm.1
  have hB := Suspension.Tback_preserving b g hm.1
  have hinv := Suspension.ae_inverse b g hm.1
  have hleft : ∀ᵐ p ∂law b σ, Tback b g (T b g p) = p :=
    hinv.mono fun _ h => h.1
  have hs := (names_shift_ae hT hB hleft hF).2.1
  have hpos : ∀ᵐ p ∂law b σ, ∀ r : ℤ,
      name b g F (T b g p) r = name b g F p (1 + r) := by
    filter_upwards [hs] with p hp
    intro r
    rw [hp, S_apply]
  have hneg : ∀ᵐ p ∂law b σ, ∀ r : ℤ,
      name b g F (Tback b g p) r = name b g F p (-1 + r) := by
    filter_upwards [translate_pullback_ae hB hpos, hinv] with p hp hi
    intro r
    have he := hp (-1 + r)
    rw [hi.2, show (1 : ℤ) + (-1 + r) = r by omega] at he
    exact he.symm
  have hf := translate_iterate_ae (name b g F) 1 hT hpos
  have hb := translate_iterate_ae (name b g F) (-1) hB hneg
  filter_upwards [hf, hb] with p hforward hbackward
  intro t r
  by_cases ht : 0 ≤ t
  · rw [if_pos ht, hforward t.toNat r, mul_one, Int.toNat_of_nonneg ht]
  · rw [if_neg ht, hbackward (-t).toNat r, mul_neg_one,
      Int.toNat_of_nonneg (show 0 ≤ -t by omega), neg_neg]

end StationaryWords.Shift
