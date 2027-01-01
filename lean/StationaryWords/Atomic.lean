-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.AtomicSpectrum
public import StationaryWords.AtomicConcentration
public import StationaryWords.AtomicFrequency
public import StationaryWords.AtomicUniformLaw
public import StationaryWords.AtomicHerglotz
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

theorem AtomicStarts.spectrum {a : Word} {p q : ℕ → ℕ} (ha : AtomicStarts p q a)
    (h : AtomicData p q) {ν : Law} (hν : Stationary ν) (hg : AtomicGeneric a ν)
    {ρ : ProbabilityMeasure Circle} (hm : AtomicMoments ν ρ)
    {ε : ℝ} (hε : (∑' i, (q i : ℝ)⁻¹) < ε / 4) : AtomicSpectrum ν ε := by
  have ht : 4 * atomicTail q 0 < ε := by
    simp [atomicTail]
    linarith
  obtain ⟨hd, he⟩ := atomic_concentration ρ (atomicLen q) h.len_pos (atomicTail q)
    h.tail_zero ε ht (ha.moment_lower h hν hg hm) (ha.negative_lower h hν hg hm)
  exact ⟨ρ, hd, he, hm⟩

/-- Theorem 5.7, including minimality, unique ergodicity and the mass at −1. -/
theorem atomic : Atomic := by
  intro ε hε _
  obtain ⟨p, q, h, hsum⟩ := atomic_exists_data hε
  obtain ⟨a, ha⟩ := h.exists_starts
  obtain ⟨ν, hν, hmin, hu, hK, hg⟩ := atomic_uniform_law a (ha.uniform h)
  obtain ⟨ρ, hm⟩ := atomic_herglotz ν hν
  exact ⟨ν, hν, hmin, hu, ha.spectrum h hν hg hm hsum, ha.support_cancels h hν hK⟩

end StationaryWords.Shift
