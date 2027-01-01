-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Markers
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Markers

theorem cover_of_bounded_wait_pos {c : Word} {m K : ℕ}
    (hm : 0 < m)
    (hh : ∀ t : ℤ, ∃ n : ℕ, n ≤ K ∧ c (t+n) = true)
    (hg : ∀ t : ℤ, c t = true → gap m c t) :
    spaced m c := by
  intro t
  refine ⟨?_, hg t⟩
  have hex : ∃ k : ℕ, c (t - (k : ℤ)) = true := by
    obtain ⟨n, hn, hcut⟩ := hh (t - (K : ℤ))
    refine ⟨K - n, ?_⟩
    rw [show t - ((K - n : ℕ) : ℤ) = t - (K : ℤ) + (n : ℤ) by omega]
    exact hcut
  let k := Nat.find hex
  have hk : c (t - (k : ℤ)) = true := Nat.find_spec hex
  by_cases hk0 : k = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simpa [hk0] using hk
  obtain ⟨d, hmd, hdm, hd, _⟩ := hg _ hk
  have hkd : k ≤ d := by
    by_contra h
    have hcloser : c (t - ((k - d : ℕ) : ℤ)) = true := by
      rw [show t - ((k - d : ℕ) : ℤ) = t - (k : ℤ) + (d : ℤ) by omega]
      exact hd
    have hmin : k ≤ k - d := Nat.find_min' hex hcloser
    omega
  refine ⟨d - k, by omega, ?_⟩
  rw [show t + ((d - k : ℕ) : ℤ) = t - (k : ℤ) + (d : ℤ) by omega]
  exact hd

end StationaryWords.Shift
