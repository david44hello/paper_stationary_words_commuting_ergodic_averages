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

private theorem coherent_zero : coherent (fun _ => 0) := by
  refine ⟨rfl, fun j _ => ⟨odometer_period_pos j, Nat.zero_mod _⟩⟩

private theorem r_strictMono {b : Schedule} (hb : Interleaved b) : StrictMono b.r := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h1 := (hb k).2.1
  have h2 := (hb k).2.2.1
  omega

private theorem r_add_one_le_l {b : Schedule} (hb : Interleaved b) {k i : ℕ} (hk : k ≤ i) :
    b.r k + 1 ≤ b.l i := by
  have hm := r_strictMono hb
  have h1 : b.r k ≤ b.r i := hm.monotone hk
  have h2 := (hb i).2.1
  omega

private theorem l_add_one_le_r {b : Schedule} (hb : Interleaved b) {k i : ℕ} (hk : i < k) :
    b.l i + 1 ≤ b.r k := by
  have hm := r_strictMono hb
  have h1 : b.r (i + 1) ≤ b.r k := hm.monotone hk
  have h2 := (hb i).2.2.1
  omega

private theorem s_zero_below {s : Residues} (hs : coherent s) {l : ℕ}
    (hc : s (l + 1) % span l = 0) (hd : period l ∣ span l)
    {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ l) : s j = 0 := by
  have hdl : period j ∣ period l := odometer_period_dvd hjl
  have hds : period j ∣ span l := dvd_trans hdl hd
  have h1 : s j = s (l + 1) % period j := (hs.reduce hj1 (by omega)).symm
  rw [h1, ← Nat.mod_mod_of_dvd (s (l + 1)) hds, hc, Nat.zero_mod]

private theorem rotate_eq_below {s : Residues} (hs : coherent s) {l : ℕ}
    (hc : s (l + 1) % span l = 0) (hd : period l ∣ span l)
    {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ l) (n : ℕ) :
    rotate^[n] s j = rotate^[n] (fun _ => 0) j := by
  rw [hs.rotate_iterate hj1 n, coherent_zero.rotate_iterate hj1 n,
      s_zero_below hs hc hd hj1 hjl]

private theorem extra_iff_le {b : Schedule} (hb : Interleaved b) {i : ℕ}
    {s : Residues} (hs : coherent s) (hc : s (b.l i + 1) % span (b.l i) = 0)
    (hd : period (b.l i) ∣ span (b.l i)) {k : ℕ} (hk : k ≤ i) (n : ℕ) :
    extra (rotate^[n] s) (b.r k) ↔ extra (rotate^[n] (fun _ => 0)) (b.r k) := by
  have hr1 : 1 ≤ b.r k := (hb k).1
  have hrl : b.r k + 1 ≤ b.l i := r_add_one_le_l hb hk
  unfold extra
  rw [rotate_eq_below hs hc hd hr1 (by omega) n,
      rotate_eq_below hs hc hd (by omega) hrl n]

private theorem not_last_above {s : Residues} (hs : coherent s) {l : ℕ}
    (hc : s (l + 1) % span l = 0) (hd' : span l ∣ period (l + 1))
    {r : ℕ} (hr : l + 1 ≤ r) {n : ℕ} (hn : n + 1 < span l) :
    rotate^[n] s r ≠ period r - 1 := by
  intro hlast
  have hr1 : 1 ≤ r := by omega
  have hl1 : 1 ≤ l + 1 := by omega
  have hspan_dvd : span l ∣ period r := dvd_trans hd' (odometer_period_dvd hr)
  have hrot : rotate^[n] s r = (s r + n) % period r := hs.rotate_iterate hr1 n
  have hmod1 : rotate^[n] s r % span l = (s r + n) % span l := by
    rw [hrot, Nat.mod_mod_of_dvd _ hspan_dvd]
  have hsr_mod : s r % span l = 0 := by
    have hred : s r % period (l + 1) = s (l + 1) := hs.reduce hl1 hr
    rw [← Nat.mod_mod_of_dvd (s r) hd', hred, hc]
  have hlhs : (rotate^[n] s r + 1) % span l = (n + 1) % span l := by
    calc (rotate^[n] s r + 1) % span l
        = (rotate^[n] s r % span l + 1 % span l) % span l := Nat.add_mod _ _ _
      _ = ((s r + n) % span l + 1 % span l) % span l := by rw [hmod1]
      _ = (s r + n + 1) % span l := (Nat.add_mod (s r + n) 1 (span l)).symm
      _ = (s r % span l + (n + 1) % span l) % span l := by
          rw [Nat.add_assoc, Nat.add_mod (s r) (n + 1) (span l)]
      _ = (0 + (n + 1) % span l) % span l := by rw [hsr_mod]
      _ = (n + 1) % span l := by simp
  have hp_pos : 0 < period r := odometer_period_pos r
  have hrhs : (rotate^[n] s r + 1) % span l = 0 := by
    rw [hlast, Nat.sub_add_cancel hp_pos]
    exact Nat.mod_eq_zero_of_dvd hspan_dvd
  rw [hrhs, Nat.mod_eq_of_lt hn] at hlhs
  omega

private theorem not_extra_above {b : Schedule} (hb : Interleaved b) {i : ℕ}
    {s : Residues} (hs : coherent s) (hc : s (b.l i + 1) % span (b.l i) = 0)
    (hd' : span (b.l i) ∣ period (b.l i + 1))
    {k : ℕ} (hk : i < k) {n : ℕ} (hn : n + 1 < span (b.l i)) :
    ¬ extra (rotate^[n] s) (b.r k) := by
  intro hex
  exact not_last_above hs hc hd' (l_add_one_le_r hb hk) hn hex.1

theorem roof_equal {b : Schedule} (hb : Interleaved b) {i : ℕ}
    {s : Residues} (hs : coherent s) (hc : s (b.l i+1) % span (b.l i) = 0)
    (hd : period (b.l i) ∣ span (b.l i)) (hd' : span (b.l i) ∣ period (b.l i+1))
    {n : ℕ} (hn : n+1 < span (b.l i)) :
    height b (rotate^[n] s) = height b (rotate^[n] (fun _ => 0)) := by
  unfold height
  have hiff : (∃ k, extra (rotate^[n] s) (b.r k)) ↔
      (∃ k, extra (rotate^[n] (fun _ => 0)) (b.r k)) := by
    have hc0 : (fun _ : ℕ => 0) (b.l i + 1) % span (b.l i) = 0 := Nat.zero_mod _
    constructor
    · rintro ⟨k, hk⟩
      by_cases hki : k ≤ i
      · exact ⟨k, (extra_iff_le hb hs hc hd hki n).mp hk⟩
      · exact False.elim (not_extra_above hb hs hc hd' (Nat.lt_of_not_ge hki) hn hk)
    · rintro ⟨k, hk⟩
      by_cases hki : k ≤ i
      · exact ⟨k, (extra_iff_le hb hs hc hd hki n).mpr hk⟩
      · exact False.elim (not_extra_above hb coherent_zero hc0 hd' (Nat.lt_of_not_ge hki) hn hk)
  by_cases h : ∃ k, extra (rotate^[n] s) (b.r k)
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

end StationaryWords.Shift
