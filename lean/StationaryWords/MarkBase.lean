-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MarkRoof
public import StationaryWords.MarkSpan
public import StationaryWords.MarkDuration
public import StationaryWords.TrackClock
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace Markers

variable {b : Schedule} {l i : ℕ} {s : Residues}

theorem duration_bounds (b : Schedule) (s : Residues) (n : ℕ) :
    n ≤ duration b s n ∧ duration b s n ≤ 2*n := by
  induction n with
  | zero => simp [duration]
  | succ n ih =>
    have hp := Suspension.height_pos b (rotate^[n] s)
    have hu := Suspension.height_le b (rotate^[n] s)
    unfold duration at *
    rw [Finset.sum_range_succ]
    omega

theorem length_bounds (b : Schedule) (i : ℕ) :
    span (b.l i) ≤ length b i ∧ length b i ≤ 2*span (b.l i) := by
  unfold length
  have := duration_bounds b (fun _ => 0) (span (b.l i)-1)
  have := (span_spec (b.l i)).1
  omega

theorem length_sq (b : Schedule) (i : ℕ) :
    0 < length b i ∧ period (b.l i+1) ≤ (2*length b i)^2 ∧
      (length b i)^2 ≤ period (b.l i+1) := by
  obtain ⟨hl,hu⟩ := length_bounds b i
  rw [← (span_spec (b.l i)).2.2.2]
  exact ⟨(span_spec _).1.trans_le hl,Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hl) _,
    Nat.pow_le_pow_left hu _⟩

theorem span_mod (hs : coherent s) (l n : ℕ) :
    rotate^[n] s (l+1) % span l = (s (l+1) % span l + n) % span l := by
  rw [hs.rotate_iterate (by omega), Nat.mod_mod_of_dvd _ (span_spec l).2.2.1,
    Nat.mod_add_mod]

theorem next_length (hb : Interleaved b) (hs : coherent s)
    (hc : s (b.l i+1) % span (b.l i) = 0) :
    length b i ≤ duration b s (span (b.l i)) ∧
    duration b s (span (b.l i)) ≤ length b i + 1 := by
  let n := span (b.l i) - 1
  obtain ⟨hpos, hd, hd', _⟩ := span_spec (b.l i)
  have he : duration b s n = duration b (fun _ => 0) n := by
    apply Finset.sum_congr rfl
    intro m hm
    have : m < span (b.l i) - 1 := Finset.mem_range.mp hm
    exact roof_equal hb hs hc hd hd' (by omega)
  have hn : n+1 = span (b.l i) := Nat.sub_add_cancel hpos
  have he' : duration b s (span (b.l i)) =
      duration b (fun _ => 0) n + height b (rotate^[n] s) := by
    rw [← hn, ← he, duration, duration, Finset.sum_range_succ]
  rw [he']
  change duration b (fun _ => 0) n + 1 ≤ _ ∧ _ ≤ duration b (fun _ => 0) n + 1 + 1
  have := Suspension.height_pos b (rotate^[n] s)
  have := Suspension.height_le b (rotate^[n] s)
  omega

theorem first_return (hb : Interleaved b) {x : Base} (hs : coherent x.1)
    (hc : starts (b.l i) x) :
    ∃ d, length b i ≤ d ∧ d ≤ length b i+1 ∧ starts (b.l i) ((up b)^[d] x) ∧
      ∀ n : ℕ, 0 < n → n < d → ¬ starts (b.l i) ((up b)^[n] x) := by
  rcases x with ⟨s,h⟩
  obtain ⟨rfl : h = 0,hc⟩ := hc
  change coherent s at hs
  change s (b.l i+1) % span (b.l i) = 0 at hc
  obtain ⟨h₁,h₂⟩ := next_length hb hs hc
  obtain ⟨he, hn⟩ := bottom_return b s (span (b.l i))
  refine ⟨_,h₁,h₂,?_,?_⟩
  · rw [he]
    refine ⟨rfl,?_⟩
    change rotate^[span (b.l i)] s (b.l i+1) % span (b.l i) = 0
    rw [span_mod hs, hc, zero_add, Nat.mod_self]
  intro n hp hl h
  obtain ⟨m,hm,hm',hd⟩ := hn n hl h.1
  rw [hm'] at h
  have hz : rotate^[m] s (b.l i + 1) % span (b.l i) = 0 := h.2
  rw [span_mod hs, hc, zero_add, Nat.mod_eq_of_lt hm] at hz
  subst m
  simp [duration] at hd
  omega

theorem seek_bottom (b : Schedule) (l : ℕ) (hs : coherent s) :
    ∃ n ≤ 2 * span l, starts l ((up b)^[n] (s,0)) := by
  let m := span l - s (l+1) % span l
  have hm : m ≤ span l := Nat.sub_le _ _
  refine ⟨duration b s m, (duration_bounds b s m).2.trans (Nat.mul_le_mul_left _ hm), ?_⟩
  rw [(bottom_return b s m).1]
  refine ⟨rfl,?_⟩
  change rotate^[m] s (l+1) % span l = 0
  rw [span_mod hs, show s (l+1) % span l + m = span l from
    Nat.add_sub_of_le (Nat.mod_lt _ (span_spec l).1).le, Nat.mod_self]

theorem seek (b : Schedule) (l : ℕ) {x : Base} (hs : coherent x.1) (hx : x.2 < height b x.1) :
    ∃ n ≤ 2 * span l+1, starts l ((up b)^[n] x) := by
  rcases x with ⟨s,h⟩
  change coherent s at hs
  change h < height b s at hx
  by_cases h0 : h = 0
  · subst h
    obtain ⟨n,hn,he⟩ := seek_bottom b l hs
    exact ⟨n,by omega,he⟩
  have hr : coherent (rotate s) := Suspension.Return.coherent_rotate hs 1
  obtain ⟨n,hn,he⟩ := seek_bottom b l hr
  have hl := Suspension.height_le b s
  have hu : up b (s,h) = (rotate s,0) := ite_eq_right (by change ¬ h+1 < height b s; omega)
  exact ⟨n+1,by omega,by rwa [Function.iterate_succ_apply,hu]⟩

end Markers

end StationaryWords.Shift
