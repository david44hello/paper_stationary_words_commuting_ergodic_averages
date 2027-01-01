-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Cross

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

/-! The deterministic part of Theorem 3.2, lines 276–305. -/

variable {k q : ℕ} {b : Lines k} {A : Sites k} {u v : Site k} {c d n m : ℤ}

/-- Intersection of line `i` with layer `c`. -/
private def linePoint (b : Lines k) (c : ℤ) (i : Fin k) : Site k :=
  vertex (b i) (c - layer (b i)) i

/-- The lower bound on an occupied slice exhausts the image of the lines,
so the equality clause of the layer condition applies. -/
private theorem occupied_slice (h : LayerCondition q A) (hon : ∀ t ∈ A, OnLines b t)
    {t : Site k} (ht : t ∈ A) :
    slice A (layer t) = Finset.univ.image (linePoint b (layer t)) ∧
      IsCorner q (Finset.univ.image (linePoint b (layer t))) := by
  have hsub : slice A (layer t) ⊆ Finset.univ.image (linePoint b (layer t)) := by
    intro x hx
    obtain ⟨hxA, hxl⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, r, rfl⟩ := hon x hxA
    rw [layer_vertex] at hxl
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [linePoint, ← hxl, add_sub_cancel_left]
  obtain ⟨hlo, hcorner⟩ := h.2 t ht
  have hhi : (Finset.univ.image (linePoint b (layer t))).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have he := Finset.eq_of_subset_of_card_le hsub (hhi.trans hlo)
  refine ⟨he, ?_⟩
  rw [← he]
  exact hcorner (le_antisymm ((Finset.card_le_card hsub).trans hhi) hlo)

private theorem linePoint_mem (hc : Finset.univ.image (linePoint b c) = corner u n)
    (i : Fin k) : linePoint b c i ∈ corner u n := by
  rw [← hc]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Pair the two layers along line `i`. Only coordinate `i` changes, so
each other coordinate at level `c` occurs in the corner at level `d`. -/
private theorem off_axis_coord (hd : Finset.univ.image (linePoint b d) = corner v m)
    (c : ℤ) {a i : Fin k} (hai : a ≠ i) :
    linePoint b c i a = v a ∨ linePoint b c i a = v a + m := by
  have he : linePoint b c i a = linePoint b d i a := by
    simp [linePoint, vertex, axis, hai]
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (linePoint_mem hd i)
  rw [he, ← hj]
  by_cases haj : a = j <;> simp [vertex, axis, haj]

/-- At least two vertices have value `u a`. At most one is the point on
line `a`, so one copy of this value survives in the second layer. -/
private theorem start_coord (hk : 3 ≤ k) (hn : n ≠ 0)
    (hc : Finset.univ.image (linePoint b c) = corner u n)
    (hd : Finset.univ.image (linePoint b d) = corner v m) (a : Fin k) :
    u a = v a ∨ u a = v a + m := by
  have hother : ∃ i, a ≠ i ∧ vertex u n i ≠ linePoint b c a := by
    obtain ⟨i, j, hai, haj, hij⟩ := two_other_indices hk a
    by_cases hi : vertex u n i = linePoint b c a
    · exact ⟨j, haj, fun hj => hij (vertex_injective u hn (hi.trans hj.symm))⟩
    · exact ⟨i, hai, hi⟩
  obtain ⟨i, hai, hi⟩ := hother
  have hmem : vertex u n i ∈ Finset.univ.image (linePoint b c) := by
    rw [hc]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmem
  have hal : a ≠ l := by
    rintro rfl
    exact hi hl.symm
  have hval := off_axis_coord hd c hal
  rw [hl] at hval
  simpa [vertex, axis, hai] using hval

/-- Different starts in a coordinate would force both surviving values
to be exceptional in the opposite layer, reversing the allowed step. -/
private theorem common_start (hk : 3 ≤ k) (hq : 3 ≤ q)
    (hn : Allowed q n) (hm : Allowed q m)
    (hc : Finset.univ.image (linePoint b c) = corner u n)
    (hd : Finset.univ.image (linePoint b d) = corner v m) : u = v := by
  funext a
  by_contra ha
  have huv := (start_coord hk (allowed_ne_zero hq hn) hc hd a).resolve_left ha
  have hvu := (start_coord hk (allowed_ne_zero hq hm) hd hc a).resolve_left (Ne.symm ha)
  exact allowed_not_opposite hq hn hm (by omega)

/-- With the same start and different steps, the exceptional coordinate
of the point on line `i` has to be `i` itself. -/
private theorem concurrent_of_layers (hn : n ≠ 0) (hnm : n ≠ m)
    (hc : Finset.univ.image (linePoint b c) = corner u n)
    (hd : Finset.univ.image (linePoint b d) = corner u m) : Concurrent b u := by
  intro i
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (linePoint_mem hc i)
  have hji : j = i := by
    by_contra hji
    have hval := off_axis_coord hd c hji
    rw [← hj] at hval
    simp [vertex, axis, hn, hnm] at hval
  subst j
  apply (axialKey_eq_iff _ _ _).mp
  rw [← axialKey_vertex u i n, hj]
  exact axialKey_vertex _ _ _

/-- Under the layer condition, the covering lines are concurrent and the
set consists of whole allowed corners based at their common point. -/
theorem lines_rigid {k q : ℕ} (hk : 3 ≤ k) (hq : k ≤ q) (A : Sites k) (b : Lines k)
    (h : LayerCondition q A) (hon : ∀ t ∈ A, OnLines b t) :
    ∃ u, Concurrent b u ∧ Whole q u A := by
  obtain ⟨t, ht, s, hs, hts⟩ := h.1
  obtain ⟨htSlice, u, n, hn, hc⟩ := occupied_slice h hon ht
  have layers (x : Site k) (hx : x ∈ A) :
      ∃ m, Allowed q m ∧ slice A (layer x) = corner u m ∧
        Finset.univ.image (linePoint b (layer x)) = corner u m := by
    obtain ⟨hxSlice, v, m, hm, hd⟩ := occupied_slice h hon hx
    have huv := common_start hk (hk.trans hq) hn hm hc hd
    subst v
    exact ⟨m, hm, hxSlice.trans hd, hd⟩
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨m, _, hsm, hd⟩ := layers s hs
    have hnm : n ≠ m := by
      intro he
      have hmem : t ∈ slice A (layer s) := by
        rw [hsm, ← he, ← hc, ← htSlice]
        exact Finset.mem_filter.mpr ⟨ht, rfl⟩
      exact hts (Finset.mem_filter.mp hmem).2
    exact concurrent_of_layers (allowed_ne_zero (hk.trans hq) hn) hnm hc hd
  · intro x hx
    obtain ⟨m, hm, hxm, _⟩ := layers x hx
    refine ⟨⟨m, hm⟩, ?_⟩
    change x ∈ corner u m ∧ corner u m ⊆ A
    rw [← hxm]
    exact ⟨Finset.mem_filter.mpr ⟨hx, rfl⟩, Finset.filter_subset _ _⟩

end StationaryWords.Fields
