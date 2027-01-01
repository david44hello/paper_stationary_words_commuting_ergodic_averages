-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Replacement
public import StationaryWords.TileDistance
public import StationaryWords.TileExtremes
public import StationaryWords.PieceTile
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace Staging

variable {σ : Measure Residues} {b : Schedule} {g : Waves}

abbrev Reading.distribution (a : Reading σ b g) : Walks.Law :=
  (law b σ).map (name b g a.F)

/-- The two hits are measured against the old name, whereas the prefix
is the new distinguished tile. -/
structure Step (a a' : Reading σ b g) (j : ℕ) (δ : ℝ) : Prop where
  changed : (law b σ).real {p | a'.F p ≠ a.F p} ≤ 2 * δ^2
  family : a'.tiles = nextTiles a.tiles a.W (j+1) a'.m a.distribution δ
  finite : ∃ A xs V, FiniteTileStep a.tiles a.W (j+1) A a'.m
    a.distribution δ xs a'.W V
  pieces : ∃ (A : ℕ) (xs : List Word) (E : Set State), 0 < A ∧
    PieceMatches (j+1) A δ xs a'.W ∧ MeasurableSet E ∧ 1 - 2*δ ≤ (law b σ).real E ∧
    ∀ p ∈ E, ∃ x ∈ xs, ∀ N : ℕ, 2*A ≤ N → N ≤ a'.m →
      (((Finset.Icc A N).filter fun n : ℕ => name b g a.F p n ≠ x n).card : ℝ) ≤
        2*δ*(N-A+1:ℕ)
  hits : ∃ E : Set State, MeasurableSet E ∧ 1 - 2*δ ≤ (law b σ).real E ∧
    ∀ p ∈ E, ∀ y, wordWindow 1 a'.m y = a'.W → ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ n ≥ j, |corr y (name b g a.F p) n - s| ≤ 10*δ + 2/2^(j+1)

theorem length_tendsto (hb : Interleaved b) : Tendsto (Markers.length b) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨hr,hl,hp⟩ := schedule_index hb i
  have hs := Nat.le_of_dvd (span_spec (b.l i)).1 (span_spec (b.l i)).2.1
  exact hi.trans (hr.trans (hl.le.trans (hp.trans (hs.trans (Markers.length_bounds b i).1))))

theorem next_exists (hm : Model σ b g) (a : Reading σ b g)
    (j : ℕ) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/4) :
    ∃ a', Step a a' j δ := by
  obtain ⟨ν,hν,herg,hsym⟩ := name_factor hm a.obs
  have ht : ∀ᵐ p ∂law b σ, name b g a.F p ∈ tiledWords a.m a.tiles :=
    a.tiled.mono fun _ hp => ⟨_,hp⟩
  let η := δ / (100 * (((j+1:ℕ):ℝ) + 1))
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ δ := div_le_self hd.le (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) j)])
  have samples := eventually_tile_samples tracking hm a.obs hν herg ht (j+1) he (he'.trans_lt hd')
  have hpick := (Track.selected_tendsto hm.2.1).eventually
    (eventually_finite_piece_step a.pos hd (j+1) a.both a.mem a.symm hsym)
  have failed := (length_tendsto hm.2.1).eventually
    (eventually_tile_exceptions a.obs hν herg (j+1) hd)
  obtain ⟨i,hi,hbad,hn,hchoose,hj⟩ := (samples.and (failed.and
    (a.future.and (hpick.and (eventually_ge_atTop j))))).exists
  obtain ⟨xs,hxs,hne,htiled,hfreq,E,hE,hmass,hcover⟩ := hi
  have hμ : 1 - 2*δ ≤ (law b σ).real E := by linarith
  have hcov : ∀ p ∈ E, ∃ x ∈ xs, TracksSample (b.l i) (2*δ) (name b g a.F p) x := by
    intro p hp
    obtain ⟨x,hx,h⟩ := hcover p hp
    refine ⟨x,hx,fun L B hl hb hl' => (h L B hl hb hl').trans ?_⟩
    gcongr
  obtain ⟨Z,_,hZ,hgood⟩ := hbad
  obtain ⟨hM,hlo,hhi⟩ := Markers.length_sq b i
  obtain ⟨v,V,hv,hpiece⟩ := hchoose _ xs hlo hxs hne htiled
    (fun x hx => (hfreq x hx).through hhi)
  obtain ⟨R,hR⟩ := hv.blockRules
  let a' : Reading σ b g := {
    F := replaced a i R
    mark := Markers.tick (b.l i)
    m := Markers.length b i
    tiles := nextTiles a.tiles a.W (j+1) (Markers.length b i) ν δ
    W := v
    obs := replacement_odd hm hR
    measurable := Markers.tick_measurable _
    invariant := Markers.flip_cuts b g i
    future := (eventually_gt_atTop i).mono fun _ h => Markers.nested hm h
    pos := hM
    both := hv.both
    mem := hv.short.mem
    symm := hv.symmetric
    tiled := replacement_tiled hm hR hn
  }
  refine ⟨a', replacement_cost hm hR hv.cost hZ hgood, ?_, ?_, ?_, E,hE,hμ,?_⟩
  · change _ = nextTiles _ _ _ _ ((law b σ).map (name b g a.F)) _
    rw [← hν]
  · refine ⟨period (b.l i)^2,withNegatives xs,V,?_⟩
    unfold Reading.distribution
    rw [← hν]
    exact hv
  · refine ⟨period (b.l i)^2,withNegatives xs,E,pow_pos (odometer_period_pos _) _,
      hpiece,hE,hμ,?_⟩
    intro p hp
    obtain ⟨x,hx,hh⟩ := hcov p hp
    exact ⟨x,List.mem_append_left _ hx,fun N hl hu =>
      hh _ _ le_rfl hl ((Nat.pow_le_pow_left hu 2).trans hhi)⟩
  intro p hp y hy
  have hs : j ≤ period (b.l i)^2 := by
    obtain ⟨hr,hl,hp⟩ := schedule_index hm.2.1 i
    exact hj.trans (hr.trans (hl.le.trans (hp.trans (Nat.le_self_pow (by decide) _))))
  have ha : 0 < period (b.l i)^2 := pow_pos (odometer_period_pos _) _
  refine tile_extremes hd hs ha hv.short.matches_samples hy ?_ ?_
  · obtain ⟨x,hx,hmatch⟩ := hcov p hp
    exact ⟨x,hx,fun L B hL hB hle =>
      hmatch L B hL hB ((Nat.pow_le_pow_left hle 2).trans hhi)⟩
  · intro L B hL hB hLB x s hsg hx hy'
    exact tile_distance hL hB hLB hsg hd hx hy'

end Staging

end StationaryWords.Shift
