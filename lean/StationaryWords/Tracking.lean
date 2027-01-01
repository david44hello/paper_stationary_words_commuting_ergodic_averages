-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TrackGood
public import StationaryWords.TrackLocal
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical

theorem schedule_index {b : Schedule} (hb : Interleaved b) (i : ℕ) :
    i ≤ b.r i ∧ b.r i < b.l i ∧ b.l i ≤ period (b.l i) := by
  have hr : StrictMono b.r := by
    apply strictMono_nat_of_lt_succ
    intro n
    have := hb n
    omega
  refine ⟨hr.id_le i, by have := hb i; omega, ?_⟩
  let j := b.l i
  change j ≤ 2 ^ (2 ^ ((j+1) * 2^(j+4)) : ℕ)
  exact le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))

theorem track_local {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hm : Model σ b g) {d : ℕ} {F : State → Fin d} {δ : ℝ} (hd : 0 < δ)
    {A G : Set State} (hA : ∀ᵐ p ∂law b σ, p ∈ A) (hG : MeasurableSet G)
    (hδ : (law b σ).real Gᶜ < δ/8) {B : ℕ} (hf : Track.Local F G B) :
    ∀ᶠ i in atTop, let j := b.l i
    ∃ D : Finset State, (↑D : Set State) ⊆ A ∧ D.card ≤ 2 ^ (4 * 2 ^ j) ∧
      ∃ E : Set State, MeasurableSet E ∧ 1 - δ ≤ (law b σ).real E ∧
        ∀ x ∈ E, ∃ z ∈ D, ∀ L M : ℕ, period j ^ 2 ≤ L → 2*L ≤ M → M ^ 2 ≤ period (j+1) →
          (((Finset.Icc L M).filter fun n =>
            F ((T b g)^[n] x) ≠ F ((T b g)^[n] z)).card : ℝ) ≤ δ * (M-L+1 : ℕ) := by
  have hb := hm.2.1
  filter_upwards [Track.large_retained hm hd hA hG hδ, tracking_size hb B,
    tracking_speed hb (show 0 < δ/8 by positivity), eventually_ge_atTop B] with i hi hs hv hiB
  obtain ⟨E,hE,hμ,ha,hr⟩ := hi
  obtain ⟨D,hD,hc,hcode⟩ := tracking_selection (Track.encode b g i B) E
  refine ⟨D,hD.trans ha,hc.trans ((Track.size b i B).le.trans hs),E,hE,hμ,?_⟩
  intro p hp
  obtain ⟨q,hq,he⟩ := hcode p hp
  obtain ⟨cp,wp,ep⟩ := hr p hp
  obtain ⟨cq,wq,eq⟩ := hr q (hD hq)
  refine ⟨q,hq,?_⟩
  intro L M hL hM hM'
  obtain ⟨h₁,h₂,h₃⟩ := schedule_index hb i
  have h₄ : period (b.l i) ≤ period (b.l i) ^ 2 := Nat.le_self_pow (by decide) _
  have hi' : i ≤ M+1 := by omega
  exact Track.interval_distance hb hm.2.2 (by omega : B ≤ b.r i + 1) hf cp cq wp wq
    he hd hv hL hM hM' (ep _ hi') (eq _ hi')

/-- Lemma 5.1. A single set of at most the stated size covers all
admissible intervals, with representatives chosen from any conull set. -/
theorem tracking : Tracking := by
  intro σ b g hm d F hF δ hd _ A hA
  have := (construction.2 σ b g hm).1
  obtain ⟨G,B,hG,hμ,hf⟩ := tracking_local (μ := law b σ) hF (show 0 < δ/8 by positivity)
  exact track_local hm hd hA hG hμ (B := B) hf

end StationaryWords.Shift
