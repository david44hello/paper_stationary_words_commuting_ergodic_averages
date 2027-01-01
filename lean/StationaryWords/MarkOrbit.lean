-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MarkBase
public import StationaryWords.CoverPositive
public import StationaryWords.MarkTranslate
public import StationaryWords.MarkFlip
public import StationaryWords.TileSpaced
public import StationaryWords.OddLaw
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace Markers

variable {σ : Measure Residues} {b : Schedule} {g : Waves} {i k : ℕ}

def atTime (b : Schedule) (g : Waves) (p : State) (t : ℤ) :=
  if 0 ≤ t then (T b g)^[t.toNat] p else (Tback b g)^[(-t).toNat] p

theorem ae_times (hm : Model σ b g) {P : State → Prop}
    (hp : ∀ᵐ p ∂law b σ, P p) :
    ∀ᵐ p ∂law b σ, ∀ t : ℤ, P (atTime b g p t) := by
  rw [ae_all_iff]
  intro t
  unfold atTime
  split
  · exact ((Suspension.T_preserving b g hm.1).iterate t.toNat).quasiMeasurePreserving.ae hp
  · exact ((Suspension.Tback_preserving b g hm.1).iterate (-t).toNat).quasiMeasurePreserving.ae hp

theorem valid_base (hm : Model σ b g) :
    ∀ᵐ p ∂law b σ, coherent p.1.1 ∧ p.1.2 < height b p.1.1 := by
  rw [law_eq]
  exact (Measure.quasiMeasurePreserving_fst (ν := Walks.fair ℤ)).ae
    (Suspension.ae_valid b hm.1)

theorem tick_measurable (l : ℕ) : Measurable (tick l) := by
  let f : ℕ × ℕ → Bool := fun z => decide (z.2 = 0 ∧ z.1 % span l = 0)
  have he : tick l = (f ∘ fun p : State => (p.1.1 (l+1),p.1.2)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [tick, Function.comp_apply, f, decide_eq_true_eq]
    rfl
  rw [he]
  exact (measurable_of_countable f).comp
    (((measurable_pi_apply (l+1)).comp measurable_fst.fst).prodMk measurable_fst.snd)

theorem read_at (F : State → Bool) (p : State) (t : ℤ) :
    name b g F p t = F (atTime b g p t) := by
  unfold name atTime
  split <;> rfl

theorem tick_iff (l : ℕ) (p : State) : tick l p = true ↔ starts l p.1 := by
  simp only [tick, decide_eq_true_eq]

theorem cuts_measurable (hm : Model σ b g) (i : ℕ) : Measurable (cuts b g i) := by
  obtain ⟨_,hp,hb,hi⟩ := Suspension.automorphism b g hm.1
  exact (names_shift_ae hp hb (hi.mono fun _ h => h.1) (tick_measurable _)).1

theorem forward_ticks (hm : Model σ b g) (i : ℕ) :
    ∀ᵐ p ∂law b σ, ∀ t : ℤ, ∀ n : ℕ,
      cuts b g i p (t+n) = true ↔ starts (b.l i) ((up b)^[n] (atTime b g p t).1) := by
  filter_upwards [translate_name hm (tick_measurable (b.l i))] with p hp
  intro t n
  unfold cuts
  rw [← hp t n]
  change name b g (tick (b.l i)) (atTime b g p t) (n:ℤ) = true ↔ _
  simp only [name, Int.natCast_nonneg, ite_true, Int.toNat_natCast, tick_iff,
    Suspension.Signs.iterate_T]

theorem spacing (hm : Model σ b g) (i : ℕ) :
    ∀ᵐ p ∂law b σ, spaced (length b i) (cuts b g i p) := by
  filter_upwards [ae_times hm (valid_base hm), forward_ticks hm i] with p hv ht
  refine cover_of_bounded_wait_pos (K := 2 * span (b.l i)+1) (length_sq b i).1 ?_ ?_
  · intro t
    obtain ⟨n,hn,h⟩ := seek b (b.l i) (hv t).1 (hv t).2
    exact ⟨n,hn,(ht t n).mpr h⟩
  intro t hc
  rw [cuts,read_at] at hc
  have hs : starts (b.l i) (atTime b g p t).1 := (tick_iff _ _).mp hc
  obtain ⟨d,hd,hu,hn,hf⟩ := first_return hm.2.1 (hv t).1 hs
  refine ⟨d,hd,hu,(ht t d).mpr hn,?_⟩
  intro n hp hl
  exact Bool.eq_false_iff.mpr (fun h => hf n hp hl ((ht t n).mp h))

theorem tick_nested {p : State} (hs : coherent p.1.1) (hj : i < k) (h : tick k p = true) :
    tick i p = true := by
  rw [tick_iff] at h ⊢
  have hd := (span_spec i).2.2.1.trans ((nested_periods hj).trans (span_spec k).2.1)
  refine ⟨h.1,?_⟩
  rw [← hs.reduce (by omega : 1 ≤ i+1) (by omega : i+1 ≤ k+1),
    Nat.mod_mod_of_dvd _ (span_spec i).2.2.1, ← Nat.mod_mod_of_dvd _ hd, h.2, Nat.zero_mod]

theorem nested (hm : Model σ b g) (hik : i < k) :
    ∀ᵐ p ∂law b σ, ∀ t, cuts b g k p t = true → cuts b g i p t = true := by
  have hl : StrictMono b.l := by
    apply strictMono_nat_of_lt_succ
    intro j
    have := hm.2.1 j
    have := hm.2.1 (j+1)
    omega
  filter_upwards [ae_times hm (valid_base hm)] with p hp
  intro t
  rw [cuts, cuts, read_at, read_at]
  exact tick_nested (hp t).1 (hl hik)

theorem flip_cuts (b : Schedule) (g : Waves) (i : ℕ) (p : State) :
    cuts b g i (flip p) = cuts b g i p := by
  have hf : Function.Commute (T b g) flip := fun _ => rfl
  have hb : Function.Commute (Tback b g) flip := fun _ => rfl
  funext t
  unfold cuts name
  split
  · rw [hf.iterate_left]; rfl
  · rw [hb.iterate_left]; rfl

theorem tile_cuts (hm : Model σ b g) (i : ℕ) :
    ∀ᵐ p ∂law b σ, TileCuts (length b i) (fun _ => univ) (cuts b g i p) (cuts b g i p) :=
  (spacing hm i).mono fun _ hp => tileCuts_of_spaced hp

end Markers

end StationaryWords.Shift
