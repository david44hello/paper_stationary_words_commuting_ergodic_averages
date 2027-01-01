-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TrackDistance
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical

namespace Track

variable {b : Schedule} {g : Waves} {i B d : ℕ} {p q : State}
  {G : Set State} {F : State → Fin d}

/-- For both points the local reading is valid outside a small prefix error.
Each long subinterval occupies at least half its enclosing prefix. -/
theorem interval_distance (hb : Interleaved b) (hg : Ramps g) (hB : B ≤ b.r i+1)
    (hF : Local F G B) (hp : clockGood b i p) (hq : clockGood b i q)
    (wp : walkGood g (b.l i) p) (wq : walkGood g (b.l i) q)
    (he : encode b g i B p = encode b g i B q) {δ : ℝ} (hd : 0 < δ)
    (hη : 4*(b.l i:ℝ)/2^b.l i ≤ δ/8)
    {L M : ℕ} (hL : period (b.l i) ^ 2 ≤ L) (hM : 2*L ≤ M)
    (hM' : M^2 ≤ period (b.l i+1))
    (gp : ((misses (T b g) G p (M+1)).card : ℝ) ≤ δ/8 * (M+1 : ℕ))
    (gq : ((misses (T b g) G q (M+1)).card : ℝ) ≤ δ/8 * (M+1 : ℕ)) :
    (((Finset.Icc L M).filter fun n =>
      F ((T b g)^[n] p) ≠ F ((T b g)^[n] q)).card : ℝ) ≤ δ * (M-L+1 : ℕ) := by
  have hlo : period (b.l i) ≤ M+1 := by
    have h : period (b.l i) ≤ period (b.l i) ^ 2 :=
      Nat.le_self_pow (by decide) _
    omega
  have hbound := phase_loss hb hg hp hq he hlo hη
  let A := misses (T b g) G p (M+1)
  let C := misses (T b g) G q (M+1)
  let D := phaseFailures b g i p q (M+1)
  let E := (Finset.Icc L M).filter fun n =>
    F ((T b g)^[n] p) ≠ F ((T b g)^[n] q)
  have hsub : E ⊆ A ∪ C ∪ D := by
    intro n hn
    obtain ⟨hn,hne⟩ := Finset.mem_filter.mp hn
    have hnm := (Finset.mem_Icc.mp hn).2
    have hr := Finset.mem_range.mpr (Nat.lt_succ_of_le hnm)
    have hns : n ≤ Nat.sqrt (period (b.l i+1)) :=
      hnm.trans (Nat.le_sqrt.mpr (by simpa only [sq] using hM'))
    by_contra h
    refine hne (matched hb hg hB hF hp hq wp wq he hns ?_ ?_ ?_)
    · by_contra h'
      exact h (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hr,h'⟩)))
    · by_contra h'
      exact h (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hr,h'⟩)))
    · exact fun h' => h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,h'⟩))
  have hc : E.card ≤ A.card + C.card + D.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hn : ((M+1 : ℕ):ℝ) ≤ 2 * ((M-L+1 : ℕ):ℝ) := by
    exact_mod_cast (by omega : M+1 ≤ 2*(M-L+1))
  have hc' : (E.card:ℝ) ≤ (A.card:ℝ) + C.card + D.card := by exact_mod_cast hc
  refine le_trans hc' ?_
  calc
    _ ≤ δ/8 * (M+1 : ℕ) + δ/8 * (M+1 : ℕ) + 2 * (δ/8 * (M+1 : ℕ)) :=
      add_le_add (add_le_add gp gq) hbound
    _ = δ/2 * (M+1 : ℕ) := by ring
    _ ≤ δ * (M-L+1 : ℕ) := by linarith [mul_le_mul_of_nonneg_left hn hd.le]

end Track

end StationaryWords.Shift
