-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Aligned
public import StationaryWords.Words

namespace StationaryWords.Words.Grids

variable {k m H : ℕ}

/-- With the difference fixed, the other entries determine the entry at (b, i b).
The vertex j does not read that entry. -/
private theorem draw_determined {i j : Vertex k m} {b : Fin k} (hb : i b ≠ j b)
    {v w : Draw k m H}
    (hd : total (draw v) i - total (draw v) j = total (draw w) i - total (draw w) j)
    (h : ∀ l d, ¬ (l = b ∧ d = i b) → v l d = w l d) : v = w := by
  have hj : total (draw v) j = total (draw w) j := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have hne : ¬ (l = b ∧ j l = i b) := by
      rintro ⟨rfl, he⟩
      exact hb he.symm
    simp only [position, draw, h l (j l) hne]
  have hi : (∑ l ∈ Finset.univ.erase b, position (draw v) i l) =
      ∑ l ∈ Finset.univ.erase b, position (draw w) i l := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hne : ¬ (l = b ∧ i l = i b) := fun he => (Finset.mem_erase.mp hl).1 he.1
    simp only [position, draw, h l (i l) hne]
  have ht : total (draw v) i = total (draw w) i := by omega
  unfold total at ht
  rw [← Finset.add_sum_erase Finset.univ (position (draw v) i) (Finset.mem_univ b),
    ← Finset.add_sum_erase Finset.univ (position (draw w) i) (Finset.mem_univ b), hi] at ht
  have he := add_right_cancel ht
  change ((v b (i b)).val : ℤ) = (w b (i b)).val at he
  funext l d
  by_cases hld : l = b ∧ d = i b
  · obtain ⟨rfl, rfl⟩ := hld
    exact Fin.ext (by exact_mod_cast he)
  · exact h l d hld

/-- An atom of a difference of two distinct vertex times has mass at most 1/H. -/
public theorem draw_diff (hh : 1 ≤ H) {i j : Vertex k m} (hne : i ≠ j) (a : ℤ) :
    (((Finset.univ.filter (fun v : Draw k m H => total (draw v) i - total (draw v) j = a)).card :
      ℝ) / Fintype.card (Draw k m H)) ≤ 1 / (H : ℝ) := by
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  let S := Finset.univ.filter (fun v : Draw k m H => total (draw v) i - total (draw v) j = a)
  -- Store a free symbol in the recoverable entry of each draw in S.
  let encode : ↥S × Fin H → Draw k m H := fun p l d =>
    if l = b ∧ d = i b then p.2 else p.1.val l d
  have hinj : Function.Injective encode := by
    rintro ⟨⟨v, hv⟩, x⟩ ⟨⟨w, hw⟩, y⟩ he
    have hcell (l : Fin k) (d : Fin m) := congrFun (congrFun he l) d
    refine Prod.ext (Subtype.ext ?_) ?_
    · have hd := (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
      refine draw_determined hb hd fun l d hld => ?_
      simpa only [encode, ite_eq_right hld] using hcell l d
    · simpa [encode] using hcell b (i b)
  have hc : S.card * H ≤ Fintype.card (Draw k m H) := by
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective encode hinj
  have : NeZero H := ⟨by omega⟩
  have hD : (0 : ℝ) < Fintype.card (Draw k m H) := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < H := by exact_mod_cast (show 0 < H from hh)
  rw [div_le_div_iff₀ hD hH, one_mul]
  exact_mod_cast hc

/-- Each total is a sum of k nonnegative entries bounded by H. -/
public theorem draw_range (v : Draw k m H) (i : Vertex k m) :
    0 ≤ total (draw v) i ∧ total (draw v) i ≤ (k * H : ℕ) := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  · calc
      total (draw v) i ≤ ∑ _ : Fin k, (H : ℤ) :=
        Finset.sum_le_sum fun b _ => Int.ofNat_le.mpr (v b (i b)).isLt.le
      _ = ((k * H : ℕ) : ℤ) := by simp

end StationaryWords.Words.Grids
