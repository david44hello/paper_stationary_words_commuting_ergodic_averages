-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchLists
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open MeasureTheory Filter Topology
open scoped Classical

/-! On stage j, list indices 0 through d-1 name the testing blocks.
Index d names the filler. In either case the word is read at absolute time. -/

namespace Lists

variable {ν : Law} (L : Lists ν)

def count (j : ℕ) := (L.D j).card

def entry (j i : ℕ) : Word :=
  if h : 0 < (L.D j).card then
    ((L.D j).equivFin.symm ⟨i % (L.D j).card, Nat.mod_lt _ h⟩).val
  else fun _ => false

theorem entry_mem {j : ℕ} (h : (L.D j).Nonempty) (i : ℕ) :
    L.entry j i ∈ L.D j := by
  rw [entry, dite_eq_left (Finset.card_pos.mpr h)]
  exact Subtype.property _

theorem listed {j : ℕ} {v : Word} (hv : v ∈ L.D j) :
    ∃ i < L.count j, L.entry j i = v := by
  let t : ↥(L.D j) := ⟨v,hv⟩
  let k := (L.D j).equivFin t
  refine ⟨k.val, k.isLt, ?_⟩
  rw [entry, dite_eq_left (Finset.card_pos.mpr ⟨v,hv⟩)]
  have he : (⟨k.val % (L.D j).card, Nat.mod_lt _ (Finset.card_pos.mpr ⟨v,hv⟩)⟩ :
      Fin (L.D j).card) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [he]
  exact congrArg Subtype.val ((L.D j).equivFin.symm_apply_apply t)

def stop (j i : ℕ) := if i < L.count j then edge j (i+1) else base (j+1)

theorem stop_last (j : ℕ) : L.stop j (L.count j) = base (j+1) := by simp [stop]

theorem stop_le {j i : ℕ} : L.stop j i ≤ base (j+1) := by
  unfold stop
  split
  · next hi =>
    have h := room_double (j := j) (Nat.le_trans (show i+1 ≤ (L.D j).card from hi) (L.size j))
    omega
  · exact le_rfl

theorem stop_double {j i : ℕ} (hj : 1 ≤ j) (hi : i ≤ L.count j) :
    2 * edge j i ≤ L.stop j i := by
  unfold stop
  split
  · exact edge_double hj i
  · exact room_double (hi.trans (L.size j))

theorem in_stage {j n : ℕ} (hn : base j ≤ n) (hn' : n < base (j+1)) :
    ∃ i ≤ L.count j, edge j i ≤ n ∧ n < L.stop j i := by
  by_cases h : edge j (L.count j) ≤ n
  · exact ⟨L.count j, le_rfl, h, by rwa [stop_last]⟩
  have hex : ∃ i, n < edge j i := ⟨_,lt_of_not_ge h⟩
  have hm := Nat.find_min' hex (lt_of_not_ge h)
  have hs := Nat.find_spec hex
  have hp : 0 < Nat.find hex := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, edge_zero] at hs
    omega
  have hi : Nat.find hex - 1 < L.count j := by omega
  refine ⟨_,hi.le, le_of_not_gt (Nat.find_min hex (by omega)), ?_⟩
  rw [stop, ite_eq_left hi, Nat.sub_add_cancel hp]
  exact hs

private theorem earlier {j k i : ℕ} (h : j < k) (r : ℕ) :
    L.stop j i ≤ edge k r :=
  L.stop_le.trans ((base_strict.monotone h).trans (base_le_edge k r))

private theorem before {j i r : ℕ} (h : i < r) (hr : r ≤ L.count j) :
    L.stop j i ≤ edge j r := by
  rw [stop, ite_eq_left (h.trans_le hr)]
  exact edge_mono j h

/-- If two blocks meet, their stage and list indices agree. -/
theorem unique {j k i r n : ℕ} (hi : i ≤ L.count j) (hr : r ≤ L.count k)
    (hl : edge j i ≤ n) (hu : n < L.stop j i)
    (hl' : edge k r ≤ n) (hu' : n < L.stop k r) : j = k ∧ i = r := by
  have hjk : j = k := by
    rcases lt_trichotomy j k with h|h|h
    · exact False.elim (hu.not_ge ((L.earlier h r).trans hl'))
    · exact h
    · exact False.elim (hu'.not_ge ((L.earlier h i).trans hl))
  subst k
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy i r with h|h|h
  · exact False.elim (hu.not_ge ((L.before h hr).trans hl'))
  · exact h
  · exact False.elim (hu'.not_ge ((L.before h hi).trans hl))

def word : Word := fun n => decide (∃ j i, i ≤ L.count j ∧
  edge j i ≤ n ∧ n < L.stop j i ∧ L.entry j i n = true)

theorem word_eq {j i : ℕ} (hi : i ≤ L.count j) (n : ℕ)
    (hl : edge j i ≤ n) (hu : n < L.stop j i) :
    L.word n = L.entry j i n := by
  apply Bool.eq_iff_iff.mpr
  rw [word, decide_eq_true_eq]
  constructor
  · rintro ⟨k,r,hr,hl',hu',he⟩
    obtain ⟨rfl,rfl⟩ := L.unique hi hr hl hu hl' hu'
    exact he
  · exact fun he => ⟨j,i,hi,hl,hu,he⟩

end Lists

end StationaryWords.Walks.WeightMatch
