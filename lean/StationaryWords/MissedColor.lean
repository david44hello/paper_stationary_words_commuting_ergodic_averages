-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem missed_biUnion_bound {α β : Type} [DecidableEq β]
    (S : Finset α) (f : α → Finset β) {n m : ℕ}
    (hS : S.card ≤ n) (hf : ∀ x, (f x).card ≤ m) :
    (S.biUnion f).card ≤ n * m := by
  calc
    (S.biUnion f).card ≤ ∑ x ∈ S, (f x).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, m := Finset.sum_le_sum fun x _ => hf x
    _ = S.card * m := by simp
    _ ≤ n * m := Nat.mul_le_mul_right m hS

private theorem missed_greedy {N M : ℕ} (D : Fin N → Finset (Fin N))
    (hrefl : ∀ i, i ∈ D i)
    (hsymm : ∀ i j, j ∈ D i → i ∈ D j)
    (hcard : ∀ i, (D i).card ≤ M) :
    ∃ c : Fin N → Fin M, ∀ i j, j ∈ D i → i ≠ j → c i ≠ c j := by
  classical
  by_cases hN : N = 0
  · subst N
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let v : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  have hpos : 0 < M :=
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨v, hrefl v⟩) (hcard v)
  have aux : ∀ S : Finset (Fin N), ∃ c : Fin N → Fin M,
      ∀ i ∈ S, ∀ j ∈ S, j ∈ D i → i ≠ j → c i ≠ c j := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ⟨0, hpos⟩, ?_⟩
      simp
    | @insert i S hi ih =>
      obtain ⟨c, hc⟩ := ih
      let T := S ∩ D i
      have hlt : T.card < (D i).card := by
        apply Finset.card_lt_card
        refine ⟨?_, ?_⟩
        · intro j hj
          exact (Finset.mem_inter.mp hj).2
        · intro h
          exact hi (Finset.mem_inter.mp (h (hrefl i))).1
      have hcolors :
          (T.image c).card < (Finset.univ : Finset (Fin M)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_image_le
          (lt_of_lt_of_le hlt (hcard i))
      have hfresh : ∃ a : Fin M, a ∉ T.image c := by
        by_contra h
        apply (not_le_of_gt hcolors)
        apply Finset.card_le_card
        intro a _
        by_contra ha
        exact h ⟨a, ha⟩
      obtain ⟨a, ha⟩ := hfresh
      have hdiff : ∀ j ∈ S, j ∈ D i → a ≠ c j := by
        intro j hj hd he
        exact ha (Finset.mem_image.mpr
          ⟨j, Finset.mem_inter.mpr ⟨hj, hd⟩, he.symm⟩)
      refine ⟨fun j => if j = i then a else c j, ?_⟩
      intro x hx y hy hxy hne
      by_cases hxi : x = i
      · subst x
        have hys : y ∈ S :=
          (Finset.mem_insert.mp hy).resolve_left (Ne.symm hne)
        simpa [Ne.symm hne] using hdiff y hys hxy
      have hxs : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hxi
      by_cases hyi : y = i
      · subst y
        simpa [hxi] using (hdiff x hxs (hsymm x i hxy)).symm
      have hys : y ∈ S := (Finset.mem_insert.mp hy).resolve_left hyi
      simpa [hxi, hyi] using hc x hxs y hys hxy hne
  obtain ⟨c, hc⟩ := aux Finset.univ
  exact ⟨c, fun i j => hc i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

theorem missed_color {k N B : ℕ} (A : Fin N → Sites k)
    (G : Site k → Sites k) (hrefl : ∀ t, t ∈ G t)
    (hsymm : ∀ s t, s ∈ G t → t ∈ G s) (hsize : ∀ t, (G t).card ≤ k)
    (hA : ∀ j, Index (A j))
    (hB : ∀ t, (Finset.univ.filter fun j => t ∈ A j).card ≤ B) :
    ∃ c : Fin N → Fin (k ^ 2 * B), ∀ i j, c i = c j → i ≠ j →
      ∀ t ∈ A i, ∀ s ∈ A j, s ∉ G t := by
  classical
  let I : Site k → Finset (Fin N) :=
    fun s => Finset.univ.filter fun j => s ∈ A j
  let D : Fin N → Finset (Fin N) :=
    fun i => (A i).biUnion fun t => (G t).biUnion I
  have hD (i j : Fin N) :
      j ∈ D i ↔ ∃ t ∈ A i, ∃ s ∈ G t, s ∈ A j := by
    simp only [D, I, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hDrefl : ∀ i, i ∈ D i := by
    intro i
    obtain ⟨t, ht⟩ := (hA i).1
    exact (hD i i).mpr ⟨t, ht, t, hrefl t, ht⟩
  have hDsymm : ∀ i j, j ∈ D i → i ∈ D j := by
    intro i j hj
    obtain ⟨t, ht, s, hs, hsj⟩ := (hD i j).mp hj
    exact (hD j i).mpr ⟨s, hsj, t, hsymm s t hs, ht⟩
  have hDcard : ∀ i, (D i).card ≤ k ^ 2 * B := by
    intro i
    rw [pow_two, Nat.mul_assoc]
    exact missed_biUnion_bound (A i) (fun t => (G t).biUnion I)
      (hA i).2 (fun t => missed_biUnion_bound (G t) I (hsize t) hB)
  obtain ⟨c, hc⟩ := missed_greedy D hDrefl hDsymm hDcard
  refine ⟨c, ?_⟩
  intro i j he hne t ht s hs hst
  exact hc i j ((hD i j).mpr ⟨t, ht, s, hst, hs⟩) hne he

end StationaryWords.Fields
