-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpCond
public import StationaryWords.JumpSample
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

private theorem link {s k : ℕ} (R : Finset ℕ) (hr : R.card = k+1)
    (hR : ∀ i ∈ R, 1 ≤ i ∧ i ≤ cap s) :
    ∃ P : Finset (ℕ × ℕ), Ordered s P ∧ P.card = k ∧
      ∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R := by
  let e := R.orderEmbOfFin hr
  let f (i : Fin k) := (e i.castSucc, e i.succ)
  have hm (i : Fin (k+1)) : e i ∈ R := R.orderEmbOfFin_mem hr i
  refine ⟨Finset.univ.image f, ⟨?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hR _ (hm _)).1, e.strictMono Fin.castSucc_lt_succ, (hR _ (hm _)).2⟩
  · intro p hp q hq h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    rcases lt_or_gt_of_ne (ne_of_apply_ne f h) with hij|hij
    · exact Or.inl (e.monotone (show i.succ ≤ j.castSucc from hij))
    · exact Or.inr (e.monotone (show j.succ ≤ i.castSucc from hij))
  · have hi : Function.Injective f := by
      intro i j he
      exact Fin.ext (congrArg (Fin.val (n := k+1)) (e.injective (congrArg Prod.fst he)))
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hm _,hm _⟩

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]

private theorem symmetry (ξ : Measure Ω) (u : Ω → ℕ → ℝ) (n m : ℕ) :
    energy ξ u n m = energy ξ u m n := by
  unfold energy
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- A maximal separated set of lengths covers the grid. Its successive
pairs give ordered jumps, irrespective of the order of selection. -/
theorem representatives {s d : ℕ} (hs : 0 < s) (U : Finset ℕ)
    (hU : ∀ n ∈ U, 1 ≤ n ∧ n ≤ cap s)
    {u : Ω → ℕ → ℝ} (hu : ∀ n, Measurable fun z => u z n)
    (hb : ∀ z n, 1 ≤ n → |u z n| ≤ 1)
    {J : Ω → ℝ} (hi : Integrable J ξ) (hc : ∀ᵐ z ∂ξ, Covers s (u z) (J z))
    (hj : (∫ z, J z ∂ξ) ≤ (s:ℝ)^d) :
    ∃ R : Finset ℕ, R ⊆ U ∧ R.card ≤ 8*s^(d+2)+1 ∧
      ∀ n ∈ U, ∃ m ∈ R, energy ξ u n m ≤ 1/(s:ℝ)^2 := by
  let Sep (R : Finset ℕ) := ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 1/(s:ℝ)^2 < energy ξ u i j
  have hne : (U.powerset.filter Sep).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      by simp [Sep]⟩⟩
  obtain ⟨R,hR,hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hr,hsep⟩ := Finset.mem_filter.mp hR
  have hsub := Finset.mem_powerset.mp hr
  refine ⟨R,hsub,?_,?_⟩
  · cases hn : R.card with
    | zero => exact Nat.zero_le _
    | succ k =>
      obtain ⟨P,hp,hk,hm⟩ := link R hn (s := s) (fun i h => hU i (hsub h))
      have hlarge (p : ℕ × ℕ) (h : p ∈ P) :=
        hsep p.2 (hm p h).2 p.1 (hm p h).1 (hp.1 p h).2.1.ne'
      have := packing_bound hs hp hu hb hlarge hi hc hj
      omega
  · intro n hn
    by_contra! h
    have hnr : n ∉ R := by
      intro hmem
      have hnn := h n hmem
      simp only [energy,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow, integral_zero] at hnn
      exact (not_lt_of_ge (by positivity)) hnn
    have hsep' : Sep (insert n R) := by
      intro i hmi j hmj hne
      rcases Finset.mem_insert.mp hmi with rfl|hi' <;>
        rcases Finset.mem_insert.mp hmj with rfl|hj'
      · exact (hne rfl).elim
      · exact h _ hj'
      · rw [symmetry]
        exact h _ hi'
      · exact hsep _ hi' _ hj' hne
    have hle := hmax (insert n R) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hn hsub), hsep'⟩)
    rw [Finset.card_insert_of_notMem hnr] at hle
    omega

end StationaryWords.Walks.Jumps
