-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridTerms
public import StationaryWords.WordsJensen
public import StationaryWords.WordsDraw
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y} {B : Set Y}
    {γ : Measure (Word R)} {κ : Measure (Grid k m R)}

def pairs (k m : ℕ) := (Finset.univ : Finset (Vertex k m)).offDiag

theorem pairs_card : (pairs k m).card = m^k*(m^k-1) := by
  rw [pairs, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub, Nat.mul_one]
  simp only [Vertex,Fintype.card_fun,Fintype.card_fin]

theorem repeated_closed : IsClosed {z : Grid k m R | Repeated z} := by
  have he : {z : Grid k m R | Repeated z} =
      ⋃ p ∈ pairs k m, {z | z p.1 = z p.2} := by
    ext z
    simp only [mem_ofPred_eq, Repeated, mem_iUnion, exists_prop,pairs,
      Finset.mem_offDiag,Finset.mem_univ,true_and,Prod.exists]
  rw [he]
  exact isClosed_biUnion_finset fun p _ => isClosed_eq (continuous_apply _) (continuous_apply _)

theorem repeat_realized (hf : ForcesRepeat k m γ) (hc : Coupling γ κ)
    (hr : Realizations X V B κ) (t : Choices k m) :
    ∀ᵐ y ∂X.μ.restrict (event V B t), Repeated (aligned X V t y) :=
  (hr t).mono fun _ hy => Measure.support_subset_of_isClosed repeated_closed (hf κ hc) hy

private theorem ordered_pair {t : Choices k m} {y : Y} (h : Repeated (aligned X V t y)) :
    ∃ p ∈ pairs k m, total t p.1 ≤ total t p.2 ∧
      aligned X V t y p.1 = aligned X V t y p.2 := by
  obtain ⟨i,j,hne,he⟩ := h
  rcases le_total (total t i) (total t j) with h|h
  · exact ⟨(i,j),Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hne⟩,h,he⟩
  · exact ⟨(j,i),Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hne.symm⟩,h,he.symm⟩

private theorem reset {t : Choices k m} {i j : Vertex k m} {y : Y} {d : ℕ}
    (hd : (d:ℤ) = total t j - total t i)
    (he : aligned X V t y i = aligned X V t y j) :
    shift d (X.word (V (position t i) y)) = X.word (V (position t j) y) := by
  funext n
  have hh := congrFun he (total t j + n)
  simp only [aligned,shift,neg_add_cancel_left] at hh
  rw [shift,hd,show total t j - total t i + n = -total t i + (total t j+n) by abel]
  exact hh

def pushCost (F : ℕ → ℝ) (v : Draw k m H) (p : Vertex k m × Vertex k m) (d : ℕ) : ℝ :=
  if total (draw v) p.2 - total (draw v) p.1 = (d:ℤ) then F d else 0

/-- Count every ordered pair on the nonnegative side. A repeated aligned
word gives a return of the starting word to the compact test. -/
private theorem cost_one (h : Acts X V) (hB : MeasurableSet B)
    {C : Set (Word R)} (hC : IsCompact C) (v : Draw k m H)
    (hr : ∀ᵐ y ∂X.μ.restrict (event V B (draw v)), Repeated (aligned X V (draw v) y)) :
    X.μ.real (event V (starts X B C) (draw v)) ≤
      ∑ p ∈ pairs k m, ∑ d ∈ Finset.Icc 0 (k*H), pushCost (returns X (starts X B C) C) v p d := by
  have := X.prob
  let L (d : ℕ) := X.word ⁻¹' (shift d ⁻¹' C) ∩ starts X B C
  have hm (d : ℕ) : MeasurableSet (L d) :=
    (X.measurable_word ((measurable_shift _) hC.measurableSet)).inter (starts_measurable X hB hC)
  let E (p : Vertex k m × Vertex k m) (d : ℕ) : Set Y :=
    if total (draw v) p.2 - total (draw v) p.1 = (d:ℤ) then
      V (position (draw v) p.1) ⁻¹' L d else ∅
  have hsub : event V (starts X B C) (draw v) ≤ᵐ[X.μ]
      ⋃ p ∈ pairs k m, ⋃ d ∈ Finset.Icc 0 (k*H), E p d := by
    rw [ae_restrict_iff' (measurable_event h hB _)] at hr
    filter_upwards [hr] with y hy
    intro he
    obtain ⟨p,hp,hij,heq⟩ := ordered_pair (hy (fun i => (he i).2))
    let d := (total (draw v) p.2 - total (draw v) p.1).toNat
    have hd : (d:ℤ) = total (draw v) p.2 - total (draw v) p.1 :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hij)
    have hd' : d ∈ Finset.Icc 0 (k*H) := by
      have h₁ := draw_range v p.1
      have h₂ := draw_range v p.2
      rw [Finset.mem_Icc]
      omega
    refine mem_biUnion hp (mem_biUnion hd' ?_)
    simp only [E,ite_eq_left hd.symm]
    exact ⟨show shift d (X.word (V (position (draw v) p.1) y)) ∈ C by
      rw [reset hd heq]; exact (he p.2).1, he p.1⟩
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  unfold E pushCost
  split
  · exact ((h.1 _).measureReal_preimage (hm d).nullMeasurableSet).le
  · simp

theorem sum_draw_cost (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) (hh : 1 ≤ H)
    {p : Vertex k m × Vertex k m} (hp : p ∈ pairs k m) (d : ℕ) :
    (∑ v : Draw k m H, pushCost F v p d) / Fintype.card (Draw k m H) ≤ F d / H := by
  have h := draw_diff hh (Finset.mem_offDiag.mp hp).2.2.symm (d:ℤ)
  simp only [pushCost,← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right h (hF d)).trans_eq (by ring)

theorem count_bound (h : Acts X V) (hB : MeasurableSet B)
    (hm : 2 ≤ m) (hf : ForcesRepeat k m γ) (hc : Coupling γ κ)
    (hr : Realizations X V B κ) : CountBound X B m := by
  intro C hC H hh
  refine (draw_lower h (starts_measurable X hB hC) hm hh).trans ?_
  let F := returns X (starts X B C) C
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Draw k m H)))
    fun v _ => cost_one h hB hC v (repeat_realized hf hc hr _)
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  rw [Finset.sum_comm,Finset.sum_div,← pairs_card,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.sum_comm,Finset.sum_div,Finset.sum_div]
  exact Finset.sum_le_sum fun d _ => sum_draw_cost F (fun _ => measureReal_nonneg) hh hp d

end StationaryWords.Words.Grids
