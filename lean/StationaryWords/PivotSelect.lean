-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PivotData
public import StationaryWords.GridCount
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}
    {B : Set Y} {κ : Measure (Grid k m R)} {C U : Set (Word R)} {L : ℕ}

private def gap (t : Choices k m) (p : Vertex k m × Vertex k m) : ℤ :=
  total t p.1 - total t p.2

private def failAt (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y)
    (B : Set Y) (U : Set (Word R)) (L : ℕ) (t : Choices k m)
    (p : Vertex k m × Vertex k m) : Set Y :=
  if |gap t p| ≤ (L:ℤ) then univ else
    V (position t p.2) ⁻¹' starts X B (shift (gap t p) ⁻¹' Uᶜ)

private theorem fail_measure (h : Acts X V) (hB : MeasurableSet B) (hU : IsOpen U)
    (t : Choices k m) (p : Vertex k m × Vertex k m) (L : ℕ) :
    X.μ.real (failAt X V B U L t p) = loss X B U L (gap t p) := by
  have := X.prob
  unfold failAt loss
  split
  · exact probReal_univ
  exact (h.1 _).measureReal_preimage
    ((X.measurable_word (measurable_shift _ hU.measurableSet.compl)).inter hB).nullMeasurableSet

theorem reset_word (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y)
    (t : Choices k m) (y : Y) (i j : Vertex k m) :
    together (total t i) (aligned X V t y) j =
      shift (total t i - total t j) (X.word (V (position t j) y)) := by
  funext n
  simp only [together,aligned,shift]
  rw [show -total t j + (total t i + n) = total t i - total t j + n by abel]

private theorem good_of_avoid {t : Choices k m} {y : Y}
    (hy : y ∈ event V (starts X B C) t)
    (h : ∀ p ∈ pairs k m, y ∉ failAt X V B U L t p) :
    Good C U L (aligned X V t y) (total t) := by
  have hlarge (i j : Vertex k m) (hne : i ≠ j) :
      ¬ |gap t (i,j)| ≤ (L:ℤ) := by
    intro hl
    have hp := h (i,j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hne⟩)
    simp [failAt,hl] at hp
  refine ⟨fun i => ⟨?_,?_⟩,fun i j hne => (lt_of_not_ge (hlarge i j hne)).le⟩
  · rw [reset_word,sub_self]
    have hz (z : Word R) : shift 0 z = z := by funext n; simp [shift]
    rw [hz]
    exact (hy i).1
  intro j hne
  rw [reset_word]
  have hp := h (i,j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hne.symm⟩)
  rw [failAt,ite_eq_right (hlarge i j hne.symm)] at hp
  exact by_contra fun hbad => hp ⟨hbad,(hy j).2⟩

private theorem no_selection (h : Acts X V) (hB : MeasurableSet B) (hU : IsOpen U)
    (hr : Realizations X V B κ)
    (hn : ¬ ∃ z ∈ κ.support, ∃ t : Vertex k m → ℤ, Good C U L z t)
    (t : Choices k m) :
    X.μ.real (event V (starts X B C) t) ≤ ∑ p ∈ pairs k m, loss X B U L (gap t p) := by
  have := X.prob
  have hsub : event V (starts X B C) t ≤ᵐ[X.μ] ⋃ p ∈ pairs k m, failAt X V B U L t p := by
    filter_upwards [(ae_restrict_iff' (measurable_event h hB t)).mp (hr t)] with y hy
    intro he
    by_contra hf
    exact hn ⟨_,hy (fun i => (he i).2),_,good_of_avoid he (fun p hp h =>
      hf (mem_biUnion hp h))⟩
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  exact Finset.sum_congr rfl fun p _ => fail_measure h hB hU t p L

private theorem sum_loss (F : ℤ → ℝ) (hF : ∀ d, 0 ≤ F d)
    (hh : 1 ≤ H) {p : Vertex k m × Vertex k m} (hp : p ∈ pairs k m) :
    (∑ v : Draw k m H, F (gap (draw v) p)) / Fintype.card (Draw k m H) ≤
      (∑ d ∈ Finset.Icc (-((k*H:ℕ):ℤ)) ((k*H:ℕ):ℤ), F d) / H := by
  let D := Finset.Icc (-((k*H:ℕ):ℤ)) ((k*H:ℕ):ℤ)
  have he (v : Draw k m H) : F (gap (draw v) p) =
      ∑ d ∈ D, if gap (draw v) p = d then F d else 0 := by
    have hr : gap (draw v) p ∈ D := by
      have h₁ := draw_range v p.1
      have h₂ := draw_range v p.2
      unfold D gap
      rw [Finset.mem_Icc]
      omega
    rw [Finset.sum_ite_eq_of_mem _ _ _ hr]
  rw [Finset.sum_congr rfl (fun v _ => he v),Finset.sum_comm, Finset.sum_div,Finset.sum_div]
  apply Finset.sum_le_sum
  intro d _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right
    (draw_diff hh (Finset.mem_offDiag.mp hp).2.2 d) (hF d)).trans_eq (by ring)

/-- No weak limit of conditional measures is needed. If every realization
failed, the expected total cost of the ordered pairs would have to cover
the whole probability of the event that all pivot words start in C. -/
theorem choose_grid (h : Acts X V) (hB : MeasurableSet B) (hU : IsOpen U)
    (hr : Realizations X V B κ) (hm : 2 ≤ m) (hc : IsCompact C)
    {ε : ℝ} (he : (pairs k m).card * ε < X.μ.real (starts X B C) ^ (m^k))
    (ht : cheap X B U L ε) :
    ∃ z ∈ κ.support, ∃ t : Vertex k m → ℤ, Good C U L z t := by
  by_contra hn
  obtain ⟨H,hh,hcheap⟩ := ht
  apply he.not_ge
  refine (draw_lower h (starts_measurable X hB hc) hm hh).trans ?_
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Draw k m H)))
    fun v _ => no_selection h hB hU hr hn (draw v)
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  rw [Finset.sum_comm,Finset.sum_div,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun p hp => (sum_loss _ (loss_nonneg X B U L) hh hp).trans hcheap.le

end StationaryWords.Words.Grids
