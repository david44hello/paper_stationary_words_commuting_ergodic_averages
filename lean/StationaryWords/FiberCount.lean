-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FiberPairs
public import StationaryWords.GridCount
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}
    {B C : Set Y} {γ : Measure (Word R)} {κ : Measure (Grid k m R)}

private theorem collision_measurable (h : Acts X V) (hc : MeasurableSet C)
    (a b : Vertex k m) (v : Draw k m H) :
    MeasurableSet (collision X V C a b v) := by
  have hm := measurable_aligned h (draw v)
  exact ((h.1 (position (draw v) a)).measurable hc).inter
    (((h.1 (position (draw v) b)).measurable hc).inter
      (measurableSet_eq_fun ((measurable_pi_apply a).comp hm) ((measurable_pi_apply b).comp hm)))

private theorem double_indicator {E : Vertex k m × Vertex k m → Set Y}
    (y : Y) (i j : Vertex k m) (hne : i ≠ j) (h₁ : y ∈ E (i,j)) (h₂ : y ∈ E (j,i)) :
    (2:ℝ) ≤ ∑ p ∈ pairs k m, (E p).indicator (fun _ => (1:ℝ)) y := by
  have hs : ({(i,j),(j,i)} : Finset (Vertex k m × Vertex k m)) ⊆ pairs k m := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> simp [pairs,hne,hne.symm]
  have hne' : (i,j) ≠ (j,i) := fun he => hne (congrArg Prod.fst he)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => indicator_nonneg (fun _ _ => zero_le_one) _))
  rw [Finset.sum_insert (by simpa using hne'),Finset.sum_singleton,
    indicator_of_mem h₁,indicator_of_mem h₂]
  norm_num

/-- Every repetition is counted in both orders. The inequality below
accounts for this before averaging the choices. -/
theorem double_count (h : Acts X V) (hB : MeasurableSet B) (hc : MeasurableSet C)
    (hs : C ⊆ B) (hf : ForcesRepeat k m γ) (hκ : Coupling γ κ)
    (hr : Realizations X V B κ) (v : Draw k m H) :
    2 * X.μ.real (event V C (draw v)) ≤
      ∑ p ∈ pairs k m, X.μ.real (collision X V C p.1 p.2 v) := by
  have := X.prob
  let E := event V C (draw v)
  let D (p : Vertex k m × Vertex k m) := collision X V C p.1 p.2 v
  have hm := measurable_event h hc (draw v)
  have hi (p) : Integrable ((D p).indicator fun _ => (1:ℝ)) X.μ :=
    (integrable_const _).indicator (collision_measurable h hc _ _ _)
  have hle : E.indicator (fun _ => (2:ℝ)) ≤ᵐ[X.μ]
      fun y => ∑ p ∈ pairs k m, (D p).indicator (fun _ => (1:ℝ)) y := by
    filter_upwards [(ae_restrict_iff' (measurable_event h hB _)).mp
      (repeat_realized hf hκ hr (draw v))] with y hy
    by_cases he : y ∈ E
    · rw [indicator_of_mem he]
      obtain ⟨i,j,hne,heq⟩ := hy fun v => hs (he v)
      exact double_indicator (E := D) y i j hne ⟨he i,he j,heq⟩ ⟨he j,he i,heq.symm⟩
    rw [indicator_of_notMem he]
    exact Finset.sum_nonneg fun p _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hl := integral_mono_ae ((integrable_const _).indicator hm)
    (integrable_finsetSum (pairs k m) (fun p _ => hi p)) hle
  rw [integral_indicator hm,setIntegral_const, smul_eq_mul, mul_comm,
    integral_finsetSum _ (fun p _ => hi p)] at hl
  refine hl.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
  rw [integral_indicator (collision_measurable h hc p.1 p.2 v), setIntegral_const,
    smul_eq_mul,mul_one]

theorem finite_pair_bound (h : Acts X V) (hB : MeasurableSet B) (hc : MeasurableSet C)
    (hs : C ⊆ B) (hf : ForcesRepeat k m γ) (hκ : Coupling γ κ)
    (hr : Realizations X V B κ) (hm : 2 ≤ m) (hh : 1 ≤ H) {D : ℝ}
    (hd : ∀ p ∈ pairs k m,
      (∑ v : Draw k m H, X.μ.real (collision X V C p.1 p.2 v)) /
        Fintype.card (Draw k m H) ≤ D) :
    X.μ.real C ^ (m^k) ≤ ((m^k).choose 2 : ℝ) * D := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Draw k m H)))
    fun v _ => double_count h hB hc hs hf hκ hr v
  rw [← Finset.mul_sum,Finset.sum_comm] at hsum
  have he : (pairs k m).card = (m^k).choose 2 * 2 := by
    rw [pairs_card,Nat.choose_succ_right_eq _ 1,Nat.choose_one_right]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine (mul_le_mul_of_nonneg_left (draw_lower h hc hm hh) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_card_nsmul _ _ _ hd).trans_eq ?_
  rw [nsmul_eq_mul,he,Nat.cast_mul,Nat.cast_ofNat]
  ring

end StationaryWords.Words.Grids
