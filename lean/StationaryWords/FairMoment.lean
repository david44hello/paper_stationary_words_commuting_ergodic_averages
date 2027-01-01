-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

private def extendPattern (A : Sites k) (σ : ↥A → Bool) : Field k :=
  fun t => if h : t ∈ A then σ ⟨t, h⟩ else false

private theorem mem_extendPattern (A : Sites k) (σ : ↥A → Bool) (y : Field k) :
    y ∈ pattern A (extendPattern A σ) ↔ (fun t : ↥A => y t.val) = σ := by
  constructor
  · intro h
    change ∀ t ∈ A, y t = extendPattern A σ t at h
    funext t
    simpa [extendPattern, t.property] using h t.val t.property
  · intro h
    change ∀ t ∈ A, y t = extendPattern A σ t
    intro t ht
    simpa [extendPattern, ht] using congrFun h (⟨t, ht⟩ : ↥A)

private theorem measurableSet_extendPattern (A : Sites k) (σ : ↥A → Bool) :
    MeasurableSet (pattern A (extendPattern A σ)) := by
  have he : pattern A (extendPattern A σ) =
      ⋂ t : ↥A, {y : Field k | y t.val = σ t} := by
    ext y
    rw [mem_extendPattern, Set.mem_iInter]
    constructor
    · intro h t
      exact congrFun h t
    · intro h
      exact funext h
  rw [he]
  apply MeasurableSet.iInter
  intro t
  have hm : Measurable (fun y : Field k => y t.val) :=
    measurable_pi_apply t.val
  exact hm (measurableSet_singleton (σ t))

private theorem X_eq_sum_indicator (A : Sites k) (y : Field k) :
    X A y = ∑ σ : ↥A → Bool,
      (pattern A (extendPattern A σ)).indicator
        (fun _ : Field k => ∏ t : ↥A, sign (σ t)) y := by
  classical
  let ρ : ↥A → Bool := fun t => y t.val
  rw [Finset.sum_eq_single ρ]
  · rw [Set.indicator_of_mem ((mem_extendPattern A ρ y).mpr rfl)]
    exact (Finset.prod_attach A (fun t => sign (y t))).symm
  · intro σ _ hσ
    apply Set.indicator_of_notMem
    intro hy
    exact hσ ((mem_extendPattern A σ y).mp hy).symm
  · simp

private theorem sum_sign_products_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι) : (∑ σ : ι → Bool, ∏ i, sign (σ i)) = 0 := by
  classical
  let flip : (ι → Bool) → (ι → Bool) :=
    fun σ i => if i = a then !(σ i) else σ i
  have hinv : Function.Involutive flip := by
    intro σ
    funext i
    by_cases h : i = a <;> simp [flip, h]
  let e : Equiv (ι → Bool) (ι → Bool) := ⟨flip, flip, hinv, hinv⟩
  have hsign (b : Bool) : sign (!b) = -sign b := by
    cases b <;> simp [sign]
  have hneg (σ : ι → Bool) :
      (∏ i, sign (e σ i)) = -(∏ i, sign (σ i)) := by
    change (∏ i, sign (flip σ i)) = _
    have ha : sign (flip σ a) = -sign (σ a) := by
      simp [flip, hsign]
    have hr : (∏ i ∈ Finset.univ.erase a, sign (flip σ i)) =
        ∏ i ∈ Finset.univ.erase a, sign (σ i) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      simp [flip, (Finset.mem_erase.mp hi).1]
    rw [← Finset.mul_prod_erase _ (fun i => sign (flip σ i)) (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ (fun i => sign (σ i)) (Finset.mem_univ a),
        ha, hr, neg_mul]
  have hz : (∑ σ : ι → Bool, ∏ i, sign (σ i)) =
      -(∑ σ : ι → Bool, ∏ i, sign (σ i)) := by
    calc
      _ = ∑ σ : ι → Bool, ∏ i, sign (e σ i) :=
        (e.sum_comp (fun σ : ι → Bool => ∏ i, sign (σ i))).symm
      _ = ∑ σ : ι → Bool, -(∏ i, sign (σ i)) :=
        Finset.sum_congr rfl (fun σ _ => hneg σ)
      _ = -(∑ σ : ι → Bool, ∏ i, sign (σ i)) :=
        Finset.sum_neg_distrib (fun σ : ι → Bool => ∏ i, sign (σ i))
  linarith

theorem integral_X_of_fair {μ : Law k} [IsProbabilityMeasure μ] {A : Sites k}
    (hA : A.Nonempty) (hf : FairOn μ A) : (∫ y, X A y ∂μ) = 0 := by
  classical
  obtain ⟨a, ha⟩ := hA
  let w (σ : ↥A → Bool) : ℝ := ∏ t : ↥A, sign (σ t)
  let g (σ : ↥A → Bool) : Field k → ℝ :=
    (pattern A (extendPattern A σ)).indicator (fun _ : Field k => w σ)
  let c : ℝ := ((1 / 2 : ℝ≥0∞) ^ A.card).toReal
  have hX : X A = fun y => ∑ σ : ↥A → Bool, g σ y := by
    funext y
    exact X_eq_sum_indicator A y
  have hint (σ : ↥A → Bool) : Integrable (g σ) μ := by
    exact (integrable_const (μ := μ) (w σ)).indicator
      (measurableSet_extendPattern A σ)
  have heval (σ : ↥A → Bool) : (∫ y, g σ y ∂μ) = c * w σ := by
    unfold g
    rw [integral_indicator (measurableSet_extendPattern A σ),
        setIntegral_const, Measure.real, hf (extendPattern A σ), smul_eq_mul]
  have hw : (∑ σ : ↥A → Bool, w σ) = 0 :=
    sum_sign_products_zero (⟨a, ha⟩ : ↥A)
  rw [hX]
  calc
    _ = ∑ σ : ↥A → Bool, ∫ y, g σ y ∂μ := by
      apply integral_finsetSum
      intro σ _
      exact hint σ
    _ = ∑ σ : ↥A → Bool, c * w σ :=
      Finset.sum_congr rfl (fun σ _ => heval σ)
    _ = 0 := by rw [← Finset.mul_sum, hw, mul_zero]

end StationaryWords.Fields
