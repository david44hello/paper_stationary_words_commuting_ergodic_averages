-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Aligned
public import StationaryWords.Words

noncomputable section
namespace StationaryWords.Words.Grids

open MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}

/-! Assemble the commuting integer powers in the permutation group of Y. -/

private def axisPerm (X : Model k R Y) (t : Fin k → ℤ) (i : Fin k) : Equiv.Perm Y :=
  ((X.T i).toEquiv : Equiv.Perm Y) ^ (t i)

private theorem axisPerm_coe (X : Model k R Y) (t : Fin k → ℤ) (i : Fin k) :
    ⇑(axisPerm X t i) = power (X.T i) (t i) := by
  unfold axisPerm
  cases t i with
  | ofNat n => rfl
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; rfl

private theorem axisPerm_commute (X : Model k R Y) (t u : Fin k → ℤ) (i j : Fin k) :
    Commute (axisPerm X t i) (axisPerm X u j) := by
  have h : Commute ((X.T i).toEquiv : Equiv.Perm Y) ((X.T j).toEquiv : Equiv.Perm Y) :=
    Equiv.Perm.commute_iff_functionCommute.mpr (X.commutes i j)
  exact h.zpow_zpow _ _

private def actionPerm (X : Model k R Y) (t : Fin k → ℤ) : Equiv.Perm Y :=
  Finset.univ.noncommProd (axisPerm X t) (fun i _ j _ _ => axisPerm_commute X t t i j)

private theorem actionPerm_preserves (X : Model k R Y) (t : Fin k → ℤ) :
    MeasurePreserving (actionPerm X t) X.μ X.μ := by
  refine Finset.noncommProd_induction Finset.univ (axisPerm X t) _
    (fun e : Equiv.Perm Y => MeasurePreserving e X.μ X.μ)
    (fun _ _ ha hb => ha.comp hb) (MeasurePreserving.id _) ?_
  intro i _
  rw [axisPerm_coe]
  cases t i with
  | ofNat n => exact (X.preserves i).iterate n
  | negSucc n => exact ((X.preserves i).symm (X.T i)).iterate (n + 1)

private theorem actionPerm_zero (X : Model k R Y) : actionPerm X 0 = 1 := by
  unfold actionPerm
  erw [Finset.noncommProd_eq_pow_card _ _ _ (1 : Equiv.Perm Y), one_pow]
  intro i _
  simp [axisPerm]

private theorem actionPerm_add (X : Model k R Y) (t u : Fin k → ℤ) :
    actionPerm X (t + u) = actionPerm X t * actionPerm X u := by
  refine Eq.trans ?_ (Finset.noncommProd_mul_distrib (s := Finset.univ)
    (axisPerm X t) (axisPerm X u) (fun i _ j _ _ => axisPerm_commute X t t i j)
    (fun i _ j _ _ => axisPerm_commute X u u i j)
    (fun i _ j _ _ => axisPerm_commute X u t i j))
  refine Finset.noncommProd_congr rfl ?_ _
  intro i _
  simp only [axisPerm, Pi.add_apply, Pi.mul_apply, zpow_add]

private theorem actionPerm_single (X : Model k R Y) (i : Fin k) (n : ℤ) :
    ⇑(actionPerm X (Pi.single i n)) = power (X.T i) n := by
  unfold actionPerm
  erw [← Finset.mul_noncommProd_erase _ (Finset.mem_univ i),
    Finset.noncommProd_eq_pow_card (Finset.univ.erase i) _ _ (1 : Equiv.Perm Y), one_pow, mul_one,
    axisPerm_coe, Pi.single_eq_same]
  intro j hj
  simp [axisPerm, (Finset.mem_erase.mp hj).1]

/-- The lattice action of the commuting, invertible generators of the model. -/
public theorem acts_exists (X : Model k R Y) : ∃ V, Acts X V := by
  refine ⟨fun t => ⇑(actionPerm X t), actionPerm_preserves X, ?_, ?_, actionPerm_single X⟩
  · exact congrArg (fun e : Equiv.Perm Y => ⇑e) (actionPerm_zero X)
  · exact fun t u => congrArg (fun e : Equiv.Perm Y => ⇑e) (actionPerm_add X t u)

/-! The contribution of generator i at time n depends only on the other choices. -/

private theorem offset_eq (t : Choices k m) (i : Fin k) (v w : Vertex k m)
    (h : ∀ j, j ≠ i → v j = w j) (n : ℤ) :
    Pi.single i (-total t v + n) + position t v =
      Pi.single i (-total t w + n) + position t w := by
  have hsum : (∑ j ∈ Finset.univ.erase i, position t v j) =
      ∑ j ∈ Finset.univ.erase i, position t w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact congrArg (t j) (h j (Finset.mem_erase.mp hj).1)
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.add_apply, Pi.single_eq_same, total]
    rw [← Finset.add_sum_erase Finset.univ (position t v) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (position t w) (Finset.mem_univ i), hsum]
    abel
  · simp [hj, position, h j hj]

/-- Alignment cancels the coordinate on the axis of each factor, pointwise in y. -/
public theorem aligned_compatible {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}
    (h : Acts X V) (t : Choices k m) (y : Y) : Compatible (aligned X V t y) := by
  refine compatible_of_omitted_axes _
    (fun i v n => X.g i (V (Pi.single i (-total t v + n) + position t v) y)) ?_ ?_
  · intro i v w hvw
    funext n
    rw [offset_eq t i v w hvw n]
  · intro v n
    change X.product (V (position t v) y) (-total t v + n) = _
    unfold System.product
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h.2.2.1, h.2.2.2]
    rfl

end StationaryWords.Words.Grids
