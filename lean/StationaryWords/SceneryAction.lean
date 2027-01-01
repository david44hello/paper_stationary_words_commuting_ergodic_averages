-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Scenery
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology

/-! The skew shift on the increment and scenery coordinates. -/

private theorem fair_shift (a : ℤ) :
    (Walks.fair ℤ).map (fun w : Name => fun j => w (j+a)) = Walks.fair ℤ := by
  let e := (Equiv.addRight a).symm
  have he : (fun w : Name => fun j => w (j+a)) = ⇑(e.piCongrLeft (fun _ => Bool)) := by
    funext w j
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [Equiv.piCongrLeft_apply_apply]
    simp [e]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ => ProbabilityTheory.uniformOn univ) e

private theorem skew_preserving {μ : WalkLaw} [IsProbabilityMeasure μ]
    (h : MeasurePreserving shift μ μ) :
    MeasurePreserving skew (μ.prod (fair ℤ)) (μ.prod (fair ℤ)) := by
  have hm : Measurable (fun x : Sample => fun i : ℤ => x.2 (i + x.1 0)) := by
    have he : Measurable (fun p : Name × ℤ => p.1 p.2) :=
      measurable_from_prod_countable_left fun i => measurable_pi_apply i
    apply Measurable.of_eval
    intro i
    exact he.comp (measurable_snd.prodMk
      (measurable_const.add ((measurable_pi_apply 0).comp measurable_fst)))
  exact h.skew_product (g := fun c (w : Name) i => w (i + c 0))
    hm (ae_of_all _ fun c => fair_shift (c 0))

/-- The signed sum on negative indices starts at -1, so shifting
the increments removes the same term c(0) on either side of zero. -/
theorem positionZ_shift (c : Increments ℤ) (t : ℤ) :
    positionZ (shift c) t + c 0 = positionZ c (1+t) := by
  cases t with
  | ofNat n =>
    rw [show 1 + Int.ofNat n = Int.ofNat (n+1) by
      change (1:ℤ) + n = ((n+1 : ℕ) : ℤ)
      omega]
    simp only [positionZ, position, Finset.sum_range_succ', shift,
      SymbolicDynamics.FullShift.shift, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      add_comm (1:ℤ)]
  | negSucc n =>
    have he (j : ℕ) : shift c (Int.negSucc (j+1)) = c (Int.negSucc j) := by
      change c (1 + Int.negSucc (j+1)) = _
      rw [show 1 + Int.negSucc (j+1) = Int.negSucc j by omega]
    have hz : shift c (Int.negSucc 0) = c 0 := rfl
    rw [positionZ, Finset.sum_range_succ', hz]
    simp only [he]
    cases n with
    | zero =>
      rw [show 1 + Int.negSucc 0 = Int.ofNat 0 by rfl]
      simp [positionZ]
    | succ n =>
      rw [show 1 + Int.negSucc (n+1) = Int.negSucc n by omega, positionZ]
      abel

private lemma shifted_zero (c : Increments ℤ) (n : ℕ) : shift^[n] c 0 = c n := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    change c (1+(n:ℤ)) = c _
    congr 1
    omega

theorem scenery_action {μ : WalkLaw} [IsProbabilityMeasure μ] (h : MeasurePreserving shift μ μ) :
    MeasurePreserving skew (μ.prod (fair ℤ)) (μ.prod (fair ℤ)) ∧
    Function.Semiconj readScenery skew shift ∧
    ∀ n : ℕ, ∀ x : Sample, skew^[n] x =
      (shift^[n] x.1,fun i => x.2 (i + position x.1 n)) := by
  refine ⟨skew_preserving h, ?_, ?_⟩
  · intro x
    funext t
    change x.2 (positionZ (shift x.1) t + x.1 0) = x.2 (positionZ x.1 (1+t))
    rw [positionZ_shift]
  · intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', position_succ]
      refine Prod.ext rfl ?_
      funext i
      simp only [skew, shifted_zero]
      apply congrArg x.2
      abel

end StationaryWords.Walks.Scenery
