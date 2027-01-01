-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpGroup
public import StationaryWords.Moving
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

universe u

variable {k : ℕ} {X : Type u} [MeasurableSpace X] {m : Measure X}
  {T : Lattice k → X → X} {f : Fin k → X → ℝ}

private def actor (h : PreservingAction m T) (u : Lattice k) : X ≃ᵐ X where
  toFun := T u
  invFun := T (-u)
  left_inv x := by change (T (-u) ∘ T u) x = x; rw [← h.2.1, neg_add_cancel, h.1]; rfl
  right_inv x := by change (T u ∘ T (-u)) x = x; rw [← h.2.1, add_neg_cancel, h.1]; rfl
  measurable_toFun := (h.2.2 _).measurable
  measurable_invFun := (h.2.2 _).measurable

private theorem actor_commute (h : PreservingAction m T) (u v : Lattice k) :
    Function.Commute (actor h u) (T v) := by
  intro x
  change (T u ∘ T v) x = (T v ∘ T u) x
  rw [← h.2.1,← h.2.1,add_comm]

private theorem actor_iterate (h : PreservingAction m T) (u : Lattice k) (n : ℕ) :
    (actor h u)^[n] = T (n • u) := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    rw [Function.iterate_succ,ih,add_smul,one_smul,h.2.1]
    rfl

theorem axis_eq (i : Fin k) (n : ℕ) :
    n • axis i = Fields.axis i (n:ℤ) := by
  funext j
  by_cases h : j = i <;> simp [axis,Fields.axis,h]

theorem corner_as_Y (u : Lattice k) {n : ℕ} (hn : 1 ≤ n) (y : Field k) :
    corner y u n = Fields.Y u n y := by
  rw [Fields.Y_eq_prod _ (by omega : (n:ℤ) ≠ 0)]
  simp only [corner,Fields.vertex,axis_eq]
  rfl

theorem layer_zero_position {c : Increments (Lattice k)} (hc : ∀ i, layer (c i) = 0) :
    ∀ n, layer (position c n) = 0 := by
  intro n
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [position_succ]
    have h : layer (position c n + c n) = layer (position c n) + layer (c n) := by
      simp only [layer, Pi.add_apply, Finset.sum_add_distrib]
    rw [h,ih,hc,add_zero]

def cornerTerm (p : Fields.Params k) (u : ℕ → Lattice k) (z : Fields.Base k)
    (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Fields.Allowed p.q n then
    a n * Fields.originalProduct z (u n) ((n : ℤ) + p.r - 1) else 0

private theorem allowed_iff (q n : ℕ) :
    Fields.Allowed q n ↔ n % q = 1 % q := by
  change (n:ℤ) % q = 1 % (q:ℤ) ↔ _
  rw [← Int.natCast_emod, ← Int.natCast_one, ← Int.natCast_emod, Int.natCast_inj]

private def shifted (T : Lattice k → X → X) (f : Fin k → X → ℝ)
    (p : Fields.Params k) (i : Fin k) (x : X) : ℝ :=
  f i (T ((p.r-1) • axis i) x)

private theorem term_eq (h : PreservingAction m T) (f : Fin k → X → ℝ)
    (p : Fields.Params k) (u : Lattice k) (x : X) (n : ℕ) (i : Fin k) :
    shifted T f p i ((actor h (axis i))^[n] (T u x)) =
      f i (T (Fields.vertex u ((n : ℤ) + p.r - 1) i) x) := by
  have he : (p.r-1) • axis i + (n • axis i + u) =
      Fields.vertex u ((n : ℤ) + p.r - 1) i := by
    rw [← add_assoc, ← add_smul,axis_eq,add_comm,Fields.vertex]
    have hr := p.hr.1
    congr 2
    omega
  rw [shifted,actor_iterate,← Function.comp_apply (f := T (n • axis i)),
    ← h.2.1,← Function.comp_apply (f := T ((p.r-1) • axis i)),← h.2.1,he]

/-- The translation of the inputs carries the residue adjustment, leaving
the independent signs indexed just by the starting site. -/
theorem average_limit [IsProbabilityMeasure m] (hj : JumpGroup.{u,0})
    (h : PreservingAction m T) (hf : UnitInputs m f) (p : Fields.Params k)
    {μ : Measure (Increments (Lattice k))} [IsProbabilityMeasure μ]
    (hs : MeasurePreserving shift μ μ) (ht : ∀ᵐ c ∂μ, ThirdLog c) :
    ∀ᵐ c ∂μ, ∀ᵐ x ∂m, ∀ᵐ D ∂fair (Lattice k),
      Tendsto (mean (cornerTerm p (position c) (fun i t => f i (T t x))
        (fun n => sign (D (position c n))))) atTop (𝓝 0) := by
  have hT : Commuting m (fun i => actor h (axis i)) :=
    ⟨fun i => h.2.2 _, fun i j => actor_commute h _ _⟩
  have hf' : UnitInputs m (shifted T f p) := by
    intro i
    exact ⟨(hf i).1.comp (h.2.2 _).measurable,
      (h.2.2 _).quasiMeasurePreserving.ae (hf i).2⟩
  have hv := hj _ μ inferInstance hs ht X m inferInstance T k p.hk _ _ h hT
    (fun i t => actor_commute h _ t) hf' p.q (by have := p.hk; have := p.hq; omega) 1
  filter_upwards [Measure.ae_ae_of_ae_prod hv] with c hc
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with x hx
  filter_upwards [hx] with D hD
  unfold cornerTerm
  simpa only [jumpAverage,allowed_iff,Fields.originalProduct,term_eq h] using hD

end StationaryWords.Walks.Jumps
