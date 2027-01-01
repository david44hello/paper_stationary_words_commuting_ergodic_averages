-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpData

noncomputable section
namespace StationaryWords.Walks.Jumps

open Set MeasureTheory ProbabilityTheory Filter
universe u v

section Residues

variable {q : ℕ} [NeZero q]

private theorem residue_preserving :
    MeasurePreserving (fun a : Fin q => a + 1) (uniformOn univ) (uniformOn univ) := by
  have hm := measurable_of_countable (fun a : Fin q => a + 1)
  refine ⟨hm, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he : (fun b : Fin q => b + 1) ⁻¹' {a} = {a - 1} := by
    ext b
    exact eq_sub_iff_add_eq.symm
  rw [he, uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton]

/-- A single residue costs at most a factor of q in the first moment. -/
private theorem control_at_zero {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {u : Y × Fin q → ℕ → ℝ}
    (h : JumpControl (ν.prod (uniformOn univ)) u) :
    JumpControl ν (fun y => u (y, 0)) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  filter_upwards [hd, eventually_ge_atTop q] with s hs hqs
  obtain ⟨J, hJ, hc, hint⟩ := hs
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hatom (a : Fin q) : uniformOn univ {a} ≠ 0 := by
    simp [uniformOn_univ]
  -- The cover holds on each individual section since every residue has positive mass.
  have ha (a : Fin q) : ∀ᵐ y ∂ν, 0 ≤ J (y, a) ∧ Covers s (u (y, a)) (J (y, a)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hc] with y hy
    exact ae_iff_of_countable.mp hy a (hatom a)
  refine ⟨fun y => J (y, 0), ae_iff_of_countable.mp hJ.prod_left_ae 0 (hatom 0), ha 0, ?_⟩
  calc
    _ ≤ ∑ a : Fin q, ∫ y, J (y, a) ∂ν :=
      Finset.single_le_sum (f := fun a => ∫ y, J (y, a) ∂ν)
        (fun a _ => integral_nonneg_of_ae ((ha a).mono fun _ hy => hy.1)) (Finset.mem_univ 0)
    _ = (q : ℝ) * ∫ x, J x ∂ν.prod (uniformOn univ) := by
      rw [integral_prod_symm J hJ, integral_fintype hJ.integral_prod_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [measureReal_def, uniformOn_univ, smul_eq_mul, hq]
    _ ≤ (q : ℝ) * s ^ d := mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg _)
    _ ≤ (s : ℝ) ^ (d+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqs) (by positivity)

end Residues

/-! We extend the original left-associated product one coordinate at a time. -/

private abbrev State (G : Type v) (X : Type u) (q : ℕ) :=
  ((Increments G × X) × (G → Bool)) × Fin q

section Extension

variable {G : Type v} [AddCommGroup G] {X : Type u} [MeasurableSpace X]
  {m : Measure X} {V : G → X → X} {k : ℕ} {T : Fin k → X ≃ᵐ X}
  {q : ℕ} [NeZero q]

private def step (V : G → X → X) (T : Fin k → X ≃ᵐ X) (i : Fin k)
    (x : State G X q) : State G X q :=
  let c := x.1.1.1
  (((shift c, T i (V (c 0) x.1.1.2)), fun g => x.1.2 (g + c 0)), x.2 + 1)

private theorem step_commute (hT : Commuting m T)
    (hc : ∀ i g, Function.Commute (T i) (V g)) (i j : Fin k) :
    Function.Commute (step (q := q) V T i) (step V T j) := by
  rintro ⟨⟨⟨c, z⟩, D⟩, a⟩
  simp only [step]
  rw [← hc j _ _, ← hc i _ _, hT.2 i j _]

open scoped Fin.NatCast in
private theorem step_iterate (hV : PreservingAction m V)
    (hc : ∀ i g, Function.Commute (T i) (V g)) (i : Fin k)
    (c : Increments G) (z : X) (D : G → Bool) (n : ℕ) :
    (step (q := q) V T i)^[n] (((c, z), D), 0) =
      ((((fun t => c ((n : ℤ) + t)), (T i)^[n] (V (position c n) z)),
        fun g => D (g + position c n)), (n : Fin q)) := by
  induction n with
  | zero => simp [hV.1]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [step, shift, add_zero, Nat.cast_succ,
      position_succ, add_assoc, Function.iterate_succ_apply']
    rw [← (hc i (c n)).iterate_left n _, add_comm (position c n) (c n), hV.2.1]
    rfl

private theorem fair_add (a : G) :
    (fair G).map (fun D g => D (g + a)) = fair G := by
  let e := (Equiv.addRight a).symm
  have he : (fun (D : G → Bool) g => D (g + a)) = ⇑(e.piCongrLeft (fun _ => Bool)) := by
    funext D g
    obtain ⟨b, rfl⟩ := e.surjective g
    rw [Equiv.piCongrLeft_apply_apply]
    simp [e]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ => uniformOn univ) e

variable [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {μ : Measure (Increments G)} [IsProbabilityMeasure μ] [IsProbabilityMeasure m]

private theorem step_preserving (hs : MeasurePreserving shift μ μ)
    (hV : PreservingAction m V) (hT : Commuting m T) (i : Fin k) :
    MeasurePreserving (step (q := q) V T i)
      (((μ.prod m).prod (fair G)).prod (uniformOn univ))
      (((μ.prod m).prod (fair G)).prod (uniformOn univ)) := by
  have hv : Measurable (fun p : X × G => T i (V p.2 p.1)) :=
    measurable_from_prod_countable_left fun g =>
      (hT.1 i).measurable.comp (hV.2.2 g).measurable
  -- First extend the shift by the action on X, then by the scenery shift.
  have hbase := hs.skew_product (μc := m) (μd := m) (g := fun c z => T i (V (c 0) z))
    (hv.comp (measurable_snd.prodMk ((measurable_pi_apply 0).comp measurable_fst)))
    (ae_of_all _ fun c => ((hT.1 i).comp (hV.2.2 (c 0))).map_eq)
  have hd : Measurable (fun p : (G → Bool) × G => fun g => p.1 (g + p.2)) :=
    measurable_from_prod_countable_left fun a =>
      Measurable.of_eval fun g => measurable_pi_apply (g + a)
  have hsign := hbase.skew_product (μc := fair G) (μd := fair G)
    (g := fun x D g => D (g + x.1 0))
    (hd.comp (measurable_snd.prodMk ((measurable_pi_apply 0).comp measurable_fst.fst)))
    (ae_of_all _ fun x => fair_add (x.1 0))
  exact hsign.prod residue_preserving

end Extension

section Observations

variable {G : Type v} [AddCommGroup G] {X : Type u} [MeasurableSpace X]
  {m : Measure X} {k q : ℕ} {f : Fin k → X → ℝ}

/-- Only the distinguished factor carries the sign and residue restriction. -/
private def observe (f : Fin k → X → ℝ) (i₀ : Fin k) (r : ℕ)
    (i : Fin k) (x : State G X q) : ℝ :=
  (if i = i₀ then (if x.2.val = r % q then sign (x.1.2 0) else 0) else 1) * f i x.1.1.2

private theorem observe_unit [MeasurableSpace G] {μ : Measure (Increments G)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] [NeZero q]
    (hf : UnitInputs m f) (i₀ : Fin k) (r : ℕ) :
    UnitInputs (((μ.prod m).prod (fair G)).prod (uniformOn univ))
      (observe (q := q) f i₀ r) := by
  have hp : MeasurePreserving (fun x : State G X q => x.1.1.2)
      (((μ.prod m).prod (fair G)).prod (uniformOn univ)) m :=
    measurePreserving_snd.comp (measurePreserving_fst.comp measurePreserving_fst)
  intro i
  constructor
  · refine Measurable.mul ?_ ((hf i).1.comp hp.measurable)
    by_cases hi : i = i₀
    · simp only [ite_eq_left hi]
      have hr : MeasurableSet {x : State G X q | x.2.val = r % q} :=
        measurable_snd (Set.to_countable {a : Fin q | a.val = r % q}).measurableSet
      exact Measurable.ite hr ((measurable_of_countable sign).comp
        ((measurable_pi_apply 0).comp measurable_fst.snd)) measurable_const
    · simp only [ite_eq_right hi]
      exact measurable_const
  · filter_upwards [hp.quasiMeasurePreserving.ae (hf i).2] with x hx
    unfold observe
    split_ifs <;> simp [abs_mul, hx]

private theorem average_at_zero [NeZero q]
    {V : G → X → X} {T : Fin k → X ≃ᵐ X}
    (hV : PreservingAction m V) (hc : ∀ i g, Function.Commute (T i) (V g))
    (f : Fin k → X → ℝ) (i₀ : Fin k) (r : ℕ)
    (x : (Increments G × X) × (G → Bool)) :
    (mean fun n => ∏ i, observe f i₀ r i ((step (q := q) V T i)^[n] (x, 0))) =
      jumpAverage V T f q r x.1.1 x.1.2 x.2 := by
  rcases x with ⟨⟨c, z⟩, D⟩
  unfold jumpAverage
  apply congrArg mean
  funext n
  simp only [step_iterate hV hc, observe, zero_add, Fin.val_natCast, Finset.prod_mul_distrib]
  rw [Fintype.prod_ite_eq']
  split <;> simp

end Observations

/-- Apply the commuting-map jump bound on the skew product, then fix the initial
residue at zero. No return-frequency hypothesis on the walk is needed here. -/
public theorem skew_jumps {G : Type v} [AddCommGroup G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {μ : Measure (Increments G)} [IsProbabilityMeasure μ]
    (hs : MeasurePreserving shift μ μ) {X : Type u} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] {V : G → X → X} {k : ℕ} (hk : 3 ≤ k)
    {T : Fin k → X ≃ᵐ X} {f : Fin k → X → ℝ} (hV : PreservingAction m V)
    (hT : Commuting m T) (hc : ∀ i g, Function.Commute (T i) (V g)) (hf : UnitInputs m f)
    {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (hj : GoelJumps.{max u v}) :
    JumpControl ((μ.prod m).prod (fair G))
      (fun x => jumpAverage V T f q r x.1.1 x.1.2 x.2) := by
  let : NeZero q := ⟨by omega⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  have h := hj (State G X q) (((μ.prod m).prod (fair G)).prod (uniformOn univ))
    inferInstance k hk (step V T) (observe f i₀ r) (step_preserving hs hV hT)
    (step_commute hT hc) (observe_unit hf i₀ r)
  simpa only [average_at_zero hV hc] using control_at_zero h

end StationaryWords.Walks.Jumps
