-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields
public import StationaryWords.Walks

@[expose] public section
noncomputable section
namespace StationaryWords.Walks.Jumps

open MeasureTheory ProbabilityTheory

/-- The full lattice name of the input observables. -/
def nameAt {k : ℕ} {X : Type*} (T : Lattice k → X → X) (f : Fin k → X → ℝ) (x : X) :
    StationaryWords.Fields.Base k := fun i t => f i (T t x)

theorem measurable_nameAt {k : ℕ} {X : Type*} [MeasurableSpace X] {m : Measure X}
    {T : Lattice k → X → X} {f : Fin k → X → ℝ}
    (ht : PreservingAction m T) (hf : UnitInputs m f) : Measurable (nameAt T f) :=
  Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (hf i).1.comp (ht.2.2 t).measurable

/-! The coupling starts with the uniform selectors in `Fields.auxLaw`. -/

private def threshold (s u : unitInterval) : Bool :=
  if (u : ℝ) ≤ (s : ℝ) then true else false

private theorem threshold_law (s : unitInterval) :
    MeasurePreserving (threshold s) volume (bernoulliMeasure true false s) := by
  have hm : Measurable (threshold s) :=
    Measurable.ite (measurableSet_le measurable_subtypeVal measurable_const)
      measurable_const measurable_const
  refine ⟨hm, Measure.ext_of_singleton fun b => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  cases b
  · have he : threshold s ⁻¹' {false} = Set.Ioi s := by
      ext u
      change (if (u : ℝ) ≤ (s : ℝ) then true else false) = false ↔ (s : ℝ) < (u : ℝ)
      simp
    rw [he, unitInterval.volume_Ioi, bernoulliMeasure_apply_singleton_right s (by decide)]
    simp [ENNReal.coe_nnreal_eq]
  · have he : threshold s ⁻¹' {true} = Set.Iic s := by
      ext u
      change (if (u : ℝ) ≤ (s : ℝ) then true else false) = true ↔ (u : ℝ) ≤ (s : ℝ)
      simp
    rw [he, unitInterval.volume_Iic, bernoulliMeasure_apply_singleton_left s (by decide)]
    simp [ENNReal.coe_nnreal_eq]

private theorem selector_law (s : unitInterval) :
    MeasurePreserving (fun u : ℤ → unitInterval => fun i => threshold s (u i))
      (Measure.infinitePi fun _ : ℤ => volume)
      (Measure.infinitePi fun _ : ℤ => bernoulliMeasure true false s) := by
  have h := threshold_law s
  refine ⟨Measurable.of_eval fun i => h.measurable.comp (measurable_pi_apply i), ?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℤ => volume) (fun _ => h.measurable)).trans
    (congrArg Measure.infinitePi (funext fun _ => h.map_eq))

/-- Exchange the first two independent arrays, leaving all later arrays intact. -/
private theorem swapFirst {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (a : Measure A) (b : Measure B) (c : Measure C)
    [SFinite a] [SFinite b] [SFinite c] :
    MeasurePreserving (fun x : A × B × C => (x.2.1, x.1, x.2.2))
      (a.prod (b.prod c)) (b.prod (a.prod c)) := by
  have hs : MeasurePreserving Prod.swap (a.prod b) (b.prod a) := Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc b a c).comp ((hs.prod (MeasurePreserving.id c)).comp
    ((measurePreserving_prodAssoc a b c).symm MeasurableEquiv.prodAssoc))

variable {k : ℕ}

private def asNoise (p : Fields.Params k) (D : Fields.Axes k) (w : Fields.Aux k p.q) :
    Noise k p.q :=
  (w.1, D, w.2.2.2.1, w.2.2.1, fun i => threshold (selectionProb p.h) (w.2.1 i), w.2.2.2.2)

private theorem asNoise_law (p : Fields.Params k) :
    MeasurePreserving (fun x : Fields.Axes k × Fields.Aux k p.q => asNoise p x.1 x.2)
      ((Fields.axesLaw k).prod (Fields.auxLaw k p.q)) (noiseLaw k p.q p.h) := by
  have : NeZero p.q := ⟨by have := p.hk; have := p.hq; omega⟩
  let colors := Measure.infinitePi fun _ : ℤ => uniformOn (Set.univ : Set (Fin p.q))
  let axes := fair (Fin k × Lattice k)
  let selectors := Measure.infinitePi fun _ : ℤ => (volume : Measure unitInterval)
  let rounds := Measure.infinitePi fun _ : ℤ × ℤ => (volume : Measure unitInterval)
  let pairs := fair (Fin k × Fin k × Lattice k)
  let fallback := fair (Lattice k)
  -- Reverse (selectors, rounds, pairs), keeping the fallback field last.
  have h₁ := swapFirst selectors rounds (pairs.prod fallback)
  have h₂ := (MeasurePreserving.id rounds).prod (swapFirst selectors pairs fallback)
  have h₃ := swapFirst rounds pairs (selectors.prod fallback)
  have h₄ := (MeasurePreserving.id pairs).prod ((MeasurePreserving.id rounds).prod
    ((selector_law (selectionProb p.h)).prod (MeasurePreserving.id fallback)))
  have htail := h₄.comp (h₃.comp (h₂.comp h₁))
  exact ((MeasurePreserving.id colors).prod ((MeasurePreserving.id axes).prod htail)).comp
    (swapFirst axes colors (selectors.prod (rounds.prod (pairs.prod fallback))))

/-! Agreement on a common outcome. Only off-diagonal pair keys are read. -/

private theorem pairKey_bridge (q : ℕ) (a b : Fin k) (hab : a ≠ b) (t : Lattice k) :
    pairKey q a b t = Fields.pairKey q a b t := by
  have hne : min a b ≠ max a b := by
    rcases le_total a b with h | h
    · rwa [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact hab.symm
  have coords (i j : Fin k) (hij : i ≠ j) :
      Function.update (Function.update t i (t i % (q : ℤ))) j (t i + t j - t i % (q : ℤ)) =
        t - (Fields.axis i (t i / (q : ℤ) * q) - Fields.axis j (t i / (q : ℤ) * q)) := by
    have hdiv := Int.emod_add_mul_ediv (t i) (q : ℤ)
    rw [mul_comm (q : ℤ)] at hdiv
    funext l
    by_cases hi : l = i
    · subst l
      simp [Fields.axis, hij]
      omega
    by_cases hj : l = j
    · subst l
      simp [Fields.axis, hij.symm]
      omega
    simp [Fields.axis, hi, hj]
  exact congrArg (fun v => (min a b, max a b, v)) (coords _ _ hne)

private theorem mask_bridge (p : Fields.Params k) (D : Fields.Axes k) (w : Fields.Aux k p.q)
    (a : Fin k) (t : Lattice k) :
    mask (asNoise p D w) a t = Fields.sign (D (Fields.axialKey a t)) *
      ∏ b ∈ Finset.univ.erase a,
        Fields.sign (w.2.2.2.1 (Fields.pairKey p.q a b (t - Fields.axis a 1))) := by
  have he : Fields.axis a 1 = axis a := by
    funext j
    by_cases h : j = a <;> simp [Fields.axis, axis, h]
  rw [he, mask]
  refine congrArg (fun v => Fields.sign (D (Fields.axialKey a t)) * v) ?_
  apply Finset.prod_congr rfl
  intro b hb
  rw [pairKey_bridge p.q a b (Finset.mem_erase.mp hb).1.symm]
  rfl

private theorem read_bridge (p : Fields.Params k) {X : Type*} [MeasurableSpace X]
    {m : Measure X} {T : Lattice k → X → X} (ht : PreservingAction m T)
    (f : Fin k → X → ℝ) (x : X) (a : Fin k) (t : Lattice k) :
    nameAt T f x a (Fields.vertex t ((p.r : ℤ) - 1) a) =
      f a (T ((p.r - 1) • axis a) (T t x)) := by
  have he : Fields.axis a ((p.r : ℤ) - 1) = (p.r - 1) • axis a := by
    have hr : 1 ≤ p.r := p.hr.1
    funext j
    by_cases h : j = a <;> simp [Fields.axis, axis, h, Nat.cast_sub hr]
  rw [nameAt, Fields.vertex, he, add_comm t, ht.2.1]
  rfl

private theorem selected_bridge (p : Fields.Params k) {X : Type*} [MeasurableSpace X]
    {m : Measure X} {T : Lattice k → X → X} (ht : PreservingAction m T)
    (f : Fin k → X → ℝ) (x : X) (D : Fields.Axes k) (w : Fields.Aux k p.q)
    (t : Lattice k) (a : Fin k) :
    Fields.selectedValue p (nameAt T f x) D w t a =
      (if (w.2.2.1 (layer t, colorOffset t) : ℝ) ≤
          (1 + f a (T ((p.r - 1) • axis a) (T t x))) / 2 then (1 : ℝ) else -1) *
        mask (asNoise p D w) a t := by
  unfold Fields.selectedValue
  dsimp only
  rw [read_bridge p ht, mul_assoc, mask_bridge]
  rfl

private theorem signedBit (s : Prop) [Decidable s] (v : ℝ) :
    (if s then (if 0 < v then true else false) else (if v < 0 then true else false)) =
      (if 0 < (if s then (1 : ℝ) else -1) * v then true else false) := by
  by_cases hs : s <;> simp [hs]

private theorem sample_bridge (p : Fields.Params k) (hk : 0 < k) {X : Type*}
    [MeasurableSpace X] {m : Measure X} {T : Lattice k → X → X} (ht : PreservingAction m T)
    (f : Fin k → X → ℝ) (x : X) (D : Fields.Axes k) (w : Fields.Aux k p.q) :
    flatField hk p.r T f (x, asNoise p D w) = Fields.sample p (nameAt T f x) D w := by
  have hs (u : unitInterval) :
      threshold (selectionProb p.h) u = true ↔ (u : ℝ) ≤ Fields.tau p := by
    have hh : p.h ∈ entropyRange := ⟨p.hh.1, p.hh.2.le⟩
    simp [threshold, selectionProb_val hh, Fields.tau]
  funext t
  simp only [flatField, Fields.sample, selected_bridge p ht, asNoise, hs]
  -- The slot and label coincide definitionally, as do the two layer and linear forms.
  let a := slot hk (w.1 (layer t)) t
  exact congrArg (fun b : Bool =>
      if (w.2.1 (layer t) : ℝ) ≤ Fields.tau p then b else w.2.2.2.2 t)
    (signedBit ((w.2.2.1 (layer t, colorOffset t) : ℝ) ≤
      (1 + f a (T ((p.r - 1) • axis a) (T t x))) / 2) (mask (asNoise p D w) a t))

/-- Both laws are pushforwards of the same base point and six independent arrays. -/
theorem flat_bridge {k : ℕ} (p : StationaryWords.Fields.Params k) {X : Type*}
    [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {T : Lattice k → X → X}
    {f : Fin k → X → ℝ} (ht : PreservingAction m T) (hf : UnitInputs m f) :
    flatLaw (by have := p.hk; omega : 0 < k) p.q p.r p.h m T f =
    StationaryWords.Fields.flatLaw p (m.map (nameAt T f)) := by
  have hk : 0 < k := by have := p.hk; omega
  have : IsProbabilityMeasure (Fields.axesLaw k) := by unfold Fields.axesLaw; infer_instance
  have : IsProbabilityMeasure (Fields.auxLaw k p.q) := Fields.aux_probability p
  let μ := (m.prod (Fields.axesLaw k)).prod (Fields.auxLaw k p.q)
  have hw := ((MeasurePreserving.id m).prod (asNoise_law p)).comp
    (measurePreserving_prodAssoc m (Fields.axesLaw k) (Fields.auxLaw k p.q))
  have hn := (((measurable_nameAt ht hf).measurePreserving m).prod
    (MeasurePreserving.id (Fields.axesLaw k))).prod (MeasurePreserving.id (Fields.auxLaw k p.q))
  have hm := measurable_flatField (q := p.q) (T := T) (f := f) hk p.r
    (fun t => (ht.2.2 t).measurable) (fun i => (hf i).1)
  unfold flatLaw Fields.flatLaw
  rw [← hw.map_eq, ← hn.map_eq, Measure.map_map hm hw.measurable,
    Measure.map_map (Fields.measurable_sample p) hn.measurable]
  exact congrArg (fun g => μ.map g) (funext fun x => sample_bridge p hk ht f x.1.1 x.1.2 x.2)

end StationaryWords.Walks.Jumps
