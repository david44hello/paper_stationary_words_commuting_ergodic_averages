-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.GridData
public import StationaryWords.Companion

noncomputable section
namespace StationaryWords.Words.Grids

open MeasureTheory Filter
open scoped ENNReal Topology

universe u
variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}

/-- Real-valued continuous tests follow by taking real parts in the given
complex-valued definition of weak convergence. -/
private lemma real_test {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {ν : ℕ → Measure Z} {ρ : Measure Z} (hw : WeakLimit ν ρ) (f : C(Z, ℝ)) :
    Tendsto (fun j => ∫ z, f z ∂ν j) atTop (𝓝 (∫ z, f z ∂ρ)) := by
  let g : C(Z, ℂ) := ⟨fun z => f z, Complex.continuous_ofReal.comp f.continuous⟩
  simpa only [Function.comp_def, g, ContinuousMap.coe_mk, integral_complex_ofReal,
    Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp (hw.2 g)

/-- Every integer shift preserves the limit law, including a negative
alignment offset. -/
private lemma shift_map {γ : Measure (Word R)} (hγ : Stationary (shift 1) γ) (d : ℤ) :
    γ.map (shift d) = γ := by
  have hnat (n : ℕ) : γ.map (shift (n : ℤ)) = γ := by
    have he : (shift (A := Disk R) 1)^[n] = shift (n : ℤ) :=
      funext fun z => StationaryTests.shift_iterate z n
    rw [← he]
    exact (hγ.2.iterate n).map_eq
  cases d with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hinv : shift (A := Disk R) (Int.negSucc n) ∘ shift (↑(n+1 : ℕ)) = id := by
      funext z j
      change z (↑(n+1 : ℕ) + (Int.negSucc n + j)) = z j
      congr 1
      omega
    calc
      _ = (γ.map (shift (↑(n+1 : ℕ)))).map (shift (Int.negSucc n)) := by rw [hnat]
      _ = γ := by
        rw [Measure.map_map (measurable_shift _) (measurable_shift _), hinv, Measure.map_id]

variable {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y} {B : Set Y}

/-- Enlarge the grid event to the condition at the given vertex. After the
measure-preserving change of variable, only the two time shifts remain. -/
private lemma vertex_term (hV : Acts X V) (hB : MeasurableSet B)
    (t : Choices k m) (i : Vertex k m) (n : ℤ) :
    ((X.μ.restrict (event V B t)).map (aligned X V t)).map (fun z => shift n (z i)) ≤
      ((X.imageLaw B).map (shift n)).map (shift (-total t i)) := by
  let T := V (position t i)
  have ht : MeasurePreserving T X.μ X.μ := hV.1 _
  have hsub : event V B t ⊆ T ⁻¹' B := fun _ hy => hy i
  have hpush : (X.μ.restrict (event V B t)).map T ≤ X.μ.restrict B :=
    (Measure.map_mono (Measure.restrict_mono_set X.μ hsub) ht.measurable).trans_eq
      (ht.restrict_preimage hB).map_eq
  let g := shift (-total t i) ∘ shift n ∘ X.word
  have hg : Measurable g :=
    (measurable_shift _).comp ((measurable_shift _).comp X.measurable_word)
  have he : (fun z : Grid k m R => shift n (z i)) ∘ aligned X V t = g ∘ T := by
    funext y j
    change X.word (T y) (-total t i + (n+j)) = X.word (T y) (n + (-total t i + j))
    rw [add_left_comm]
  have hm : Measurable (fun z : Grid k m R => shift n (z i)) :=
    (measurable_shift n).comp (measurable_pi_apply i)
  rw [Measure.map_map hm (measurable_aligned hV t), he, ← Measure.map_map hg ht.measurable]
  refine (Measure.map_mono hpush hg).trans_eq ?_
  rw [Model.imageLaw, Measure.map_map (measurable_shift n) X.measurable_word,
    Measure.map_map (measurable_shift _) ((measurable_shift _).comp X.measurable_word)]

/-- Match the two normalizations before passing to the limit. -/
private lemma finite_marginal (hV : Acts X V) (hB : MeasurableSet B) (hb : 0 < X.μ B)
    (t : Choices k m) (i : Vertex k m) (M : ℕ) :
    (translated (gridLaw X V B t) M).map (fun z => z i) ≤
      (orbitLaw (X.imageLaw B) (X.μ B) 1 M).map (shift (-total t i)) := by
  have : IsProbabilityMeasure X.μ := X.prob
  have hp : Measurable (fun z : Grid k m R => z i) := measurable_pi_apply i
  have hd : Measurable (shift (A := Disk R) (-total t i)) := measurable_shift _
  have ht (n : ℤ) : Measurable (together n : Grid k m R → Grid k m R) :=
    (continuous_together n).measurable
  rw [translated, Measure.map_smul _ hp.aemeasurable, Measure.map_finset_sum hp.aemeasurable,
    orbitLaw, Measure.map_smul _ hd.aemeasurable, Measure.map_finset_sum hd.aemeasurable,
    ENNReal.mul_inv (Or.inl hb.ne') (Or.inl (measure_ne_top _ _)),
    mul_comm (X.μ B)⁻¹, ← smul_smul]
  apply Measure.le_iff.mpr
  intro s _
  simp only [smul_apply, smul_eq_mul, sum_apply, one_mul]
  apply mul_le_mul_right
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Measure.map_map hp (ht _), gridLaw,
    Measure.map_smul _ (hp.comp (ht _)).aemeasurable, smul_apply, smul_eq_mul]
  exact mul_le_mul_right (vertex_term hV hB t i n s) _

/-- The marginal inequality of Theorem 6.1, for nonnegative continuous tests.
Stationarity absorbs the fixed alignment shift in the limiting test integral. -/
public theorem marginal_le {Y : Type*} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y} {B : Set Y} {γ : Measure (Word R)}
    {N : ℕ → ℕ} (hV : Acts X V) (hi : IntegratedAlong X B 1 N γ) {t : Choices k m}
    {σ : Measure (Grid k m R)} (h : WeakLimit (fun j => translated (gridLaw X V B t) (N j)) σ)
    (i : Vertex k m) (f : C(Word R, ℝ)) (hf : ∀ z, 0 ≤ f z) :
    (∫ z, f z ∂σ.map (fun z => z i)) ≤ ∫ z, f z ∂γ := by
  let d := -total t i
  let F : C(Grid k m R, ℝ) := ⟨fun z => f (z i), f.continuous.comp (continuous_apply i)⟩
  let G : C(Word R, ℝ) :=
    ⟨fun z => f (shift d z), f.continuous.comp (StationaryTests.continuous_shift d)⟩
  have hγ := Companion.stationary_direction X B N 1 γ hi
  have him : (∫ z, G z ∂γ) = ∫ z, f z ∂γ := by
    calc
      _ = ∫ z, f z ∂γ.map (shift d) :=
        (integral_map (measurable_shift d).aemeasurable f.continuous.aestronglyMeasurable).symm
      _ = _ := by rw [shift_map hγ d]
  rw [integral_map (measurable_pi_apply i).aemeasurable f.continuous.aestronglyMeasurable,
    ← him]
  refine le_of_tendsto_of_tendsto (real_test h F) (real_test hi.2.2.2 G) ?_
  filter_upwards [hi.2.2.1.eventually (eventually_gt_atTop 0)] with j hj
  have := Companion.probability X B hi.2.1 1 (N j) hj
  have hle := finite_marginal hV hi.1 hi.2.1 t i (N j)
  have htest := integral_mono_measure (f := f) hle (Eventually.of_forall hf)
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [integral_map (measurable_pi_apply i).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (measurable_shift _).aemeasurable f.continuous.aestronglyMeasurable] at htest
  exact htest

end StationaryWords.Words.Grids
