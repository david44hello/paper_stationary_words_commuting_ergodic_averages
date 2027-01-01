-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Layers
public import StationaryWords.FairMoment
public import StationaryWords.MovingIndependent
public import StationaryWords.MovingPairs
public import StationaryWords.MovingColors
public import StationaryWords.MovingUniforms

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

/-! Section 3.4, with the sampler of GoelFlat Theorem 4.1. Throughout the conditional
calculation z and D are fixed. The random variables live on the same Aux
as in flatLaw, including the shared pair and rounding arrays. -/

variable {k : ℕ}

theorem moving_tau (p : Params k) : 0 < tau p ∧ tau p ≤ 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨sub_pos.mpr ((div_lt_one hl).mpr p.hh.2),
    sub_le_self _ (div_nonneg p.hh.1 hl.le)⟩

theorem moving_sample_measurable (p : Params k) (z : Base k) (D : Axes k) :
    Measurable (sample p z D) :=
  (measurable_sample p).comp
    (show Measurable (fun w : Aux k p.q => ((z, D), w)) by fun_prop)

theorem moving_abs_Y (u : Site k) (n : ℤ) (y : Field k) : |Y u n y| = 1 := by
  rcases sq_eq_one_iff.mp (X_sq (corner u n) y) with h | h <;> simp [Y, h]

namespace Moving

private abbrev Rounding := ℤ × ℤ → unitInterval
private abbrev Tail (k : ℕ) := Rounding × Pairs k × Field k
private abbrev pairLaw (k : ℕ) : Measure (Pairs k) := Measure.infinitePi fun _ => fair
private abbrev rounds : Measure Rounding := Measure.infinitePi fun _ => volume
private abbrev tailLaw (k : ℕ) : Measure (Tail k) :=
  rounds.prod ((pairLaw k).prod (iid k))

private theorem selected_sign (p : Params k) (z : Base k) (D : Axes k)
    (w : Aux k p.q) (t : Site k) (a : Fin k) (hs : (w.2.1 (layer t) : ℝ) ≤ tau p)
    (ha : label p (w.1 (layer t)) t = a) :
    sign (sample p z D w t) = selectedValue p z D w t a := by
  have hsign (b) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
  have hval : selectedValue p z D w t a ^ 2 = 1 := by
    unfold selectedValue
    dsimp only
    simp only [mul_pow, ← Finset.prod_pow, hsign]
    split <;> norm_num
  rw [sample, ite_eq_left hs, ha]
  rcases sq_eq_one_iff.mp hval with h | h <;> norm_num [h, sign]

private theorem inner (p : Params k) (z : Base k) (D : Axes k)
    (u : Site k) (n : ℤ) (hn : n ≠ 0)
    (C : ℤ → Fin p.q) (A : ℤ → unitInterval)
    (hpairs : ∀ a : Site k → Fin k,
      (∫ E : Pairs k, ∏ t ∈ corner u n, ∏ b ∈ Finset.univ.erase (a t),
        sign (E (pairKey p.q (a t) b (t - axis (a t) 1))) ∂pairLaw k) =
        if Allowed p.q n ∧ ∀ i, a (vertex u n i) = i then 1 else 0)
    (hround : (∫ U : Rounding, ∏ i : Fin k,
        (if (U (layer (vertex u n i), linear (vertex u n i)) : ℝ) ≤
          (1 + z i (vertex (vertex u n i) ((p.r : ℤ) - 1) i)) / 2 then (1 : ℝ) else -1)
        ∂rounds) = originalProduct z u (n + p.r - 1)) :
    (∫ x : Tail k, Y u n (sample p z D (C, A, x)) ∂tailLaw k) =
      if (A (layer u + n) : ℝ) ≤ tau p then
        if Allowed p.q n ∧ ∀ i, label p (C (layer u + n)) (vertex u n i) = i then
          axialProduct D u * originalProduct z u (n + p.r - 1) else 0
      else 0 := by
  have : IsProbabilityMeasure (iid k) := by unfold iid; infer_instance
  have hl (t) (ht : t ∈ corner u n) : layer t = layer u + n := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact layer_vertex u n i
  by_cases hs : (A (layer u + n) : ℝ) ≤ tau p
  · rw [ite_eq_left hs]
    let a := label p (C (layer u + n))
    let F (U : Rounding) := ∏ t ∈ corner u n,
      (if (U (layer t, linear t) : ℝ) ≤
          (1 + z (a t) (vertex t ((p.r : ℤ) - 1) (a t))) / 2 then (1 : ℝ) else -1) *
        sign (D (axialKey (a t) t))
    let G (E : Pairs k) := ∏ t ∈ corner u n, ∏ b ∈ Finset.univ.erase (a t),
      sign (E (pairKey p.q (a t) b (t - axis (a t) 1)))
    have he (x : Tail k) : Y u n (sample p z D (C, A, x)) = F x.1 * (G x.2.1 * 1) := by
      rw [mul_one, Y, X]
      unfold F G
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro t ht
      exact selected_sign p z D (C, A, x) t (a t)
        (by simpa only [hl t ht]) (by simp only [a, hl t ht])
    simp_rw [he]
    rw [integral_prod_mul (μ := rounds) (ν := (pairLaw k).prod (iid k)) F
          (fun y => G y.1 * 1),
        integral_prod_mul (μ := pairLaw k) (ν := iid k) G (fun _ => (1 : ℝ))]
    have hg := hpairs a
    change (∫ E, G E ∂pairLaw k) = _ at hg
    rw [hg, integral_const, probReal_univ, one_smul, mul_one]
    by_cases hm : Allowed p.q n ∧ ∀ i, a (vertex u n i) = i
    · rw [ite_eq_left hm, ite_eq_left hm, mul_one]
      unfold F
      simp only [corner, Finset.prod_image (vertex_injective u hn).injOn, hm.2,
        axialKey_vertex, Finset.prod_mul_distrib]
      rw [integral_mul_const, hround, mul_comm]
      rfl
    · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]
  · rw [ite_eq_right hs]
    have he (x : Tail k) : Y u n (sample p z D (C, A, x)) = 1 * (1 * X (corner u n) x.2.2) := by
      rw [one_mul, one_mul, Y, X, X]
      apply Finset.prod_congr rfl
      intro t ht
      simp only [sample, hl t ht, ite_eq_right hs]
    have hne : (corner u n).Nonempty :=
      Finset.card_pos.mp (by rw [corner_card u hn]; have := p.hk; omega)
    simp_rw [he]
    rw [integral_prod_mul (μ := rounds) (ν := (pairLaw k).prod (iid k)) (fun _ => (1 : ℝ))
          (fun y => 1 * X (corner u n) y.2),
        integral_prod_mul (μ := pairLaw k) (ν := iid k) (fun _ => (1 : ℝ)) (X (corner u n)),
        integral_X_of_fair hne (iid_fair _), mul_zero, mul_zero]

private theorem selector (p : Params k) (l : ℤ) (r : ℝ) :
    (∫ A : ℤ → unitInterval, if (A l : ℝ) ≤ tau p then r else 0
      ∂Measure.infinitePi (fun _ => volume)) = tau p * r := by
  let s : unitInterval := ⟨tau p, (moving_tau p).1.le, (moving_tau p).2⟩
  let μ : Measure (ℤ → unitInterval) := Measure.infinitePi fun _ => volume
  let B := (fun A : ℤ → unitInterval => A l) ⁻¹' Set.Iic s
  have hB : MeasurableSet B := (measurable_pi_apply l) measurableSet_Iic
  have hμ : μ.real B = tau p := by
    rw [Measure.real, show μ B = volume (Set.Iic s) by
      unfold B μ
      rw [← Measure.map_apply (measurable_pi_apply l) measurableSet_Iic,
        Measure.infinitePi_map_eval]]
    rw [unitInterval.volume_Iic, ENNReal.toReal_ofReal s.property.1]
  have he (A : ℤ → unitInterval) :
      (if (A l : ℝ) ≤ tau p then r else 0) = B.indicator (fun _ => r) A := by
    exact (Set.indicator_apply B (fun _ => r) A).symm
  simp_rw [he]
  rw [integral_indicator_const r hB, hμ, smul_eq_mul]

private theorem color (p : Params k) (l : ℤ) (r : ℝ) (P : Fin p.q → Prop)
    [DecidablePred P] :
    (∫ C : ℤ → Fin p.q, if P (C l) then r else 0
      ∂Measure.infinitePi (fun _ => uniformOn Set.univ)) =
      ((Finset.univ.filter P).card : ℝ) * (1 / p.q) * r := by
  have : NeZero p.q := ⟨by have := p.hk; have := p.hq; omega⟩
  let μ : Measure (Fin p.q) := uniformOn Set.univ
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let g (c : Fin p.q) : ℝ := if P c then r else 0
  have hg : Measurable g := measurable_of_countable _
  have he (c : Fin p.q) : μ.real {c} = 1 / p.q := by
    simp [Measure.real, μ, uniformOn_univ]
  change (∫ C : ℤ → Fin p.q, g (C l) ∂Measure.infinitePi (fun _ => μ)) = _
  rw [← integral_map (measurable_pi_apply l).aemeasurable hg.aestronglyMeasurable,
    Measure.infinitePi_map_eval, integral_fintype Integrable.of_finite]
  simp only [he, smul_eq_mul, g, mul_ite, mul_zero, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem integrate (p : Params k) (z : Base k) (D : Axes k)
    (u : Site k) (n : ℕ)
    (hinner : ∀ (C : ℤ → Fin p.q) (A : ℤ → unitInterval),
      (∫ x : Tail k, Y u n (sample p z D (C, A, x)) ∂tailLaw k) =
        if (A (layer u + n) : ℝ) ≤ tau p then
          if Allowed p.q n ∧ ∀ i, label p (C (layer u + n)) (vertex u n i) = i then
            axialProduct D u * originalProduct z u (n + (p.r : ℤ) - 1) else 0
        else 0)
    (hcolors : Allowed p.q n → (Finset.univ.filter fun c : Fin p.q =>
      ∀ i, label p c (vertex u n i) = i).card = p.q / k) :
    (∫ w, Y u n (sample p z D w) ∂auxLaw k p.q) = movingMean p z D u n := by
  have : NeZero p.q := ⟨by have := p.hk; have := p.hq; omega⟩
  have : IsProbabilityMeasure (iid k) := by unfold iid; infer_instance
  have : IsProbabilityMeasure (auxLaw k p.q) := aux_probability p
  let f (w : Aux k p.q) := Y u n (sample p z D w)
  have hf : Measurable f := (measurable_X _).comp (moving_sample_measurable p z D)
  have hi {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (g : Ω → Aux k p.q) (hg : Measurable g) : Integrable (fun x => f (g x)) μ :=
    Integrable.of_bound (hf.comp hg).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      simp only [f, Real.norm_eq_abs, moving_abs_Y, le_refl])
  let ν : Measure (ℤ → unitInterval) := Measure.infinitePi fun _ => volume
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hj (C : ℤ → Fin p.q) :
      (∫ y, f (C, y) ∂ν.prod (tailLaw k)) =
        tau p * (if Allowed p.q n ∧ ∀ i, label p (C (layer u + n)) (vertex u n i) = i then
          axialProduct D u * originalProduct z u (n + (p.r : ℤ) - 1) else 0) := by
    rw [integral_prod _ (hi _ (fun y => (C, y)) (by fun_prop))]
    unfold f
    simp_rw [hinner]
    exact selector p _ _
  change (∫ w, f w ∂(Measure.infinitePi fun _ : ℤ =>
    uniformOn (Set.univ : Set (Fin p.q))).prod (ν.prod (tailLaw k))) = _
  rw [integral_prod (ν := ν.prod (tailLaw k)) f (hi _ id measurable_id)]
  simp_rw [hj]
  rw [integral_const_mul, movingMean]
  by_cases ha : Allowed p.q n
  · simp only [ha, true_and, ↓reduceIte]
    have hcol := color p (layer u + n)
      (axialProduct D u * originalProduct z u (n + (p.r : ℤ) - 1))
      (fun c => ∀ i, label p c (vertex u n i) = i)
    have hcard := hcolors ha
    rw [hcol, hcard]
    ring
  · simp [ha]

private theorem sign_mass {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (h : ∀ x, |f x| = 1) (b : Bool) :
    μ.real (f ⁻¹' {sign b}) = (1 + sign b * ∫ x, f x ∂μ) / 2 := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simp [h])
  have he (x : Ω) :
      (f ⁻¹' {sign b}).indicator (fun _ => (1 : ℝ)) x = (1 + sign b * f x) / 2 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (h x) with hx | hx <;>
      cases b <;> norm_num [Set.indicator, sign, hx]
  have hi' := integral_indicator_const (μ := μ) (1 : ℝ) (hf (measurableSet_singleton (sign b)))
  simp only [smul_eq_mul, mul_one] at hi'
  rw [← hi']
  simp_rw [he]
  rw [integral_div, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
  simp

/-- The dummy value at zero never enters a requested cylinder. -/
private theorem cylinders (p : Params k) (z : Base k) (D : Axes k) (u : Path k)
    (hi : iIndepFun (fun (n : ℕ) (w : Aux k p.q) =>
      if n = 0 then (0 : ℝ) else Y (u n) n (sample p z D w)) (auxLaw k p.q))
    (hme : ∀ n : ℕ, 0 < n →
      (∫ w, Y (u n) n (sample p z D w) ∂auxLaw k p.q) = movingMean p z D (u n) n)
    (S : Finset ℕ) (hS : 0 ∉ S) (σ : ℕ → Bool) :
    (auxLaw k p.q).real {w | ∀ n ∈ S, Y (u n) n (sample p z D w) = sign (σ n)} =
      ∏ n ∈ S, ((1 + sign (σ n) * movingMean p z D (u n) n) / 2) := by
  have := aux_probability p
  let f (n : ℕ) (w : Aux k p.q) := if n = 0 then (0 : ℝ) else Y (u n) n (sample p z D w)
  have hn (n : ℕ) (h : n ∈ S) : n ≠ 0 := fun e => hS (e ▸ h)
  have he : {w | ∀ n ∈ S, Y (u n) n (sample p z D w) = sign (σ n)} =
      ⋂ n ∈ S, f n ⁻¹' {sign (σ n)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact forall_congr' fun n => forall_congr' fun h => by simp only [f, ite_eq_right (hn n h)]
  change iIndepFun f _ at hi
  rw [Measure.real, he, hi.measure_inter_preimage_eq_mul S
    (sets := fun n => {sign (σ n)}) (fun _ _ => measurableSet_singleton _), ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro n h
  simp only [f, ite_eq_right (hn n h)]
  rw [← Measure.real, sign_mass _ (fun w => Y (u n) n (sample p z D w))
      ((measurable_X _).comp (moving_sample_measurable p z D))
      (fun w => moving_abs_Y _ _ _) _, hme n (Nat.pos_of_ne_zero (hn n h))]

/-- The exact first moment on the original auxiliary law. This calculation
also allows starting points outside the zero layer. -/
theorem moving_integral
    (p : Params k) (z : Base k) (hz : ∀ i t, |z i t| ≤ 1) (D : Axes k)
    (u : Site k) (n : ℕ) (hn : 0 < n) :
    (∫ w, Y u n (sample p z D w) ∂auxLaw k p.q) = movingMean p z D u n := by
  have hn' : (n : ℤ) ≠ 0 := by omega
  apply integrate p z D u n _ (moving_colors p u n)
  exact fun C A => inner p z D u n hn' C A (moving_pairs p u n hn') (moving_uniforms p z hz u n hn')

/-- Exact joint conditional law with the two conditioning variables held
fixed. The hypothesis on the name is just its pointwise unit bound. -/
theorem joint (p : Params k) (z : Base k) (hz : ∀ i t, |z i t| ≤ 1)
    (D : Axes k) (u : Path k) (hu : InLayer u) (S : Finset ℕ) (hS : 0 ∉ S)
    (σ : ℕ → Bool) :
    (auxLaw k p.q).real {w | ∀ n ∈ S, Y (u n) n (sample p z D w) = sign (σ n)} =
      ∏ n ∈ S, ((1 + sign (σ n) * movingMean p z D (u n) n) / 2) :=
  cylinders p z D u (moving_independent p z D u hu)
    (fun n hn => moving_integral p z hz D (u n) n hn) S hS σ

end Moving

theorem movingmean : claimMovingmean := by
  intro k p ν hν u hu
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν.2.2.1] with x hx
  exact Moving.joint p x.1 hx x.2 u hu

/-- The joint law tested on any measurable conditioning event. In particular
this identity uses the exact source measure in the definition of flatLaw,
including events of conditioning probability zero. -/
theorem movingmean_event (p : Params k) (ν : Measure (Base k)) (hν : InputLaw ν)
    (u : Path k) (hu : InLayer u) (S : Finset ℕ) (hS : 0 ∉ S) (σ : ℕ → Bool)
    (H : Set (Base k × Axes k)) (hH : MeasurableSet H) :
    ((ν.prod (axesLaw k)).prod (auxLaw k p.q)).real
      {x | x.1 ∈ H ∧ ∀ n ∈ S, Y (u n) n (sample p x.1.1 x.1.2 x.2) = sign (σ n)} =
      ∫ x in H, ∏ n ∈ S, ((1 + sign (σ n) * movingMean p x.1 x.2 (u n) n) / 2)
        ∂ν.prod (axesLaw k) := by
  have : IsProbabilityMeasure ν := hν.1
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  have := aux_probability p
  let B := {x : Source k p.q | ∀ n ∈ S,
    Y (u n) n (sample p x.1.1 x.1.2 x.2) = sign (σ n)}
  have hB : MeasurableSet B := by
    simp only [B, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      ((measurable_X (corner (u n) n)).comp (measurable_sample p)) (measurableSet_singleton _)
  let E := (Prod.fst ⁻¹' H) ∩ B
  have hE : MeasurableSet E := (measurable_fst hH).inter hB
  change ((ν.prod (axesLaw k)).prod (auxLaw k p.q)).real E = _
  rw [← integral_indicator_one hE, integral_prod (E.indicator 1)
      ((integrable_const (1:ℝ)).indicator hE),
    ← integral_indicator hH]
  apply integral_congr_ae
  filter_upwards [movingmean k p ν hν u hu] with x hx
  by_cases h : x ∈ H
  · have he : (fun w => E.indicator (1 : Source k p.q → ℝ) (x, w)) =
        (Prod.mk x ⁻¹' B).indicator 1 := by
      funext w
      simp [E, Set.indicator, h]
    rw [he, integral_indicator_one (measurable_prodMk_left hB), Set.indicator_of_mem h]
    exact hx S hS σ
  · simp [E, Set.indicator, h]

end StationaryWords.Fields
