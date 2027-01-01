-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpTest
public import StationaryWords.JumpSkew
public import StationaryWords.LightVisits
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

universe u v

variable {X : Type u} [MeasurableSpace X] {G : Type v} [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G]

theorem sampled_measurable {p : X → ℕ → G} {w : X → ℕ → ℝ}
    (hp : ∀ n, Measurable fun x => p x n)
    (hw : ∀ n, Measurable fun x => w x n) (N : ℕ) :
    Measurable fun z : X × (G → Bool) => sample (p z.1) (w z.1) z.2 N := by
  have he : Measurable (fun a : (G → Bool) × G => a.1 a.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  unfold sample mean signed
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun n _ => ?_) _
  exact ((measurable_of_countable sign).comp
    (he.comp (measurable_snd.prodMk ((hp n).comp measurable_fst)))).mul
      ((hw n).comp measurable_fst)

variable [AddCommGroup G] {μ : Measure (Increments G)} [IsProbabilityMeasure μ]
    {m : Measure X} [IsProbabilityMeasure m] {k : ℕ} {V : G → X → X}
    {T : Fin k → X ≃ᵐ X} {f : Fin k → X → ℝ}

private def multiplier (V : G → X → X) (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (q r : ℕ) (x : Increments G × X) (n : ℕ) : ℝ :=
  if n % q = r % q then ∏ i, f i ((T i)^[n] (V (position x.1 n) x.2)) else 0

private theorem path_measurable (n : ℕ) :
    Measurable (fun x : Increments G × X => position x.1 n) := by
  unfold position
  fun_prop

omit [IsProbabilityMeasure m] in
private theorem multiplier_measurable (hV : PreservingAction m V) (hT : Commuting m T)
    (hf : UnitInputs m f) (q r n : ℕ) :
    Measurable (fun x => multiplier V T f q r x n) := by
  have hv : Measurable (fun a : X × G => V a.2 a.1) :=
    measurable_from_prod_countable_left fun g => (hV.2.2 g).measurable
  simp only [multiplier]
  refine Measurable.ite (MeasurableSet.const _) (Finset.measurable_fun_prod _ fun i _ => ?_)
    measurable_const
  exact (hf i).1.comp (((hT.1 i).iterate n).measurable.comp
    (hv.comp (measurable_snd.prodMk (path_measurable n))))

private theorem multiplier_unit (hV : PreservingAction m V) (hT : Commuting m T)
    (hf : UnitInputs m f) (q r : ℕ) :
    ∀ᵐ x ∂μ.prod m, ∀ n, 1 ≤ n → |multiplier V T f q r x n| ≤ 1 := by
  have h : ∀ᵐ x ∂m, ∀ n : ℕ, ∀ g : G, ∀ i : Fin k, |f i ((T i)^[n] (V g x))| ≤ 1 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun g => ae_all_iff.mpr fun i =>
      (((hT.1 i).iterate n).comp (hV.2.2 g)).quasiMeasurePreserving.ae (hf i).2
  have hp : MeasurePreserving Prod.snd (μ.prod m) m := measurePreserving_snd
  filter_upwards [hp.quasiMeasurePreserving.ae h] with x hx n hn
  unfold multiplier
  split
  · rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hx n _ i
  · norm_num

theorem group_limit (hs : MeasurePreserving shift μ μ) (ht : ∀ᵐ c ∂μ, ThirdLog c)
    (hk : 3 ≤ k) (hV : PreservingAction m V) (hT : Commuting m T)
    (hc : ∀ i g, Function.Commute (T i) (V g)) (hf : UnitInputs m f)
    {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (hj : GoelJumps.{max u v}) :
    ∀ᵐ x ∂μ.prod (m.prod (fair G)),
      Tendsto (jumpAverage V T f q r x.1 x.2.1 x.2.2) atTop (𝓝 0) := by
  let path (x : Increments G × X) := position x.1
  let w := multiplier V T f q r
  have hp : MeasurePreserving Prod.fst (μ.prod m) μ := measurePreserving_fst
  have hl : ∀ᵐ x ∂μ.prod m, Light (path x) :=
    hp.quasiMeasurePreserving.ae (light_of_third hs ht)
  have eq (x : (Increments G × X) × (G → Bool)) :
      jumpAverage V T f q r x.1.1 x.1.2 x.2 = sample (path x.1) (w x.1) x.2 := by
    apply congrArg mean
    funext n
    simp only [signed,w,multiplier,path]
    split <;> simp
  have hj' := skew_jumps hs hk hV hT hc hf hq r hj
  simp only [eq] at hj'
  have hlim := sampled_limit (p := path) (w := w) hl (multiplier_unit hV hT hf q r)
    (sampled_measurable path_measurable (multiplier_measurable hV hT hf q r)) hj'
  have he := (measurePreserving_prodAssoc μ m (fair G)).symm MeasurableEquiv.prodAssoc
  filter_upwards [he.quasiMeasurePreserving.ae hlim] with x hx
  rw [eq ((x.1,x.2.1),x.2.2)]
  exact hx

/-- The group part of Theorem 4.5 from the cited scalar jump estimate. -/
theorem jump_group (hj : GoelJumps.{max u v}) : JumpGroup.{u,v} := by
  intro G _ _ _ _ μ hμ hs ht X _ m hm V k hk T f hV hT hc hf q hq r
  exact group_limit hs ht hk hV hT hc hf hq r hj

end StationaryWords.Walks.Jumps
