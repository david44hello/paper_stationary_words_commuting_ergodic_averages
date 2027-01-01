-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Layers

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

/-! Auxiliary coordinates in disjoint layers. The product lemma below permits
the five auxiliary arrays to be handled one at a time, without changing
the organization of the product space in Fields. -/

namespace Moving
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

private def Split (μ : Measure Ω) (R S : Ω → Ω → Prop) : Prop :=
  ∀ f g : Ω → ℝ, Measurable f → Measurable g →
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    (∀ x y, R x y → f x = f y) → (∀ x y, S x y → g x = g y) →
    (∫ x, f x * g x ∂μ) = (∫ x, f x ∂μ) * ∫ x, g x ∂μ

private theorem Split.prod {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R S : Ω → Ω → Prop} {T U : Ω' → Ω' → Prop}
    (h : Split μ R S) (h' : Split ν T U)
    (hr : ∀ x, R x x) (hs : ∀ x, S x x) (ht : ∀ x, T x x) (hu : ∀ x, U x x) :
    Split (μ.prod ν) (fun x y => R x.1 y.1 ∧ T x.2 y.2)
      (fun x y => S x.1 y.1 ∧ U x.2 y.2) := by
  intro f g hf hg bf bg rf sg
  have hi (a : Ω × Ω' → ℝ) (ha : Measurable a) (ba : ∀ x, |a x| ≤ 1) :
      Integrable a (μ.prod ν) :=
    Integrable.of_bound ha.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact ba x)
  have hm (a : Ω × Ω' → ℝ) (ha : Measurable a) :
      Measurable (fun x => ∫ y, a (x, y) ∂ν) :=
    (StronglyMeasurable.integral_prod_right
      (f := fun x y => a (x, y)) ha.stronglyMeasurable).measurable
  have hb (a : Ω × Ω' → ℝ) (ba : ∀ x, |a x| ≤ 1) (x : Ω) :
      |∫ y, a (x, y) ∂ν| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun y => a (x, y)) (C := 1) (ae_of_all ν fun y => by
        rw [Real.norm_eq_abs]; exact ba _)
  rw [integral_prod (fun x => f x * g x) (hi _ (hf.mul hg) (fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bf x)).trans (bg x))),
    integral_prod f (hi f hf bf), integral_prod g (hi g hg bg)]
  have he (x : Ω) :
      (∫ y, f (x, y) * g (x, y) ∂ν) =
        (∫ y, f (x, y) ∂ν) * ∫ y, g (x, y) ∂ν :=
    h' _ _ (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
      (fun _ => bf _) (fun _ => bg _) (fun _ _ hy => rf _ _ ⟨hr x, hy⟩)
      (fun _ _ hy => sg _ _ ⟨hs x, hy⟩)
  simp_rw [he]
  refine h _ _ (hm f hf) (hm g hg) (hb f bf) (hb g bg) ?_ ?_
  · intro x y hxy
    exact integral_congr_ae (ae_of_all ν fun z => rf _ _ ⟨hxy, ht z⟩)
  · intro x y hxy
    exact integral_congr_ae (ae_of_all ν fun z => sg _ _ ⟨hxy, hu z⟩)

variable {I J : Type}

private def Read (idx : ℕ → I → J) (S : Finset ℕ) (x y : J → Ω) : Prop :=
  ∀ n ∈ S, 0 < n → ∀ i, x (idx n i) = y (idx n i)

private theorem split_pi [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (idx : ℕ → I → J) (decode : J → ℤ) (hidx : ∀ n, 0 < n → ∀ i, decode (idx n i) = n)
    {S T : Finset ℕ} (hd : Disjoint S T) :
    Split (Measure.infinitePi fun _ : J => μ) (Read idx S) (Read idx T) := by
  let keys (s : Finset ℕ) := (s.erase 0).biUnion (fun n => Finset.univ.image (idx n))
  have kd : Disjoint (keys S) (keys T) := by
    apply Finset.disjoint_left.mpr
    intro j ha hb
    obtain ⟨n, hn, h⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨m, hm, g⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp g
    obtain ⟨hn', hn⟩ := Finset.mem_erase.mp hn
    obtain ⟨hm', hm⟩ := Finset.mem_erase.mp hm
    have he := congrArg decode hl
    rw [hidx m (Nat.pos_of_ne_zero hm'), hidx n (Nat.pos_of_ne_zero hn')] at he
    exact Finset.disjoint_left.mp hd hn ((Nat.cast_injective (R := ℤ) he) ▸ hm)
  let ρ := Measure.infinitePi fun _ : J => μ
  have hX : iIndepFun (fun j (x : J → Ω) => x j) ρ :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hST := hX.indepFun_finset _ _ kd (fun j => measurable_pi_apply j)
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let fill (s : Finset ℕ) (x : ↥(keys s) → Ω) (j : J) :=
    if h : j ∈ keys s then x ⟨j, h⟩ else Classical.arbitrary Ω
  have hfill (s) : Measurable (fill s) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j ∈ keys s
    · simp only [fill, dite_eq_left h]
      exact measurable_pi_apply _
    · simp [fill, h]
  have hread (s : Finset ℕ) (x : J → Ω) :
      Read idx s (fill s (fun j => x j.val)) x := by
    intro n hn hn' i
    have hi : idx n i ∈ keys s := Finset.mem_biUnion.mpr
      ⟨n, Finset.mem_erase.mpr ⟨hn'.ne', hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    simp only [fill, dite_eq_left hi]
  intro f g hf hg _ _ rf sg
  have hind : IndepFun f g ρ := by
    have he := hST.comp (hf.comp (hfill S)) (hg.comp (hfill T))
    simpa only [Function.comp_def, fun x => rf _ x (hread S x), fun x => sg _ x (hread T x)]
      using he
  exact hind.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

private theorem indep_of_split {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Finset ℕ → Ω → Ω → Prop)
    (hs : ∀ {S T}, Disjoint S T → Split μ (R S) (R T))
    (f : ℕ → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (hr : ∀ {S x y}, R S x y → ∀ n ∈ S, f n x = f n y) :
    iIndepFun f μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hm
  let B (n) := f n ⁻¹' sets n
  let E (s : Finset ℕ) := ⋂ n ∈ s, B n
  have hE (s : Finset ℕ) (h : ∀ i ∈ s, MeasurableSet (sets i)) : MeasurableSet (E s) :=
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn => hf n (h n hn)
  have hb (s : Finset ℕ) (x : Ω) : |(E s).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    simp only [Set.indicator]
    split <;> simp
  have hR (s : Finset ℕ) (x y : Ω) (h : R s x y) :
      (E s).indicator (fun _ => (1 : ℝ)) x = (E s).indicator (fun _ => (1 : ℝ)) y := by
    have he : x ∈ E s ↔ y ∈ E s := by
      simp only [E, B, Set.mem_iInter, Set.mem_preimage]
      exact forall_congr' fun n => forall_congr' fun hn => by rw [hr h n hn]
    simp only [Set.indicator, he]
  change μ (E S) = ∏ i ∈ S, μ (B i)
  induction S using Finset.induction_on with
  | empty => simp [E]
  | @insert i S hi ih =>
    have hm' : ∀ j ∈ S, MeasurableSet (sets j) :=
      fun j hj => hm j (Finset.mem_insert_of_mem hj)
    have ha := hE {i} (by simpa using hm i (Finset.mem_insert_self _ _))
    have he := hE S hm'
    have hi' := hs (Finset.disjoint_singleton_left.mpr hi)
      _ _ (measurable_const.indicator ha) (measurable_const.indicator he)
      (hb {i}) (hb S) (hR {i}) (hR S)
    have hiE : E {i} = B i := by simp [E]
    have hins : E (insert i S) = E {i} ∩ E S := by
      rw [hiE]
      ext x
      simp only [E, Set.mem_iInter, Finset.forall_mem_insert, Set.mem_inter_iff]
    have heq (x : Ω) :
        (E {i}).indicator (fun _ => (1 : ℝ)) x * (E S).indicator (fun _ => (1 : ℝ)) x =
          (E {i} ∩ E S).indicator (fun _ => (1 : ℝ)) x := by
      by_cases h : x ∈ E {i} <;> simp [Set.indicator, h]
    simp_rw [heq] at hi'
    rw [integral_indicator_const _ (ha.inter he), integral_indicator_const _ ha,
      integral_indicator_const _ he] at hi'
    simp only [smul_eq_mul, mul_one, Measure.real] at hi'
    rw [hins, Finset.prod_insert hi, ← ih hm', ← hiE]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    exact hi'.trans ENNReal.toReal_mul.symm

variable {k : ℕ}

private def layerIdx (n : ℕ) (_ : Unit) := (n : ℤ)

private def uniformIdx (u : Path k) (n : ℕ) (i : Fin k) :=
  (layer (vertex (u n) n i), linear (vertex (u n) n i))

private def pairIdx (p : Params k) (u : Path k) (n : ℕ) (i : Fin k × Fin k × Fin k) :=
  pairKey p.q i.2.1 i.2.2 (vertex (u n) n i.1 - axis i.2.1 1)

private theorem layer_sub (s t : Site k) : layer (s - t) = layer s - layer t := by
  simp [layer, Finset.sum_sub_distrib]

private theorem layer_axis (a : Fin k) (n : ℤ) : layer (axis a n) = n := by
  simp [layer, axis, Pi.single_apply]

private theorem pairIdx_layer (p : Params k) (u : Path k) (hu : InLayer u)
    (n : ℕ) (hn : 0 < n) (i : Fin k × Fin k × Fin k) :
    layer (pairIdx p u n i).2.2 + 1 = n := by
  simp [pairIdx, pairKey, layer_sub, layer_axis, layer_vertex, hu n hn]

private def same (p : Params k) (u : Path k) (S : Finset ℕ) (x y : Aux k p.q) :=
  Read layerIdx S x.1 y.1 ∧ Read layerIdx S x.2.1 y.2.1 ∧
    Read (uniformIdx u) S x.2.2.1 y.2.2.1 ∧
    Read (pairIdx p u) S x.2.2.2.1 y.2.2.2.1 ∧
    Read (fun n => vertex (u n) n) S x.2.2.2.2 y.2.2.2.2

private theorem split_aux (p : Params k) (u : Path k) (hu : InLayer u)
    {S T : Finset ℕ} (hd : Disjoint S T) :
    Split (auxLaw k p.q) (same p u S) (same p u T) := by
  have : NeZero p.q := ⟨by have := p.hk; have := p.hq; omega⟩
  have hc := split_pi (uniformOn (Set.univ : Set (Fin p.q))) layerIdx id
    (fun _ _ _ => rfl) hd
  have ha := split_pi (volume : Measure unitInterval) layerIdx id (fun _ _ _ => rfl) hd
  have hU := split_pi (volume : Measure unitInterval) (uniformIdx u) Prod.fst
    (fun n hn i => by simp [uniformIdx, layer_vertex, hu n hn]) hd
  have hE := split_pi fair (pairIdx p u) (fun j => layer j.2.2 + 1)
    (pairIdx_layer p u hu) hd
  have hV := split_pi fair (fun n => vertex (u n) n) layer
    (fun n hn i => by simp [layer_vertex, hu n hn]) hd
  refine hc.prod (ha.prod (hU.prod (hE.prod hV ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_
  all_goals simp [Read]

private theorem same_corner {p : Params k} {u : Path k} (hu : InLayer u)
    (z : Base k) (D : Axes k) {S : Finset ℕ} {x y : Aux k p.q}
    (h : same p u S x y) (n : ℕ) (hn : n ∈ S) (hn' : 0 < n) :
    Y (u n) n (sample p z D x) = Y (u n) n (sample p z D y) := by
  have hnz : (n : ℤ) ≠ 0 := by omega
  rw [Y_eq_prod _ hnz, Y_eq_prod _ hnz]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨hc, ha, hU, hE, hV⟩ := h
  have hl : layer (vertex (u n) n i) = n := by simp [layer_vertex, hu n hn']
  have hs (a : Fin k) :
      selectedValue p z D x (vertex (u n) n i) a =
        selectedValue p z D y (vertex (u n) n i) a := by
    have h₁ := hU n hn hn' i
    have h₂ (b : Fin k) := hE n hn hn' (i, a, b)
    dsimp only [uniformIdx] at h₁
    dsimp only [pairIdx] at h₂
    simp only [selectedValue, h₁, h₂]
  have hc' : x.1 n = y.1 n := hc n hn hn' ()
  have ha' : x.2.1 n = y.2.1 n := ha n hn hn' ()
  have hv' := hV n hn hn' i
  simp only [sample, hl, hc', ha', hs, hv']

end Moving

open Moving in
theorem moving_independent {k : ℕ} (p : Params k) (z : Base k) (D : Axes k)
    (u : Path k) (hu : InLayer u) :
    iIndepFun (fun (n : ℕ) (w : Aux k p.q) =>
      if n = 0 then (0 : ℝ) else Y (u n) n (sample p z D w)) (auxLaw k p.q) := by
  have := aux_probability p
  refine indep_of_split (same p u) (fun hd => split_aux p u hu hd) _ ?_ ?_
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [ite_eq_right hn]
      have hm : Measurable (sample p z D) := (measurable_sample p).comp
        (show Measurable (fun w : Aux k p.q => ((z, D), w)) by fun_prop)
      exact (measurable_X _).comp hm
  · intro S x y h n hn
    by_cases hn' : n = 0
    · simp [hn']
    · simp only [ite_eq_right hn']
      exact same_corner hu z D h n hn (Nat.pos_of_ne_zero hn')


end StationaryWords.Fields
