-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Cross

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory
open scoped Classical

/-! Theorem 3.2, lines 276–287. The two partner relations encode the
repetitions from the proof of GoelFlat, Theorem 4.1, lines 585–628.
First derive the layer geometry from them, then prove both relations
on a common cell of the sampler by flipping individual fair bits. -/

variable {k q : ℕ}

/-- All keys below are taken for one common assignment of labels. -/
def AxialRepeats (A : Sites k) (a : Site k → Fin k) : Prop :=
  ∀ t ∈ A, ∃ s ∈ A, s ≠ t ∧ axialKey (a s) s = axialKey (a t) t

def PairRepeats (q : ℕ) (A : Sites k) (a : Site k → Fin k) : Prop :=
  ∀ t ∈ A, ∀ b, b ≠ a t → ∃ s ∈ A, s ≠ t ∧ ∃ d, d ≠ a s ∧
    pairKey q (a s) d (s - axis (a s) 1) = pairKey q (a t) b (t - axis (a t) 1)

theorem AxialRepeats.two_layers {A : Sites k} {a : Site k → Fin k}
    (h : AxialRepeats A a) (hne : A.Nonempty) :
    ∃ t ∈ A, ∃ s ∈ A, layer t ≠ layer s := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨s, hs, hst, he⟩ := h t ht
  have ha : a s = a t := congrArg Prod.fst he
  rw [ha] at he
  exact ⟨t, ht, s, hs, fun hl => hst (axialKey_injective_on_layer _ hl.symm he)⟩

private theorem layer_pair_indices {a b c d : Fin k} {s t : Site k}
    (he : pairKey q a b t = pairKey q c d s) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hmin : min a b = min c d := congrArg Prod.fst he
  have hmax : max a b = max c d := congrArg (fun x => x.2.1) he
  rcases le_total a b with h | h <;> rcases le_total c d with g | g <;>
    simp only [min_eq_left h, min_eq_right h, max_eq_left h, max_eq_right h,
      min_eq_left g, min_eq_right g, max_eq_left g, max_eq_right g] at hmin hmax <;>
    tauto

private theorem layer_pair_diff (hq : 0 < q) {a b : Fin k} (hb : b ≠ a)
    {s t : Site k} (he : pairKey q a b t = pairKey q a b s) :
    ∃ z : ℤ, t - s = axis a (z * q) - axis b (z * q) := by
  rcases lt_or_gt_of_ne hb with h | h
  · rw [pairKey_swap q a b t, pairKey_swap q a b s] at he
    obtain ⟨z, hz⟩ := (pairKey_eq_iff hq h s t).mp he.symm
    exact ⟨z, by rw [← neg_sub s t, hz, neg_sub]⟩
  exact (pairKey_eq_iff hq h t s).mp he

/-- The offset at the second endpoint is either the original axis or the
other one. In the latter case the displacement is one modulo q. -/
private theorem layer_pair_vertex (hq : 0 < q) {a b c d : Fin k} {s t : Site k}
    (hb : b ≠ a) (hst : s ≠ t)
    (he : pairKey q c d (s - axis c 1) = pairKey q a b (t - axis a 1)) :
    ∃ n : ℤ, n ≠ 0 ∧ s = vertex (t - axis a n) n b ∧ (c ≠ a → Allowed q n) := by
  have hk : pairKey q a b (t - axis a 1) = pairKey q a b (s - axis c 1) := by
    rw [← he]
    rcases layer_pair_indices he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pairKey_swap _ _ _ _
  obtain ⟨z, hz⟩ := layer_pair_diff hq hb hk
  have finish (n : ℤ) (hs : s = vertex (t - axis a n) n b) : n ≠ 0 := by
    rintro rfl
    exact hst (by simpa [vertex, axis] using hs)
  rcases layer_pair_indices he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs : s = vertex (t - axis c (z * q)) (z * q) d := by
      rw [sub_sub_sub_cancel_right] at hz
      unfold vertex
      calc
        s = t - (axis c (z * q) - axis d (z * q)) := by rw [← hz, sub_sub_cancel]
        _ = _ := by abel
    exact ⟨_, finish _ hs, hs, fun h => (h rfl).elim⟩
  · have hs : s = vertex (t - axis d (1 + z * q)) (1 + z * q) c := by
      funext i
      have hi := congrFun hz i
      by_cases hic : i = c <;> by_cases hid : i = d <;>
        simp [vertex, axis, hic, hid, hb, hb.symm] at hi ⊢ <;> omega
    exact ⟨_, finish _ hs, hs, fun _ => Int.add_mul_emod_self_right _ _ _⟩

/-- Choose one partner in each pair direction, and use the original
point itself at the distinguished index. -/
private structure LayerFan (q : ℕ) (S : Sites k) (a : Site k → Fin k) (t : Site k) where
  site : Fin k → Site k
  step : Fin k → ℤ
  mem : ∀ b, site b ∈ S
  nz : ∀ b, step b ≠ 0
  eq : ∀ b, site b = vertex (t - axis (a t) (step b)) (step b) b
  allowed : ∀ b, a (site b) ≠ a t → Allowed q (step b)

variable {A S : Sites k} {a : Site k → Fin k} {t : Site k}

private theorem PairRepeats.fan (h : PairRepeats q A a) (hq : 0 < q) (ht : t ∈ A) :
    Nonempty (LayerFan q (slice A (layer t)) a t) := by
  have aux (b : Fin k) : ∃ s ∈ A, ∃ n : ℤ, n ≠ 0 ∧
      s = vertex (t - axis (a t) n) n b ∧ (a s ≠ a t → Allowed q n) := by
    by_cases hb : b = a t
    · exact ⟨t, ht, 1, one_ne_zero, by simp [vertex, hb], fun h' => (h' rfl).elim⟩
    obtain ⟨s, hs, hst, d, _, he⟩ := h t ht b hb
    exact ⟨s, hs, layer_pair_vertex hq hb hst he⟩
  choose f hf n hn he ha using aux
  refine ⟨⟨f, n, fun b => Finset.mem_filter.mpr ⟨hf b, ?_⟩, hn, he, ha⟩⟩
  rw [he, layer_vertex, ← layer_vertex _ _ (a t)]
  simp [vertex]

namespace LayerFan

private theorem other (F : LayerFan q S a t) {i j : Fin k} (hi : i ≠ a t) (hij : i ≠ j) :
    F.site j i = t i := by
  rw [F.eq]
  simp [vertex, axis, hi, hij]

private theorem changed (F : LayerFan q S a t) {i : Fin k} (hi : i ≠ a t) :
    F.site i i ≠ t i := by
  rw [F.eq]
  simp [vertex, axis, hi, F.nz]

private theorem injective (F : LayerFan q S a t) : Function.Injective F.site := by
  intro i j he
  by_contra hij
  by_cases hi : i = a t
  · have hj : j ≠ a t := fun h => hij (hi.trans h.symm)
    exact F.changed hj ((congrFun he j).symm.trans (F.other hj (Ne.symm hij)))
  exact F.changed hi ((congrFun he i).trans (F.other hi hij))

private theorem size (F : LayerFan q S a t) : k ≤ S.card := by
  have hs : Finset.univ.image F.site ⊆ S := Finset.image_subset_iff.mpr fun b _ => F.mem b
  simpa [Finset.card_image_of_injective _ F.injective] using Finset.card_le_card hs

private theorem covers (F : LayerFan q S a t) (hc : S.card = k) :
    Finset.univ.image F.site = S := by
  apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun b _ => F.mem b)
  rw [Finset.card_image_of_injective _ F.injective, Finset.card_univ, Fintype.card_fin, hc]

end LayerFan

/-- At equality, starting from *any* site of this layer, every other
site can differ only at the label and at one further coordinate. -/
private theorem PairRepeats.support (h : PairRepeats q A a) (hq : 0 < q)
    (hc : (slice A (layer t)).card = k)
    {x y : Site k} (hx : x ∈ slice A (layer t)) (hy : y ∈ slice A (layer t)) :
    ∃ d, ∀ i, i ≠ a x → i ≠ d → x i = y i := by
  obtain ⟨hxA, hl⟩ := Finset.mem_filter.mp hx
  obtain ⟨F⟩ := h.fan hq hxA
  rw [← hl, ← F.covers (by rw [hl, hc])] at hy
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨d, fun _ hi hd => (F.other hi hd).symm⟩

/-- Comparing two distinct partners forces their displacements to agree.
They differ at both partner indices, so neither can use the central
label, and their central coordinates must coincide. -/
private theorem PairRepeats.compare (h : PairRepeats q A a) (hq : 0 < q)
    (hc : (slice A (layer t)).card = k) (F : LayerFan q (slice A (layer t)) a t)
    {i j : Fin k} (hi : i ≠ a t) (hj : j ≠ a t) (hij : i ≠ j) :
    Allowed q (F.step i) ∧ F.step i = F.step j := by
  obtain ⟨d, hd⟩ := h.support hq hc (F.mem i) (F.mem j)
  have h₁ : F.site i i ≠ F.site j i :=
    fun he => F.changed hi (he.trans (F.other hi hij))
  have h₂ : F.site i j ≠ F.site j j :=
    fun he => F.changed hj (he.symm.trans (F.other hj hij.symm))
  have ha : a t ≠ a (F.site i) := by
    intro he
    have hid : i = d := by
      by_contra hne
      exact h₁ (hd _ (he ▸ hi) hne)
    exact h₂ (hd _ (he ▸ hj) (fun hjd => hij (hid.trans hjd.symm)))
  have hb : a t ≠ d := by
    intro he
    have hia : i = a (F.site i) := by
      by_contra hne
      exact h₁ (hd _ hne (he ▸ hi))
    exact h₂ (hd _ (fun hja => hij (hia.trans hja.symm)) (he ▸ hj))
  refine ⟨F.allowed i ha.symm, ?_⟩
  have he := hd _ ha hb
  rw [F.eq i, F.eq j] at he
  simpa [vertex, axis, hi.symm, hj.symm] using he

theorem PairRepeats.slice_corner (h : PairRepeats q A a) (hk : 3 ≤ k) (hq : 0 < q)
    (ht : t ∈ A) (hc : (slice A (layer t)).card = k) : IsCorner q (slice A (layer t)) := by
  obtain ⟨F⟩ := h.fan hq ht
  obtain ⟨i, j, hi, hj, hij⟩ := two_other_indices hk (a t)
  have hn := (h.compare hq hc F hi.symm hj.symm hij).1
  refine ⟨t - axis (a t) (F.step i), F.step i, hn, ?_⟩
  refine (F.covers hc).symm.trans ?_
  unfold corner
  apply Finset.image_congr
  intro b _
  rw [F.eq]
  by_cases hb : b = a t
  · simp [vertex, hb]
  by_cases hbi : b = i
  · rw [hbi]
  rw [(h.compare hq hc F hb hi.symm hbi).2]

theorem layer_condition_of_repeats (hk : 3 ≤ k) (hq : 0 < q) (hne : A.Nonempty)
    (hd : AxialRepeats A a) (he : PairRepeats q A a) : LayerCondition q A := by
  refine ⟨hd.two_layers hne, fun t ht => ?_⟩
  obtain ⟨F⟩ := he.fan hq ht
  exact ⟨F.size, he.slice_corner hk hq ht⟩

/-! Restrict the integral to a single cell of the finite partition
by the colors and selection decisions on A. All three kinds of bit
flip preserve this same cell. -/

private theorem layer_nonzero_fiber {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] {ρ : Measure Ω}
    {f : Ω → ℝ} (hm : (∫ x, f x ∂ρ) ≠ 0) {g : Ω → I} (hg : Measurable g) :
    ∃ i, (∫ x in {x | g x = i}, f x ∂ρ) ≠ 0 := by
  have hf : Integrable f ρ := by
    by_contra h
    exact hm (integral_undef h)
  let E (i : I) := {x | g x = i}
  have he (i : I) : MeasurableSet (E i) := hg (measurableSet_singleton _)
  have hsum (x : Ω) : (∑ i, (E i).indicator f x) = f x := by
    simp [E, Set.indicator]
  by_contra! hzero
  apply hm
  calc
    _ = ∫ x, ∑ i, (E i).indicator f x ∂ρ := by simp only [hsum]
    _ = ∑ i, ∫ x, (E i).indicator f x ∂ρ :=
      integral_finsetSum _ (fun i _ => hf.indicator (he i))
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [integral_indicator (he i)]; exact hzero i

private theorem layer_cell (p : Params k) (ν : Measure (Base k)) (A : Sites k)
    (hm : (∫ y, X A y ∂flatLaw p ν) ≠ 0) :
    ∃ E : Set (Source k p.q), MeasurableSet E ∧
      (∀ x y : Source k p.q, x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 → (x ∈ E ↔ y ∈ E)) ∧
      (∫ x in E, X A (sample p x.1.1 x.1.2 x.2)
        ∂(ν.prod (axesLaw k)).prod (auxLaw k p.q)) ≠ 0 ∧
      ∀ x ∈ E, ∀ y ∈ E, ∀ s ∈ A, x.2.1 (layer s) = y.2.1 (layer s) ∧
        ((x.2.2.1 (layer s) : ℝ) ≤ tau p ↔ (y.2.2.1 (layer s) : ℝ) ≤ tau p) := by
  rw [flatLaw, integral_map (measurable_sample p).aemeasurable
    (measurable_X A).aestronglyMeasurable] at hm
  let g : Source k p.q → ↥A → Fin p.q × Bool := fun x s =>
    (x.2.1 (layer s.val), if (x.2.2.1 (layer s.val) : ℝ) ≤ tau p then true else false)
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro s
    exact Measurable.prodMk (by fun_prop)
      (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        measurable_const measurable_const)
  obtain ⟨i, hi⟩ := layer_nonzero_fiber hm hg
  refine ⟨{x | g x = i}, hg (measurableSet_singleton i), ?_, hi, ?_⟩
  · intro x y h₁ h₂
    simp only [Set.mem_ofPred_eq, g, h₁, h₂]
  intro x hx y hy s hs
  have he := congrFun ((show g x = i from hx).trans (show g y = i from hy).symm) ⟨s, hs⟩
  simpa [g] using he

/-! Cancellation for a single flipped factor. -/

private theorem integral_cancel_flip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (hTE : ∀ x, T x ∈ E ↔ x ∈ E)
    (f : Ω → ℝ) (hf : Measurable f)
    (hflip : ∀ x ∈ E, f (T x) = -f x) :
    (∫ x in E, f x ∂μ) = 0 := by
  have he : (fun x => E.indicator f (T x)) = fun x => -E.indicator f x := by
    funext x
    by_cases hx : x ∈ E
    · simp [Set.indicator, hTE x, hx, hflip x hx]
    · simp [Set.indicator, hTE x, hx]
  have hi : (∫ x, E.indicator f x ∂μ) = -(∫ x, E.indicator f x ∂μ) := by
    calc
      _ = ∫ x, E.indicator f x ∂(μ.map T) := by rw [hT.map_eq]
      _ = ∫ x, E.indicator f (T x) ∂μ :=
        integral_map hT.measurable.aemeasurable (hf.indicator hE).aestronglyMeasurable
      _ = _ := by rw [he, integral_neg]
  rw [integral_indicator hE] at hi
  linarith

private theorem prod_neg_at {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {f g : ι → ℝ} (i : ι) (hi : i ∈ S) (hneg : g i = -f i)
    (hrest : ∀ j ∈ S, j ≠ i → g j = f j) :
    (∏ j ∈ S, g j) = -(∏ j ∈ S, f j) := by
  have he : (∏ j ∈ S.erase i, g j) = ∏ j ∈ S.erase i, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hrest j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  rw [← Finset.mul_prod_erase S g hi, ← Finset.mul_prod_erase S f hi,
    he, hneg, neg_mul]

private theorem layer_flip_cancel {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) {T : Ω → Ω} (hp : MeasurePreserving T ρ ρ)
    (hinv : ∀ x, T x ∈ E ↔ x ∈ E) {Y : Ω → Field k} (hy : Measurable Y)
    (ht : t ∈ A) (hneg : ∀ x ∈ E, sign (Y (T x) t) = -sign (Y x t))
    (hfix : ∀ x ∈ E, ∀ s ∈ A, s ≠ t → sign (Y (T x) s) = sign (Y x s)) :
    (∫ x in E, X A (Y x) ∂ρ) = 0 := by
  refine integral_cancel_flip hE hp hinv _ ((measurable_X A).comp hy) ?_
  intro x hx
  exact prod_neg_at t ht (hneg x hx) (hfix x hx)

private theorem layer_selected_sign (p : Params k) (z : Base k) (D : Axes k) (w : Aux k p.q)
    (s : Site k) (i : Fin k) (hs : (w.2.1 (layer s) : ℝ) ≤ tau p)
    (hi : label p (w.1 (layer s)) s = i) :
    sign (sample p z D w s) = selectedValue p z D w s i := by
  have hsign (b) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
  have hval : selectedValue p z D w s i ^ 2 = 1 := by
    unfold selectedValue
    dsimp only
    simp only [mul_pow, ← Finset.prod_pow, hsign]
    split <;> norm_num
  rw [sample, ite_eq_left hs, hi]
  rcases sq_eq_one_iff.mp hval with h | h <;> norm_num [h, sign]

private theorem layer_sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private theorem fair_not_preserving : MeasurePreserving Bool.not fair fair := by
  have hm : Measurable Bool.not := measurable_of_countable _
  refine ⟨hm, Measure.ext_of_singleton fun b => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he : Bool.not ⁻¹' ({b} : Set Bool) = {(!b)} := by
    ext x
    cases x <;> cases b <;> simp
  rw [he]
  simp only [fair, ProbabilityTheory.uniformOn_univ]
  simp

private theorem fair_product_preserving {ι : Type} (g : ι → Bool → Bool)
    (hg : ∀ j, MeasurePreserving (g j) fair fair) :
    MeasurePreserving (fun f : ι → Bool => fun j => g j (f j))
      (Measure.infinitePi (fun _ : ι => fair))
      (Measure.infinitePi (fun _ : ι => fair)) := by
  have hm : ∀ j, Measurable (g j) := fun j => (hg j).measurable
  refine ⟨Measurable.of_eval fun j => (hm j).comp (measurable_pi_apply j), ?_⟩
  exact (Measure.infinitePi_map_pi (fun _ => fair) hm).trans
    (congrArg Measure.infinitePi (funext fun j => (hg j).map_eq))

/-- A single fair bit can be flipped even in an infinite family. -/
theorem layer_flip_preserving {ι : Type} [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun f : ι → Bool => fun j => if j = i then !(f j) else f j)
      (Measure.infinitePi (fun _ : ι => fair)) (Measure.infinitePi (fun _ : ι => fair)) := by
  apply fair_product_preserving (fun j b => if j = i then !b else b)
  intro j
  by_cases h : j = i
  · simp only [ite_eq_left h]
    exact fair_not_preserving
  · simp only [ite_eq_right h]
    exact MeasurePreserving.id fair

private def flipBit (t : Site k) (y : Field k) : Field k :=
  fun s => if s = t then !(y s) else y s

private def flipSource {q : ℕ} (t : Site k) (x : Source k q) : Source k q :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, flipBit t x.2.2.2.2.2)

private theorem sample_flipSource (p : Params k) (t : Site k) (x : Source k p.q)
    (hx : ¬ ((x.2.2.1 (layer t) : ℝ) ≤ tau p)) :
    sample p (flipSource t x).1.1 (flipSource t x).1.2 (flipSource t x).2 =
      flipBit t (sample p x.1.1 x.1.2 x.2) := by
  funext s
  by_cases hst : s = t
  · subst s
    simp only [sample, flipSource, flipBit, ite_true, ite_eq_right hx]
  simp only [sample, flipSource, flipBit, ite_eq_right hst]
  rfl

/-- A fresh sign at an unselected site occurs exactly once. -/
theorem layer_selected {k : ℕ} (p : Params k) (ν : Measure (Base k))
    [IsProbabilityMeasure ν] (A : Sites k) (E : Set (Source k p.q))
    (hE : MeasurableSet E)
    (hinv : ∀ x y : Source k p.q, x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 → (x ∈ E ↔ y ∈ E))
    (hm : (∫ x in E, X A (sample p x.1.1 x.1.2 x.2)
      ∂(ν.prod (axesLaw k)).prod (auxLaw k p.q)) ≠ 0)
    (t : Site k) (ht : t ∈ A)
    (hoff : ∀ x ∈ E, ¬ ((x.2.2.1 (layer t) : ℝ) ≤ tau p)) : False := by
  have : NeZero p.q := ⟨by have := p.hk; have := p.hq; omega⟩
  let T : Source k p.q → Source k p.q := flipSource t
  have hp : MeasurePreserving T ((ν.prod (axesLaw k)).prod (auxLaw k p.q))
      ((ν.prod (axesLaw k)).prod (auxLaw k p.q)) := by
    unfold auxLaw iid axesLaw
    exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
      ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
        ((MeasurePreserving.id _).prod (layer_flip_preserving t)))))
  apply hm
  apply layer_flip_cancel hE hp (fun x => hinv (T x) x rfl rfl) (measurable_sample p) ht
  · intro x hx
    rw [show T x = flipSource t x from rfl, sample_flipSource p t x (hoff x hx)]
    simp [flipBit, layer_sign_not]
  intro x hx s _ hst
  rw [show T x = flipSource t x from rfl, sample_flipSource p t x (hoff x hx)]
  simp [flipBit, hst]

private def axialFlip (i : Fin k × Site k) (D : Axes k) : Axes k :=
  fun j => if j = i then !(D j) else D j

private theorem selected_axialFlip {k : ℕ} (p : Params k) (z : Base k)
    (D : Axes k) (w : Aux k p.q) (t : Site k) (a : Fin k) :
    selectedValue p z (axialFlip (axialKey a t) D) w t a =
      -selectedValue p z D w t a := by
  simp only [selectedValue, axialFlip, ite_true,
    layer_sign_not, mul_neg, neg_mul]

/-- The axial bit must occur at another site of the same label. -/
theorem layer_axial_repeat {k : ℕ} (p : Params k) (ν : Measure (Base k))
    [IsProbabilityMeasure ν] (A : Sites k) (E : Set (Source k p.q))
    (hE : MeasurableSet E)
    (hinv : ∀ x y : Source k p.q, x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 → (x ∈ E ↔ y ∈ E))
    (hm : (∫ x in E, X A (sample p x.1.1 x.1.2 x.2)
      ∂(ν.prod (axesLaw k)).prod (auxLaw k p.q)) ≠ 0)
    (a : Site k → Fin k)
    (ha : ∀ x ∈ E, ∀ s ∈ A, (x.2.2.1 (layer s) : ℝ) ≤ tau p ∧ label p (x.2.1 (layer s)) s = a s)
    (t : Site k) (ht : t ∈ A) :
    ∃ s ∈ A, s ≠ t ∧ axialKey (a s) s = axialKey (a t) t := by
  by_contra h
  let key := axialKey (a t) t
  let T : Source k p.q → Source k p.q := fun x =>
    ((x.1.1, axialFlip key x.1.2), x.2)
  have hp : MeasurePreserving T ((ν.prod (axesLaw k)).prod (auxLaw k p.q))
      ((ν.prod (axesLaw k)).prod (auxLaw k p.q)) := by
    have := aux_probability p
    unfold axesLaw
    exact ((MeasurePreserving.id ν).prod (layer_flip_preserving key)).prod
      (MeasurePreserving.id _)
  apply hm
  apply layer_flip_cancel hE hp (fun x => hinv (T x) x rfl rfl) (measurable_sample p) ht
  · intro x hx
    obtain ⟨hs, hl⟩ := ha x hx t ht
    rw [layer_selected_sign p _ _ x.2 t (a t) hs hl,
      layer_selected_sign p _ _ x.2 t (a t) hs hl]
    exact selected_axialFlip p x.1.1 x.1.2 x.2 t (a t)
  intro x hx s hs hst
  obtain ⟨hon, hl⟩ := ha x hx s hs
  have hne : axialKey (a s) s ≠ key := fun he => h ⟨s, hs, hst, he⟩
  rw [layer_selected_sign p _ _ x.2 s (a s) hon hl,
    layer_selected_sign p _ _ x.2 s (a s) hon hl]
  simp only [selectedValue, T, axialFlip, ite_eq_right hne]

private def flipPair {k : ℕ} (u : Fin k × Fin k × Site k) (w : Pairs k) : Pairs k :=
  fun v => if v = u then !(w v) else w v

private def flipAux {k q : ℕ} (u : Fin k × Fin k × Site k) (w : Aux k q) : Aux k q :=
  (w.1, w.2.1, w.2.2.1, flipPair u w.2.2.2.1, w.2.2.2.2)

private theorem pairKey_right_eq {a b d : Fin k} {s t : Site k}
    (h : pairKey q a d s = pairKey q a b t) : d = b := by
  rcases layer_pair_indices h with h' | h'
  · exact h'.2
  · exact h'.2.trans h'.1

private theorem selected_flip_at {k : ℕ} (p : Params k) (z : Base k) (D : Axes k)
    (w : Aux k p.q) (s : Site k) (a b : Fin k) (hb : b ≠ a) :
    selectedValue p z D (flipAux (pairKey p.q a b (s - axis a 1)) w) s a =
      -selectedValue p z D w s a := by
  dsimp only [selectedValue, flipAux]
  rw [← mul_neg]
  congr 1
  refine prod_neg_at b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩) ?_ ?_
  · simp only [flipPair]
    exact layer_sign_not _
  · intro d _ hd
    have hn : pairKey p.q a d (s - axis a 1) ≠ pairKey p.q a b (s - axis a 1) :=
      fun h => hd (pairKey_right_eq h)
    simp only [flipPair, ite_eq_right hn]

private theorem selected_flip_other {k : ℕ} (p : Params k) (z : Base k) (D : Axes k)
    (w : Aux k p.q) (s : Site k) (a : Fin k) (u : Fin k × Fin k × Site k)
    (hu : ∀ d, d ≠ a → pairKey p.q a d (s - axis a 1) ≠ u) :
    selectedValue p z D (flipAux u w) s a = selectedValue p z D w s a := by
  dsimp only [selectedValue, flipAux]
  congr 1
  apply Finset.prod_congr rfl
  intro d hd
  simp only [flipPair, ite_eq_right (hu d (Finset.mem_erase.mp hd).1)]

/-- A pair bit occurs only once within its site's product. Nonzero
mean forces it to occur again at a different site. -/
theorem layer_pair_repeat {k : ℕ} (p : Params k) (ν : Measure (Base k))
    [IsProbabilityMeasure ν] (A : Sites k) (E : Set (Source k p.q))
    (hE : MeasurableSet E)
    (hinv : ∀ x y : Source k p.q, x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 → (x ∈ E ↔ y ∈ E))
    (hm : (∫ x in E, X A (sample p x.1.1 x.1.2 x.2)
      ∂(ν.prod (axesLaw k)).prod (auxLaw k p.q)) ≠ 0)
    (a : Site k → Fin k)
    (ha : ∀ x ∈ E, ∀ s ∈ A, (x.2.2.1 (layer s) : ℝ) ≤ tau p ∧ label p (x.2.1 (layer s)) s = a s)
    (t : Site k) (ht : t ∈ A) (b : Fin k) (hb : b ≠ a t) :
    ∃ s ∈ A, s ≠ t ∧ ∃ d, d ≠ a s ∧
      pairKey p.q (a s) d (s - axis (a s) 1) = pairKey p.q (a t) b (t - axis (a t) 1) := by
  by_contra h
  let u := pairKey p.q (a t) b (t - axis (a t) 1)
  have : NeZero p.q := ⟨by have := p.hk; have := p.hq; omega⟩
  let T : Source k p.q → Source k p.q := fun x => (x.1, flipAux u x.2)
  have hp : MeasurePreserving T ((ν.prod (axesLaw k)).prod (auxLaw k p.q))
      ((ν.prod (axesLaw k)).prod (auxLaw k p.q)) := by
    unfold auxLaw iid axesLaw
    exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
      ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
        ((layer_flip_preserving u).prod (MeasurePreserving.id _)))))
  apply hm
  apply layer_flip_cancel hE hp (fun x => hinv (T x) x rfl rfl) (measurable_sample p) ht
  · intro x hx
    obtain ⟨hs, hl⟩ := ha x hx t ht
    rw [layer_selected_sign p _ _ (T x).2 t (a t) hs hl,
      layer_selected_sign p _ _ x.2 t (a t) hs hl]
    exact selected_flip_at p x.1.1 x.1.2 x.2 t (a t) b hb
  intro x hx s hs hst
  obtain ⟨hon, hl⟩ := ha x hx s hs
  rw [layer_selected_sign p _ _ (T x).2 s (a s) hon hl,
    layer_selected_sign p _ _ x.2 s (a s) hon hl]
  exact selected_flip_other p x.1.1 x.1.2 x.2 s (a s) u
    (fun d hd he => h ⟨s, hs, hst, d, hd, he⟩)

/-- A nonzero moment for the concrete sampler gives simultaneous
repetitions of the axial and pair keys. -/
theorem layer_repeats (p : Params k) (ν : Measure (Base k)) [IsProbabilityMeasure ν]
    (A : Sites k) (hm : (∫ y, X A y ∂flatLaw p ν) ≠ 0) :
    ∃ a : Site k → Fin k, AxialRepeats A a ∧ PairRepeats p.q A a := by
  obtain ⟨E, hE, hinv, he, hconst⟩ := layer_cell p ν A hm
  have hne : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at he
    exact he (by simp)
  obtain ⟨y, hy⟩ := hne
  let a (s : Site k) := label p (y.2.1 (layer s)) s
  have ha : ∀ x ∈ E, ∀ s ∈ A,
      (x.2.2.1 (layer s) : ℝ) ≤ tau p ∧ label p (x.2.1 (layer s)) s = a s := by
    intro x hx s hs
    refine ⟨?_, congrArg (fun c => label p c s) (hconst x hx y hy s hs).1⟩
    by_contra hoff
    exact layer_selected p ν A E hE hinv he s hs
      (fun z hz hon => hoff ((hconst z hz x hx s hs).2.mp hon))
  exact ⟨a, layer_axial_repeat p ν A E hE hinv he a ha,
    layer_pair_repeat p ν A E hE hinv he a ha⟩

/-- The layer analysis used in Theorem 3.2, with no assumption on lines. -/
theorem layer_condition {k q : ℕ} {μ : Law k} (hc : FromConstruction q μ)
    (A : Sites k) (hne : A.Nonempty) (hm : (∫ y, X A y ∂μ) ≠ 0) : LayerCondition q A := by
  obtain ⟨p, ν, rfl, hν, rfl⟩ := hc
  have := hν.1
  obtain ⟨a, hd, he⟩ := layer_repeats p ν A hm
  exact layer_condition_of_repeats p.hk (lt_of_lt_of_le (by decide : 0 < 3) (p.hk.trans p.hq))
    hne hd he


end StationaryWords.Fields
