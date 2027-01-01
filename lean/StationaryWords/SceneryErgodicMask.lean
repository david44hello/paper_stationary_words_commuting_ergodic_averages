-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SceneryAction
public import StationaryWords.SceneryEscape
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal Pointwise

/-! An invariant event on increments and signs is insensitive to every
deterministic sign mask. We use compact approximation to reduce each test
to finitely many coordinates, then move them off the truncated mask. -/

def flipBy (u : Name) (w : Name) : Name := fun j => w j ^^ u j

def changeSigns (m : Name) : Sample → Sample := Prod.map id (flipBy m)

private def truncate (F : Finset ℤ) (m : Name) : Name :=
  fun j => if j ∈ F then m j else false

theorem fair_flip (u : Name) : MeasurePreserving (flipBy u) (fair ℤ) (fair ℤ) := by
  let ν := uniformOn (univ : Set Bool)
  have h (a : Bool) : ν.map (fun b => b ^^ a) = ν := by
    apply Measure.ext_of_singleton
    intro t
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have he : (fun b => b ^^ a) ⁻¹' {t} = {t ^^ a} := by
      ext b
      cases t <;> cases b <;> cases a <;> simp
    rw [he]
    simp only [ν, uniformOn_univ, Measure.count_singleton]
  refine ⟨?_, ?_⟩
  · exact Measurable.of_eval fun j =>
      (measurable_of_countable (fun b => b ^^ u j)).comp (measurable_pi_apply j)
  · have := Measure.infinitePi_map_pi (fun _ : ℤ => ν)
      (Y := fun _ => Bool) (f := fun i b => b ^^ u i) (fun _ => measurable_of_countable _)
    simp only [h] at this
    exact this

private theorem change_preserving (μ : WalkLaw) [IsProbabilityMeasure μ] (m : Name) :
    MeasurePreserving (changeSigns m) (μ.prod (fair ℤ)) (μ.prod (fair ℤ)) :=
  (MeasurePreserving.id μ).prod (fair_flip m)

private theorem approx {μ : Measure Sample} [IsProbabilityMeasure μ]
    {A : Set Sample} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (G : Set Sample) (F : Finset ℤ), MeasurableSet G ∧ μ Gᶜ < ε + ε ∧
      ∀ z ∈ G, ∀ w ∈ G, z.1 = w.1 →
        (∀ j ∈ F, z.2 j = w.2 j) → (z ∈ A ↔ w ∈ A) := by
  have : BorelSpace Sample := Prod.borelSpace
  have := instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace μ
  obtain ⟨K,hKA,hK,hk⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε
  obtain ⟨L,hLA,hL,hl⟩ := hA.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε
  let D (i : ℤ) := {p : Sample × Sample |
    (p.1.1, p.1.2 i) ≠ (p.2.1, p.2.2 i)}
  have hopen (i) : IsOpen (D i) := by
    unfold D
    exact isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hcov : K ×ˢ L ⊆ ⋃ i, D i := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    by_contra hn
    have h (i : ℤ) : (z.1,z.2 i) = (w.1,w.2 i) :=
      Classical.byContradiction fun h => hn (mem_iUnion.mpr ⟨i,h⟩)
    have ht := congrArg Prod.fst (h 0)
    have he : z = w := Prod.ext ht (funext fun i => congrArg Prod.snd (h i))
    exact hLA hw (he ▸ hKA hz)
  obtain ⟨F,hF⟩ := (hK.prod hL).elim_finite_subcover D hopen hcov
  refine ⟨K ∪ L, F, (hK.union hL).measurableSet, ?_, ?_⟩
  · have h : (K ∪ L)ᶜ ⊆ (A \ K) ∪ (Aᶜ \ L) := by grind
    exact (measure_mono h).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_add hk hl))
  · have forb (z w : Sample) (hz : z ∈ K) (hw : w ∈ L)
        (he : z.1 = w.1) (he' : ∀ i ∈ F, z.2 i = w.2 i) : False := by
      obtain ⟨i,hi,hne⟩ := mem_iUnion₂.mp (hF (show (z,w) ∈ K ×ˢ L from ⟨hz,hw⟩))
      exact hne (Prod.ext he (he' i hi))
    intro z hz w hw he he'
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · exact iff_of_true (hKA hz) (hKA hw)
    · exact (forb z w hz hw he he').elim
    · exact (forb w z hw hz he.symm (fun i hi => (he' i hi).symm)).elim
    · exact iff_of_false (hLA hz) (hLA hw)

private lemma simultaneous {μ : Measure Sample} [IsProbabilityMeasure μ] {D G : Set Sample}
    (hG : MeasurableSet G) {I : Type} [Fintype I] [Nonempty I]
    (f : I → Sample → Sample) (hf : ∀ i, MeasurePreserving (f i) μ μ)
    (hsmall : μ Gᶜ < μ D / Fintype.card I) :
    ∃ z ∈ D, ∀ i, f i z ∈ G := by
  by_contra h
  have hsub : D ⊆ ⋃ i, f i ⁻¹' Gᶜ := by
    intro z hz
    by_contra he
    exact h ⟨z, hz, fun i => by
      by_contra hi
      exact he (mem_iUnion.mpr ⟨i,hi⟩)⟩
  have hu := (measure_mono (μ := μ) hsub).trans (measure_iUnion_le _)
  simp only [tsum_fintype, fun i => (hf i).measure_preimage hG.compl.nullMeasurableSet,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  have h0 : (Fintype.card I : ℝ≥0∞) ≠ 0 := by positivity
  have hlt := ENNReal.mul_lt_mul_right h0 (ENNReal.natCast_ne_top _) hsmall
  rw [ENNReal.mul_div_cancel h0 (ENNReal.natCast_ne_top _)] at hlt
  exact (not_lt.mpr hu) hlt

private lemma escape_sample {μ : WalkLaw} (hp : CriticalPath 2 μ)
    (D : Finset ℤ) {δ : ℝ≥0∞} (hd : δ ≠ 0) (ht : δ ≠ ⊤) :
    ∃ n, (μ.prod (fair ℤ)) {z | position z.1 n ∈ D} < δ := by
  have := hp.1
  obtain ⟨n,hn⟩ := scenery_escape hp D (ENNReal.toReal_pos hd ht)
  have hm : MeasurableSet {c : Increments ℤ | position c n ∈ D} :=
    D.measurableSet.preimage (measurable_position n)
  have hf : MeasurePreserving Prod.fst (μ.prod (fair ℤ)) μ := measurePreserving_fst
  refine ⟨n, ?_⟩
  change (μ.prod (fair ℤ)) (Prod.fst ⁻¹' {c | position c n ∈ D}) < δ
  rw [hf.measure_preimage hm.nullMeasurableSet]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ht).mp hn

private lemma agree_after {μ : WalkLaw} (hp : CriticalPath 2 μ)
    {F : Finset ℤ} {n : ℕ} {z : Sample} (h : position z.1 n ∉ F - F)
    (m : Name) :
    let w := changeSigns (truncate F m) z
    (skew^[n] z).1 = (skew^[n] w).1 ∧
      ∀ j ∈ F, (skew^[n] z).2 j = (skew^[n] w).2 j := by
  have := hp.1
  have hi := (scenery_action hp.2.1.toMeasurePreserving).2.2
  dsimp only
  rw [hi, hi]
  refine ⟨rfl, ?_⟩
  intro j hj
  have hn : j + position z.1 n ∉ F := fun ht =>
    h (Finset.mem_sub.mpr ⟨_,ht,j,hj,by abel⟩)
  simp only [changeSigns, Prod.map, id_eq, flipBy, truncate, ite_eq_right hn, Bool.xor_false]

theorem invariant_mask {μ : WalkLaw} (hp : CriticalPath 2 μ)
    {A : Set Sample} (hA : MeasurableSet A) (hi : skew ⁻¹' A = A)
    (m : Name) : ∀ᵐ z ∂μ.prod (fair ℤ), z ∈ A ↔ changeSigns m z ∈ A := by
  have := hp.1
  let ρ := μ.prod (fair ℤ)
  let D := {z | ¬ (z ∈ A ↔ changeSigns m z ∈ A)}
  rw [ae_iff]
  change ρ D = 0
  by_contra hd
  let δ := ρ D / 2
  have hδ : δ ≠ 0 := (ENNReal.div_pos hd (show (2 : ℝ≥0∞) ≠ ∞ by finiteness)).ne'
  have ht : δ ≠ ⊤ := by unfold δ; finiteness
  let ε := δ / (Fintype.card (Bool × Bool) : ℝ≥0∞)
  have hε : ε ≠ 0 := (ENNReal.div_pos hδ (ENNReal.natCast_ne_top _)).ne'
  obtain ⟨G,F,hG,hsm,ha⟩ := approx (μ := ρ) hA
    (ENNReal.div_pos hε (show (2 : ℝ≥0∞) ≠ ∞ by finiteness)).ne'
  rw [ENNReal.add_halves] at hsm
  obtain ⟨n,hn⟩ := escape_sample hp (F-F) hδ ht
  let B := {z : Sample | position z.1 n ∈ F - F}
  have hle : δ ≤ ρ (D \ B) := by
    by_contra! h
    have hs : D ⊆ B ∪ (D \ B) := by grind
    have hl := (measure_mono hs).trans_lt
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_add hn h))
    rw [ENNReal.add_halves] at hl
    exact (lt_irrefl _ hl)
  let U := skew^[n]
  let r := changeSigns (truncate F m)
  let f (i : Bool × Bool) : Sample → Sample :=
    if i.1 then (if i.2 then U ∘ r else U) else (if i.2 then r else changeSigns m)
  have hu := (scenery_action hp.2.1.toMeasurePreserving).1.iterate n
  have hr := change_preserving μ (truncate F m)
  have hf (i) : MeasurePreserving (f i) ρ ρ := by
    unfold f
    split
    · split
      · exact hu.comp hr
      · exact hu
    · split
      · exact hr
      · exact change_preserving μ m
  have hsmall : ρ Gᶜ < ρ (D \ B) / Fintype.card (Bool × Bool) :=
    hsm.trans_le (ENNReal.div_le_div_right hle _)
  obtain ⟨z,⟨hz,hnz⟩,hg⟩ := simultaneous hG f hf hsmall
  obtain ⟨hb,hs⟩ := agree_after hp (F := F) (n := n) (z := z) hnz m
  have hinv (k : ℕ) (x : Sample) : skew^[k] x ∈ A ↔ x ∈ A := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (Set.ext_iff.mp hi _).trans ih
  apply hz
  refine (hinv n z).symm.trans ((ha (U z) (hg (true,false)) (U (r z)) (hg (true,true))
    hb hs).trans ((hinv n (r z)).trans (ha (r z) (hg (false,true)) _ (hg (false,false)) rfl ?_)))
  intro j hj
  simp [r, changeSigns, flipBy, truncate, hj]

end StationaryWords.Walks.Scenery
