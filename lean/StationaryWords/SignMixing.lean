-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.TowerMixing
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Suspension

open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal

namespace Signs

abbrev Doubled := State × State
abbrev Words := Word × Word
abbrev Towers := Base × Base


open scoped Pointwise

def flipBy (u : Word) (w : Word) : Word := fun j => w j ^^ u j

def changeSigns (m : Words) : Doubled → Doubled :=
  Prod.map (Prod.map id (flipBy m.1)) (Prod.map id (flipBy m.2))

def towers : Doubled → Towers := Prod.map Prod.fst Prod.fst

def join (x : Towers) (w : Words) : Doubled := ((x.1,w.1),(x.2,w.2))

def signs (z : Doubled) (j : ℤ) := (z.1.2 j,z.2.2 j)

def truncate (F : Finset ℤ) (m : Words) : Words :=
  (fun j => if j ∈ F then m.1 j else false, fun j => if j ∈ F then m.2 j else false)

theorem fair_flip (u : Word) : MeasurePreserving (flipBy u) (Walks.fair ℤ) (Walks.fair ℤ) := by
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

variable {σ : Measure Residues} {b : Schedule} {g : Waves}

abbrev squareLaw (b : Schedule) (σ : Measure Residues) := (law b σ).prod (law b σ)
abbrev squareMap (b : Schedule) (g : Waves) := Prod.map (T b g) (T b g)

theorem change_preserving (b : Schedule) (σ : Measure Residues) [IsProbabilityMeasure σ]
    (m : Words) : MeasurePreserving (changeSigns m) (squareLaw b σ) (squareLaw b σ) := by
  have := tower_probability b σ
  have := probability b σ
  have h := MeasurePreserving.id (towerLaw b σ)
  exact (h.prod (fair_flip m.1)).prod (h.prod (fair_flip m.2))

theorem approx {μ : Measure Doubled} [IsProbabilityMeasure μ]
    {A : Set Doubled} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (G : Set Doubled) (F : Finset ℤ), MeasurableSet G ∧ μ Gᶜ < ε + ε ∧
      ∀ z ∈ G, ∀ w ∈ G, towers z = towers w →
        (∀ j ∈ F, signs z j = signs w j) → (z ∈ A ↔ w ∈ A) := by
  have : BorelSpace State := inferInstance
  have : SecondCountableTopology State := inferInstance
  have : BorelSpace Doubled := Prod.borelSpace
  have := instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace μ
  obtain ⟨K,hKA,hK,hk⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε
  obtain ⟨L,hLA,hL,hl⟩ := hA.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε
  let D (i : ℤ) := {p : Doubled × Doubled |
    (towers p.1, signs p.1 i) ≠ (towers p.2, signs p.2 i)}
  have hopen (i) : IsOpen (D i) := by
    unfold D towers signs
    exact isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hcov : K ×ˢ L ⊆ ⋃ i, D i := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    by_contra hn
    have h (i : ℤ) : (towers z,signs z i) = (towers w,signs w i) :=
      Classical.byContradiction fun h => hn (mem_iUnion.mpr ⟨i,h⟩)
    have ht := congrArg Prod.fst (h 0)
    have he : z = w := Prod.ext
      (Prod.ext (congrArg (fun x : Towers => x.1) ht) (funext fun i => congrArg (fun p : Towers × (Bool × Bool) => p.2.1) (h i)))
      (Prod.ext (congrArg (fun x : Towers => x.2) ht) (funext fun i => congrArg (fun p : Towers × (Bool × Bool) => p.2.2) (h i)))
    exact hLA hw (he ▸ hKA hz)
  obtain ⟨F,hF⟩ := (hK.prod hL).elim_finite_subcover D hopen hcov
  refine ⟨K ∪ L, F, (hK.union hL).measurableSet, ?_, ?_⟩
  · have h : (K ∪ L)ᶜ ⊆ (A \ K) ∪ (Aᶜ \ L) := by grind
    exact (measure_mono h).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_add hk hl))
  · have forb (z w : Doubled) (hz : z ∈ K) (hw : w ∈ L)
        (he : towers z = towers w) (he' : ∀ i ∈ F, signs z i = signs w i) : False := by
      obtain ⟨i,hi,hne⟩ := mem_iUnion₂.mp (hF (show (z,w) ∈ K ×ˢ L from ⟨hz,hw⟩))
      exact hne (Prod.ext he (he' i hi))
    intro z hz w hw he he'
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · exact iff_of_true (hKA hz) (hKA hw)
    · exact (forb z w hz hw he he').elim
    · exact (forb w z hw hz he.symm (fun i hi => (he' i hi).symm)).elim
    · exact iff_of_false (hLA hz) (hLA hw)

def displacement (b : Schedule) (g : Waves) (n : ℕ) (x : Base) :=
  ∑ i ∈ Finset.range n, clock b g ((up b)^[i] x)

theorem measurable_displacement (b : Schedule) (g : Waves) (n : ℕ) :
    Measurable (displacement b g n) := by
  unfold displacement
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_clock b g).comp ((measurable_up b).iterate i)

theorem iterate_T (b : Schedule) (g : Waves) (n : ℕ) (z : State) :
    (T b g)^[n] z = ((up b)^[n] z.1, fun j => z.2 (j + displacement b g n z.1)) := by
  induction n with
  | zero => simp [displacement]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, T, Function.iterate_succ_apply' (up b)]
    simp only [displacement, Finset.sum_range_succ, add_assoc]
    congr 1
    funext j
    rw [add_comm (clock b g _)]

/-- Escape in probability along some times suffices. No single sequence
of times or quantitative rate is part of this hypothesis. -/
def Escape (b : Schedule) (g : Waves) (σ : Measure Residues) : Prop :=
  ∀ D : Finset ℤ, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ n,
    towerLaw b σ {x | displacement b g n x ∈ D} < ε

theorem escape_both [IsProbabilityMeasure σ] (he : Escape b g σ)
    (F : Finset ℤ) {δ : ℝ≥0∞} (hd : δ ≠ 0) :
    ∃ n, squareLaw b σ {z | displacement b g n z.1.1 ∈ F - F ∨
      displacement b g n z.2.1 ∈ F - F} < δ := by
  have := tower_probability b σ
  have := probability b σ
  obtain ⟨n,hn⟩ := he (F-F) _ (ENNReal.div_pos hd (show (2 : ℝ≥0∞) ≠ ∞ by finiteness)).ne'
  let B := {x | displacement b g n x ∈ F-F}
  have hm : MeasurableSet B :=
    (F-F).measurableSet.preimage (measurable_displacement b g n)
  have hp : MeasurePreserving Prod.fst (law b σ) (towerLaw b σ) := measurePreserving_fst
  have h₁ : MeasurePreserving (fun z : Doubled => z.1.1) (squareLaw b σ) (towerLaw b σ) :=
    hp.comp measurePreserving_fst
  have h₂ : MeasurePreserving (fun z : Doubled => z.2.1) (squareLaw b σ) (towerLaw b σ) :=
    hp.comp measurePreserving_snd
  refine ⟨n, (measure_union_le ((fun z : Doubled => z.1.1) ⁻¹' B)
    ((fun z : Doubled => z.2.1) ⁻¹' B)).trans_lt ?_⟩
  rw [h₁.measure_preimage hm.nullMeasurableSet, h₂.measure_preimage hm.nullMeasurableSet]
  exact (ENNReal.add_lt_add hn hn).trans_eq (ENNReal.add_halves δ)

theorem square_preserving (g : Waves) (b : Schedule) (hσ : Odometer σ) :
    MeasurePreserving (squareMap b g) (squareLaw b σ) (squareLaw b σ) := by
  have := hσ.1
  have := probability b σ
  exact (T_preserving b g hσ).prod (T_preserving b g hσ)

theorem agree_after {F : Finset ℤ} {n : ℕ} {z : Doubled}
    (h : ¬(displacement b g n z.1.1 ∈ F - F ∨ displacement b g n z.2.1 ∈ F - F))
    (m : Words) :
    let w := changeSigns (truncate F m) z
    let U := (squareMap b g)^[n]
    towers (U z) = towers (U w) ∧ ∀ j ∈ F, signs (U z) j = signs (U w) j := by
  dsimp only [squareMap]
  rw [Prod.map_iterate]
  constructor
  · simp only [towers, Prod.map, iterate_T, changeSigns, id_eq]
  · intro j hj
    have h₁ : j + displacement b g n z.1.1 ∉ F := fun ht => h (Or.inl
      (Finset.mem_sub.mpr ⟨_,ht,j,hj,by abel⟩))
    have h₂ : j + displacement b g n z.2.1 ∉ F := fun ht => h (Or.inr
      (Finset.mem_sub.mpr ⟨_,ht,j,hj,by abel⟩))
    simp only [signs, Prod.map, iterate_T, changeSigns, id_eq, flipBy,
      truncate, ite_eq_right h₁, ite_eq_right h₂, Bool.xor_false]

/-- Truncating the mask to the observed coordinates has the same effect
there and no effect at time n when the translated windows escape. -/
theorem invariant_mask (hσ : Odometer σ) (he : Escape b g σ)
    {A : Set Doubled} (hA : MeasurableSet A) (hi : squareMap b g ⁻¹' A =ᵐ[squareLaw b σ] A)
    (m : Words) : ∀ᵐ z ∂squareLaw b σ, z ∈ A ↔ changeSigns m z ∈ A := by
  have := hσ.1
  have := probability b σ
  let μ := squareLaw b σ
  let D := {z | ¬ (z ∈ A ↔ changeSigns m z ∈ A)}
  rw [ae_iff]
  change μ D = 0
  by_contra hd
  let δ := μ D / 2
  have hδ : δ ≠ 0 := (ENNReal.div_pos hd (show (2 : ℝ≥0∞) ≠ ∞ by finiteness)).ne'
  let ε := δ / (Fintype.card (Bool × Bool) : ℝ≥0∞)
  have hε : ε ≠ 0 := (ENNReal.div_pos hδ (ENNReal.natCast_ne_top _)).ne'
  obtain ⟨G,F,hG,hsm,ha⟩ := approx (μ := μ) hA
    (ENNReal.div_pos hε (show (2 : ℝ≥0∞) ≠ ∞ by finiteness)).ne'
  rw [ENNReal.add_halves] at hsm
  obtain ⟨n,hn⟩ := escape_both he F hδ
  let B := {z : Doubled | displacement b g n z.1.1 ∈ F - F ∨ displacement b g n z.2.1 ∈ F - F}
  have hle : δ ≤ μ (D \ B) := by
    by_contra! h
    have hs : D ⊆ B ∪ (D \ B) := by grind
    have hl := (measure_mono hs).trans_lt
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_add hn h))
    rw [ENNReal.add_halves] at hl
    exact (lt_irrefl _ hl)
  let U := (squareMap b g)^[n]
  let r := changeSigns (truncate F m)
  let f (i : Bool × Bool) : Doubled → Doubled :=
    if i.1 then (if i.2 then U ∘ r else U) else (if i.2 then r else changeSigns m)
  have hp := square_preserving g b hσ
  have hu := hp.iterate n
  have hr := change_preserving b σ (truncate F m)
  have hf (i) : MeasurePreserving (f i) μ μ := by
    unfold f
    split
    · split
      · exact hu.comp hr
      · exact hu
    · split
      · exact hr
      · exact change_preserving b σ m
  have hsmall : μ Gᶜ < μ (D \ B) / Fintype.card (Bool × Bool) :=
    hsm.trans_le (ENNReal.div_le_div_right hle _)
  have hia := Return.invariant_iterates hp hi n
  obtain ⟨z,⟨hz,hnz⟩,⟨hi₁,hi₂⟩,hg⟩ := Return.simultaneous hG f hf hsmall
    (hia.and (hr.quasiMeasurePreserving.ae hia))
  obtain ⟨ht,hs⟩ := agree_after (b := b) (g := g) (z := z) (F := F) (n := n) hnz m
  apply hz
  refine hi₁.symm.trans ((ha (U z) (hg (true,false)) (U (r z)) (hg (true,true))
    ht hs).trans (hi₂.trans (ha (r z) (hg (false,true)) _ (hg (false,false)) rfl ?_)))
  intro j hj
  simp [r, changeSigns, signs, flipBy, truncate, hj]

def iid : Measure Words := (Walks.fair ℤ).prod (Walks.fair ℤ)

instance : IsProbabilityMeasure iid := by unfold iid; infer_instance

theorem random_mask (z : Doubled) :
    iid.map (fun m => changeSigns m z) = iid.map (join (towers z)) := by
  let f : Words → Words := Prod.map (flipBy z.1.2) (flipBy z.2.2)
  have hp : MeasurePreserving f iid iid := (fair_flip _).prod (fair_flip _)
  have hm : Measurable (join (towers z)) := by unfold join; fun_prop
  have he : (fun m => changeSigns m z) = join (towers z) ∘ f := by
    funext m
    have h (a b : Word) : flipBy a b = flipBy b a := funext fun j => Bool.xor_comm (b j) (a j)
    exact Prod.ext (Prod.ext rfl (h m.1 z.1.2)) (Prod.ext rfl (h m.2 z.2.2))
  rw [he, ← Measure.map_map hm hp.measurable, hp.map_eq]

theorem factor (hσ : Odometer σ) (he : Escape b g σ)
    {A : Set Doubled} (hA : MeasurableSet A) (hi : squareMap b g ⁻¹' A =ᵐ[squareLaw b σ] A) :
    ∃ B : Set Towers, MeasurableSet B ∧ towers ⁻¹' B =ᵐ[squareLaw b σ] A := by
  have := hσ.1
  have := probability b σ
  have hm : Measurable (fun z : Doubled × Words => changeSigns z.2 z.1) := by
    have hf : Measurable (fun x : Word × Word => flipBy x.1 x.2) := by
      apply Measurable.of_eval
      intro j
      have hv : Measurable (fun x : Word × Word => (x.2 j,x.1 j)) := by fun_prop
      exact (measurable_of_countable (fun p : Bool × Bool => p.1 ^^ p.2)).comp hv
    unfold changeSigns
    simp only [Prod.map, id_eq]
    exact (measurable_fst.fst.fst.prodMk
      (hf.comp (measurable_snd.fst.prodMk measurable_fst.fst.snd))).prodMk
      (measurable_fst.snd.fst.prodMk
      (hf.comp (measurable_snd.snd.prodMk measurable_fst.snd.snd)))
  let μ := squareLaw b σ
  have hall : ∀ᵐ p ∂iid.prod μ, p.2 ∈ A ↔ changeSigns p.1 p.2 ∈ A := by
    refine (Measure.ae_prod_iff_ae_ae ((hA.preimage measurable_snd).iff
      (hA.preimage (hm.comp measurable_swap)))).mpr ?_
    exact ae_of_all _ (invariant_mask hσ he hA hi)
  have hz : ∀ᵐ z ∂μ, ∀ᵐ m ∂iid, z ∈ A ↔ changeSigns m z ∈ A :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hall)
  let B := {x : Towers | iid (join x ⁻¹' A) = 1}
  have hj : Measurable (Function.uncurry join) := by unfold Function.uncurry join; fun_prop
  have hB : MeasurableSet B := measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν := iid) (hA.preimage hj)) measurable_const
  refine ⟨B,hB,?_⟩
  filter_upwards [hz] with z h
  change iid (join (towers z) ⁻¹' A) = 1 ↔ z ∈ A
  have hj' : Measurable (join (towers z)) := by unfold join; fun_prop
  have hm' : Measurable (fun m => changeSigns m z) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [← Measure.map_apply hj' hA, ← random_mask, Measure.map_apply hm' hA]
  by_cases hy : z ∈ A
  · have h1 : (fun m => changeSigns m z) ⁻¹' A =ᵐ[iid] univ :=
      h.mono fun _ ht => iff_of_true (ht.mp hy) (mem_univ _)
    rw [measure_congr h1, measure_univ]
    exact iff_of_true rfl hy
  · have h0 : (fun m => changeSigns m z) ⁻¹' A =ᵐ[iid] ∅ :=
      h.mono fun _ ht => iff_of_false (mt ht.mpr hy) (notMem_empty _)
    rw [measure_congr h0, measure_empty]
    exact iff_of_false zero_ne_one hy

theorem square_ergodic (hσ : Odometer σ) (hb : Interleaved b) (he : Escape b g σ) :
    Ergodic (squareMap b g) (squareLaw b σ) := by
  have := hσ.1
  have := probability b σ
  have := tower_probability b σ
  have hp := square_preserving g b hσ
  refine ⟨hp, ⟨?_⟩⟩
  intro E hE hi
  let A := toMeasurable (squareLaw b σ) E
  have hA : MeasurableSet A := measurableSet_toMeasurable _ E
  have ha : A =ᵐ[squareLaw b σ] E := hE.toMeasurable_ae_eq
  have hinv : squareMap b g ⁻¹' A =ᵐ[squareLaw b σ] A := by
    filter_upwards [hp.quasiMeasurePreserving.ae ha, hi, ha] with z h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  obtain ⟨B,hB,hba⟩ := factor hσ he hA hinv
  have hf : MeasurePreserving Prod.fst (law b σ) (towerLaw b σ) := measurePreserving_fst
  have ht : MeasurePreserving towers (squareLaw b σ) ((towerLaw b σ).prod (towerLaw b σ)) :=
    hf.prod hf
  have hu := up_square_ergodic hσ hb
  have hbi : (Prod.map (up b) (up b)) ⁻¹' B =ᵐ[(towerLaw b σ).prod (towerLaw b σ)] B := by
    rw [← ht.map_eq]
    apply (ae_map_iff ht.measurable.aemeasurable ((hB.preimage hu.measurable).iff hB)).mpr
    filter_upwards [hp.quasiMeasurePreserving.ae hba, hinv, hba] with z h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  refine Filter.EventuallyEmptyOrUniv.congr ?_ (hba.trans ha)
  have h := hu.aeconst_set hB.nullMeasurableSet hbi
  rw [eventuallyEmptyOrUniv_iff] at h ⊢
  exact h.imp (fun e => ht.quasiMeasurePreserving.ae e) (fun e => ht.quasiMeasurePreserving.ae e)

theorem construction_of_escape
    (h : ∀ σ b g, Model σ b g → Escape b g σ) : Construction :=
  construction_of_mixing fun σ b g hm => square_ergodic hm.1 hm.2.1 (h σ b g hm)

/-- Counts returns to level zero in the first n tower steps. -/
def moves (b : Schedule) (x : Base) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if ((up b)^[i] x).2 + 1 = height b ((up b)^[i] x).1 then 1 else 0

theorem valid_iterate {x : Base} (hx : x.2 < height b x.1) (n : ℕ) :
    ((up b)^[n] x).2 < height b ((up b)^[n] x).1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold up
    split
    · exact ‹_›
    · exact height_pos b _

theorem moves_le (b : Schedule) (x : Base) (n : ℕ) : moves b x n ≤ n := by
  induction n with
  | zero => simp [moves]
  | succ n ih =>
    unfold moves at *
    rw [Finset.sum_range_succ]
    split <;> omega

theorem moves_strict {x : Base} (hx : x.2 < height b x.1) :
    StrictMono (fun n => 2 * moves b x n + ((up b)^[n] x).2) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := valid_iterate hx n
  have h2 := height_le b ((up b)^[n] x).1
  simp only [moves, Finset.sum_range_succ, Function.iterate_succ_apply' (up b) n, up]
  split_ifs <;> simp only <;> omega

theorem displacement_eq {x : Base} (hx : x.2 < height b x.1) (g : Waves) (n : ℕ) :
    ((up b)^[n] x).1 = rotate^[moves b x n] x.1 ∧
    displacement b g n x = ∑ i ∈ Finset.range (moves b x n), jump g (rotate^[i] x.1) := by
  induction n with
  | zero => simp [moves, displacement]
  | succ n ih =>
    have h := valid_iterate hx n
    have hm : moves b x (n+1) = moves b x n +
        if ((up b)^[n] x).2 + 1 = height b ((up b)^[n] x).1 then 1 else 0 := by
      rw [moves, Finset.sum_range_succ]
      rfl
    have hd : displacement b g (n+1) x = displacement b g n x + clock b g ((up b)^[n] x) := by
      rw [displacement, Finset.sum_range_succ]
      rfl
    rw [hm, hd, Function.iterate_succ_apply', ih.2, clock, up]
    by_cases he : ((up b)^[n] x).2 + 1 = height b ((up b)^[n] x).1
    · simp only [ite_eq_left he, ite_eq_right (not_lt.mpr he.ge),
        Finset.sum_range_succ, Function.iterate_succ_apply' rotate]
      simp only [ih.1, and_self]
    · have hl : ((up b)^[n] x).2 + 1 < height b ((up b)^[n] x).1 := by omega
      simp only [ite_eq_right he, ite_eq_left hl, add_zero]
      exact ⟨ih.1, trivial⟩

theorem visit_bound {x : Base} (hx : x.2 < height b x.1) (g : Waves) (D : Finset ℤ) (N : ℕ) :
    ((Finset.range N).filter fun n => displacement b g n x ∈ D).card ≤
      ((Finset.range N).filter fun m =>
        (∑ i ∈ Finset.range m, jump g (rotate^[i] x.1)) ∈ D).card * 2 := by
  rw [← Finset.card_range 2, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun n => (moves b x n, ((up b)^[n] x).2)) ?_ ?_
  · intro n hn
    obtain ⟨hn,hd⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((moves_le b x n).trans_lt (Finset.mem_range.mp hn)), ?_⟩,
      Finset.mem_range.mpr ((valid_iterate hx n).trans_le (height_le b _))⟩
    rwa [← (displacement_eq hx g n).2]
  · intro i _ j _ he
    apply (moves_strict hx).injective
    exact congrArg (fun p : ℕ × ℕ => 2*p.1 + p.2) he

/-- Only frequencies along one deterministic family of positive lengths
are needed. The family may for example consist of the full periods. -/
def BaseVisits (g : Waves) (σ : Measure Residues) (N : ℕ → ℕ) : Prop :=
  ∀ᵐ s ∂σ, ∀ D : Finset ℤ, Tendsto (fun j =>
    (((Finset.range (N j)).filter fun m =>
      (∑ i ∈ Finset.range m, jump g (rotate^[i] s)) ∈ D).card : ℝ) / N j) atTop (𝓝 0)

theorem tower_visits (b : Schedule) [IsProbabilityMeasure σ] {N : ℕ → ℕ}
    (hv : BaseVisits g σ N) :
    ∀ᵐ x ∂towerLaw b σ, ∀ D : Finset ℤ, Tendsto (fun j =>
      (((Finset.range (N j)).filter fun n => displacement b g n x ∈ D).card : ℝ) / N j)
      atTop (𝓝 0) := by
  apply (ae_tower_iff b).mpr
  filter_upwards [hv] with s hs
  intro l hl D
  have hh := (hs D).mul_const 2
  rw [zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun j => by positivity) ?_
  refine Eventually.of_forall fun j => ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast visit_bound (b := b) (x := (s,l)) hl g D (N j)

theorem escape_of_visits (b : Schedule) [IsProbabilityMeasure σ] {N : ℕ → ℕ}
    (hN : ∀ᶠ j in atTop, 0 < N j) (hv : BaseVisits g σ N) : Escape b g σ := by
  have := tower_probability b σ
  let ρ := towerLaw b σ
  intro D ε hε
  by_cases he : ε = ∞
  · exact ⟨0, he.symm ▸ measure_lt_top _ _⟩
  let E (n : ℕ) : Set Base := {x | displacement b g n x ∈ D}
  have hm (n) : MeasurableSet (E n) := D.measurableSet.preimage (measurable_displacement b g n)
  let a (n : ℕ) := (E n).indicator (1 : Base → ℝ)
  let f (j : ℕ) (x : Base) := (∑ n ∈ Finset.range (N j), a n x) / (N j : ℝ)
  have ha (n) : Integrable (a n) ρ := (integrable_const (1 : ℝ)).indicator (hm n)
  have hf (j : ℕ) (x : Base) :
      f j x = (((Finset.range (N j)).filter fun n => displacement b g n x ∈ D).card : ℝ) / N j := by
    simp only [f, a, E, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
  have hlim : Tendsto (fun j => ∫ x, f j x ∂ρ) atTop (𝓝 0) := by
    rw [← integral_zero Base ℝ (μ := ρ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro j
      exact ((integrable_finsetSum _ (fun n _ => ha n)).div_const _).aestronglyMeasurable
    · intro j
      apply ae_of_all
      intro x
      rw [hf, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hn : N j = 0
      · simp [hn]
      · apply (div_le_one (by positivity : (0 : ℝ) < (N j : ℝ))).mpr
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    · filter_upwards [tower_visits b hv] with x hx
      simpa only [hf] using hx D
  obtain ⟨j,hj,hlt⟩ := (hN.and (hlim.eventually_lt_const (ENNReal.toReal_pos hε he))).exists
  unfold f at hlt
  rw [integral_div, integral_finsetSum _ (fun n _ => ha n)] at hlt
  by_contra! h
  have hn (n : ℕ) : ε.toReal ≤ ∫ x, a n x ∂ρ := by
    unfold a
    rw [integral_indicator_one (hm n)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h n)
  apply not_le_of_gt hlt
  rw [le_div_iff₀ (by positivity : 0 < (N j : ℝ)), mul_comm]
  simpa using Finset.sum_le_sum (s := Finset.range (N j)) (fun n _ => hn n)

theorem construction_of_base_visits
    (h : ∀ σ b g, Model σ b g → BaseVisits g σ id) : Construction := by
  refine construction_of_escape fun σ b g hm => ?_
  have := hm.1.1
  exact escape_of_visits b (eventually_gt_atTop 0) (h σ b g hm)

theorem construction_of_period_visits
    (h : ∀ σ b g, Model σ b g → BaseVisits g σ period) : Construction := by
  refine construction_of_escape fun σ b g hm => ?_
  have := hm.1.1
  exact escape_of_visits b (Eventually.of_forall odometer_period_pos) (h σ b g hm)


end Signs
end StationaryWords.Shift.Suspension
