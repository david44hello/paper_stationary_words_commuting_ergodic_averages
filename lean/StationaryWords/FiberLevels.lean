-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FiberData
public import StationaryWords.Words

@[expose] public section
noncomputable section
namespace StationaryWords.Words.Grids

open Set MeasureTheory Filter Topology
open scoped Classical

variable {Y : Type*} [MeasurableSpace Y] {k : ℕ} {R : ℝ}

/-! The level sets in Theorem 6.2 use actual limits along the positive integers.
All counting and translation statements below hold pointwise. -/

private def pulledWord (X : Model k R Y) (i : Fin k) (n : ℕ) (y : Y) : Word R :=
  shift (-(n : ℤ)) (X.word ((X.T i)^[n] y))

private theorem undo_shift (t : ℤ) (z : Word R) : shift (-t) (shift t z) = z := by
  funext m
  simp [shift, ← add_assoc]

private theorem hit_pulledWord (X : Model k R Y) (B : Set Y) (i : Fin k)
    (y : Y) (z : Word R) (n : ℕ) :
    hit X B i y z n =
      if (X.T i)^[n] y ∈ B ∧ pulledWord X i n y = z then 1 else 0 := by
  have he : X.word ((X.T i)^[n] y) = shift n z ↔ pulledWord X i n y = z := by
    unfold pulledWord
    constructor
    · intro h
      rw [h, undo_shift]
    · intro h
      rw [← h]
      funext m
      simp [shift, ← add_assoc]
  simp only [hit, he]

/-- A positive limiting frequency supplies an actual positive return time. -/
private theorem exists_level_hit (X : Model k R Y) (B : Set Y) (i : Fin k)
    (M : ℕ) (hM : 1 ≤ M) (y : Y) (z : Word R) (hz : z ∈ levels X B i M y) :
    ∃ n : ℕ, 1 ≤ n ∧ (X.T i)^[n] y ∈ B ∧ pulledWord X i n y = z := by
  obtain ⟨p, hp, hlim⟩ := hz
  have hpos : 0 < p := lt_of_lt_of_le (by positivity) hp
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds hpos)).exists
  have hsum : ∑ n ∈ Finset.Icc 1 N, hit X B i y z n ≠ 0 := by
    intro h
    simp [freq, h] at hN
  obtain ⟨n, hn, hhit⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨n, (Finset.mem_Icc.mp hn).1, ?_⟩
  by_contra h
  rw [hit_pulledWord, ite_eq_right h] at hhit
  exact hhit rfl

/-- At each time there is at most one possible word, even before passing to limits. -/
private theorem sum_freq_le_one (X : Model k R Y) (B : Set Y) (i : Fin k)
    (y : Y) (s : Finset (Word R)) (N : ℕ) (hN : 0 < N) :
    ∑ z ∈ s, freq X B i y z N ≤ 1 := by
  unfold freq
  rw [← Finset.sum_div, div_le_iff₀ (by positivity : 0 < (N : ℝ)), one_mul, Finset.sum_comm]
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : (X.T i)^[n] y ∈ B
      · simp only [hit_pulledWord, hn, true_and, Finset.sum_ite_eq]
        split <;> norm_num
      · simp [hit_pulledWord, hn]
    _ = N := by simp [Nat.card_Icc]

private theorem levels_finset_bound (X : Model k R Y) (B : Set Y) (i : Fin k)
    (M : ℕ) (hM : 1 ≤ M) (y : Y) (s : Finset (Word R))
    (hs : (s : Set (Word R)) ⊆ levels X B i M y) : s.card ≤ M := by
  let p : Word R → ℝ := fun z => limsup (freq X B i y z) atTop
  have hp : ∀ z ∈ s, 1 / (M : ℝ) ≤ p z ∧ Tendsto (freq X B i y z) atTop (𝓝 (p z)) := by
    intro z hz
    obtain ⟨q, hq, hlim⟩ := hs hz
    have heq : p z = q := hlim.limsup_eq
    rw [heq]
    exact ⟨hq, hlim⟩
  have hlim := tendsto_finsetSum s (fun z hz => (hp z hz).2)
  have hsum : ∑ z ∈ s, p z ≤ 1 := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact sum_freq_le_one X B i y s N hN
  have hdiv : (s.card : ℝ) / M ≤ 1 := calc
    _ = ∑ _z ∈ s, 1 / (M : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ z ∈ s, p z := Finset.sum_le_sum fun z hz => (hp z hz).1
    _ ≤ 1 := hsum
  rw [div_le_iff₀ (by positivity : 0 < (M : ℝ)), one_mul] at hdiv
  exact_mod_cast hdiv

private theorem levels_size (X : Model k R Y) (B : Set Y) (i : Fin k)
    (M : ℕ) (hM : 1 ≤ M) (y : Y) :
    (levels X B i M y).Finite ∧ (levels X B i M y).ncard ≤ M := by
  have hb := levels_finset_bound X B i M hM y
  have hf : (levels X B i M y).Finite := by
    by_contra hinf
    obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
    have hs' := hb s hs
    rw [he] at hs'
    exact Nat.not_succ_le_self M hs'
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact hb _ hf.coe_toFinset.subset

/-! Translating a window removes the first term and adds the next term. -/

private theorem hit_translate (X : Model k R Y) (B : Set Y) (i : Fin k)
    (y : Y) (z : Word R) (n : ℕ) :
    hit X B i (X.T i y) (shift 1 z) n = hit X B i y z (n + 1) := by
  have he : shift n (shift 1 z) = shift ((n + 1 : ℕ) : ℤ) z := by
    funext m
    simp [shift, add_assoc, add_left_comm]
  unfold hit
  rw [he]
  rfl

private theorem freq_translate_dist (X : Model k R Y) (B : Set Y) (i : Fin k)
    (y : Y) (z : Word R) :
    Tendsto (fun N => dist (freq X B i (X.T i y) (shift 1 z) N) (freq X B i y z N))
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [Real.dist_eq, freq, hit_translate, ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_Icc_sub hN (hit X B i y z), abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold hit
  split_ifs <;> norm_num

private theorem levels_translate (X : Model k R Y) (B : Set Y) (i : Fin k)
    (M : ℕ) (y : Y) : levels X B i M (X.T i y) = shift 1 '' levels X B i M y := by
  have hiff (z : Word R) :
      shift 1 z ∈ levels X B i M (X.T i y) ↔ z ∈ levels X B i M y := by
    have hd := freq_translate_dist X B i y z
    constructor
    · rintro ⟨p, hp, hlim⟩
      exact ⟨p, hp, hlim.congr_dist hd⟩
    · rintro ⟨p, hp, hlim⟩
      exact ⟨p, hp, hlim.congr_dist (by simpa only [dist_comm] using hd)⟩
  apply Set.Subset.antisymm
  · intro z hz
    have he : shift 1 (shift (-1) z) = z := by simpa using undo_shift (-1) z
    exact ⟨shift (-1) z, (hiff _).mp (he.symm ▸ hz), he⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hiff z).mpr hz

/-! Measurability for an arbitrary measurable choice of test word. -/

private theorem measurableSet_mem_levels (X : Model k R Y) {B : Set Y} (hB : MeasurableSet B)
    (i : Fin k) (M : ℕ) {f : Y → Word R} (hf : Measurable f) :
    MeasurableSet {y | f y ∈ levels X B i M y} := by
  let F (N : ℕ) (y : Y) := freq X B i y (f y) N
  have hF : ∀ N, Measurable (F N) := by
    intro N
    unfold F freq
    refine Measurable.div (Finset.measurable_fun_sum _ ?_) measurable_const
    intro n _
    have ht := (X.T i).measurable.iterate n
    have he := measurableSet_eq_fun (X.measurable_word.comp ht) ((measurable_shift n).comp hf)
    exact Measurable.ite ((ht hB).inter he) measurable_const measurable_const
  let g (y : Y) := limsup (fun N => F N y) atTop
  have hg : Measurable g := Measurable.limsup hF
  have heq : {y | f y ∈ levels X B i M y} =
      {y | 1 / (M : ℝ) ≤ g y} ∩ {y | Tendsto (fun N => F N y) atTop (𝓝 (g y))} := by
    ext y
    constructor
    · rintro ⟨p, hp, hlim⟩
      have he : g y = p := hlim.limsup_eq
      change 1 / (M : ℝ) ≤ g y ∧ Tendsto (fun N => F N y) atTop (𝓝 (g y))
      rw [he]
      exact ⟨hp, hlim⟩
    · rintro ⟨hp, hlim⟩
      exact ⟨g y, hp, hlim⟩
  rw [heq]
  exact (measurableSet_le measurable_const hg).inter (measurableSet_tendsto_fun hF hg)

theorem measurableSet_word_mem_levels (X : Model k R Y) {B : Set Y} (hB : MeasurableSet B)
    (i : Fin k) (M : ℕ) : MeasurableSet {y | X.word y ∈ levels X B i M y} :=
  measurableSet_mem_levels X hB i M X.measurable_word

/-! A slot is indexed by the number of distinct earlier returns. Only first
occurrences are counted, so two occupied times cannot share a slot. -/

section Enumeration

variable {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z]

private def firstAt (A : ℕ → Set Y) (f : ℕ → Y → Z) (n : ℕ) : Set Y :=
  A n ∩ {y | ∀ m < n, ¬ (y ∈ A m ∧ f m y = f n y)}

private theorem measurableSet_firstAt {A : ℕ → Set Y} {f : ℕ → Y → Z}
    (hA : ∀ n, MeasurableSet (A n)) (hf : ∀ n, Measurable (f n)) (n : ℕ) :
    MeasurableSet (firstAt A f n) := by
  unfold firstAt
  apply (hA n).inter
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  by_cases h : m < n
  · simp only [h, true_implies]
    exact ((hA m).inter (measurableSet_eq_fun (hf m) (hf n))).compl
  · simp [h]

omit [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq Z] in
private theorem firstAt_inj {A : ℕ → Set Y} {f : ℕ → Y → Z} {y : Y} {m n : ℕ}
    (hm : y ∈ firstAt A f m) (hn : y ∈ firstAt A f n) (he : f m y = f n y) :
    m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact (hn.2 m h ⟨hm.1, he⟩).elim
  · exact h
  · exact (hm.2 n h ⟨hn.1, he.symm⟩).elim

private def earlier (E : ℕ → Set Y) (n : ℕ) (y : Y) : Finset ℕ :=
  (Finset.range n).filter fun m => y ∈ E m

private theorem measurable_earlier_card {E : ℕ → Set Y}
    (hE : ∀ m, MeasurableSet (E m)) (n : ℕ) :
    Measurable (fun y => (earlier E n y).card) := by
  simp only [earlier, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun m _ =>
    Measurable.ite (hE m) measurable_const measurable_const

omit [MeasurableSpace Y] in
private theorem earlier_card_lt {E : ℕ → Set Y} {m n : ℕ} {y : Y}
    (hm : y ∈ E m) (hmn : m < n) : (earlier E m y).card < (earlier E n y).card := by
  apply Finset.card_lt_card
  have hsub : earlier E m y ⊆ earlier E n y := by
    intro j hj
    obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans hmn), he⟩
  exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨m, by simp [earlier, hmn, hm], by simp [earlier]⟩

/-- Enumerate a countable list of measurable partial candidates whose distinct
values satisfy a uniform finite bound. Empty fibers require no default value. -/
private theorem enumerated_returns {L : Y → Set Z} {M : ℕ}
    (A : ℕ → Set Y) (f : ℕ → Y → Z) (hA : ∀ n, MeasurableSet (A n))
    (hf : ∀ n, Measurable (f n))
    (hL : ∀ y z, z ∈ L y ↔ ∃ n, y ∈ A n ∧ f n y = z)
    (hb : ∀ y (s : Finset Z), (s : Set Z) ⊆ L y → s.card ≤ M) : Enumerated M L := by
  let E := firstAt A f
  have hE : ∀ n, MeasurableSet (E n) := measurableSet_firstAt hA hf
  have hbound (y : Y) (n : ℕ) : (earlier E n y).card ≤ M := by
    let g (m : ℕ) := f m y
    have hmem {m : ℕ} (hm : m ∈ earlier E n y) : y ∈ E m := (Finset.mem_filter.mp hm).2
    have hinj : InjOn g ↑(earlier E n y) :=
      fun _ hm _ hj he => firstAt_inj (hmem hm) (hmem hj) he
    rw [← Finset.card_image_of_injOn hinj]
    apply hb
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    exact (hL y _).mpr ⟨m, (hmem hm).1, rfl⟩
  let P (j : Fin M) (n : ℕ) (y : Y) := y ∈ E n ∧ (earlier E n y).card = j.val
  have hP (j : Fin M) (n : ℕ) : MeasurableSet {y | P j n y} :=
    (hE n).inter (measurableSet_eq_fun (measurable_earlier_card hE n) measurable_const)
  let D (j : Fin M) : Set Y := {y | ∃ n, P j n y}
  have hex (j : Fin M) (x : D j) : ∃ n, P j n x.val := x.property
  let e (j : Fin M) (x : D j) := f (Nat.find (hex j x)) x.val
  refine ⟨D, e, ?_, ?_⟩
  · intro j
    constructor
    · unfold D
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion (hP j)
    · exact Measurable.find (f := fun n (x : D j) => f n x.val)
        (p := fun n (x : D j) => P j n x.val)
        (fun n => (hf n).comp measurable_subtypeVal)
        (fun n => measurable_subtypeVal (hP j n)) (hex j)
  · intro y z
    constructor
    · intro hz
      have h := (hL y z).mp hz
      let n := Nat.find h
      have hfirst : y ∈ A n ∧ f n y = z := Nat.find_spec h
      have hn : y ∈ E n := by
        refine ⟨hfirst.1, ?_⟩
        rintro m hmn ⟨hm, he⟩
        exact Nat.find_min h hmn ⟨hm, he.trans hfirst.2⟩
      have hlt := (earlier_card_lt hn (Nat.lt_succ_self n)).trans_le (hbound y (n + 1))
      let j : Fin M := ⟨(earlier E n y).card, hlt⟩
      have hj : y ∈ D j := ⟨n, hn, rfl⟩
      refine ⟨j, hj, ?_⟩
      have he : Nat.find (hex j ⟨y, hj⟩) = n := by
        apply le_antisymm (Nat.find_min' _ (show P j n y from ⟨hn, rfl⟩))
        have hm := Nat.find_spec (hex j ⟨y, hj⟩)
        exact le_of_not_gt fun hmn => (earlier_card_lt hm.1 hmn).ne hm.2
      change f (Nat.find (hex j ⟨y, hj⟩)) y = z
      rw [he]
      exact hfirst.2
    · rintro ⟨j, hj, rfl⟩
      have hm := Nat.find_spec (hex j ⟨y, hj⟩)
      exact (hL y _).mpr ⟨_, hm.1.1, rfl⟩

end Enumeration

/-- The first clause of `Fibers` holds everywhere for the actual level sets. -/
theorem levels_properties (X : Model k R Y) {B : Set Y} (hB : MeasurableSet B)
    (i : Fin k) (M : ℕ) (hM : 1 ≤ M) :
    Enumerated M (levels X B i M) ∧ ∀ y, (levels X B i M y).Finite ∧
      (levels X B i M y).ncard ≤ M ∧ levels X B i M (X.T i y) = shift 1 '' levels X B i M y := by
  refine ⟨?_, fun y => ?_⟩
  · let A (n : ℕ) : Set Y := {y | 1 ≤ n ∧ (X.T i)^[n] y ∈ B ∧
      pulledWord X i n y ∈ levels X B i M y}
    have hf (n : ℕ) : Measurable (pulledWord X i n) :=
      (measurable_shift _).comp (X.measurable_word.comp ((X.T i).measurable.iterate n))
    have hA (n : ℕ) : MeasurableSet (A n) := by
      by_cases hn : 1 ≤ n
      · simp only [A, hn, true_and]
        exact ((X.T i).measurable.iterate n hB).inter (measurableSet_mem_levels X hB i M (hf n))
      · simp [A, hn]
    refine enumerated_returns A (pulledWord X i) hA hf ?_ (levels_finset_bound X B i M hM)
    intro y z
    constructor
    · intro hz
      obtain ⟨n, hn, hret, he⟩ := exists_level_hit X B i M hM y z hz
      exact ⟨n, ⟨hn, hret, he.symm ▸ hz⟩, he⟩
    · rintro ⟨n, hn, rfl⟩
      exact hn.2.2
  · obtain ⟨hfin, hcard⟩ := levels_size X B i M hM y
    exact ⟨hfin, hcard, levels_translate X B i M y⟩

end StationaryWords.Words.Grids
