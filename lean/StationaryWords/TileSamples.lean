-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TileStep
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! ## The samples and the exceptional blocks of Theorem 5.3 -/

/-- Tracking with the same absolute, inclusive endpoints as `Tracking`. -/
def TracksSample (l : ℕ) (δ : ℝ) (x y : Word) : Prop :=
  ∀ L B : ℕ, period l ^ 2 ≤ L → 2*L ≤ B → B^2 ≤ period (l+1) →
    (((Finset.Icc L B).filter fun n : ℕ => x n ≠ y n).card : ℝ) ≤ δ * (B-L+1 : ℕ)

/-- The admissible sample tests before choosing the block length M. -/
def GoodSample (j l : ℕ) (ν : Walks.Law) (δ : ℝ) (x : Word) : Prop :=
  ∀ L B : ℕ, period l ^ 2 ≤ L → 2*L ≤ B → B^2 ≤ period (l+1) →
    TileGood j ν δ (wordWindow L (B-L+1) x)

/-- Failure somewhere on a half-open block containing zero, at any
length at least M. Defining this event requires no cut markers. -/
def badTileBlocks (j : ℕ) (ν : Walks.Law) (δ : ℝ) (M : ℕ) : Set Word :=
  {x | ∃ d : ℕ, M ≤ d ∧ ∃ s : ℤ, s ≤ 0 ∧ 0 < s+d ∧
    ¬ TileGood j ν δ (wordWindow s d x)}

variable {ν : Law} {m j l a : ℕ} {δ : ℝ} {x y z : Word}

theorem GoodSample.through (h : GoodSample j l ν δ x) {M : ℕ}
    (hM : M^2 ≤ period (l+1)) :
    ∀ L B : ℕ, period l ^ 2 ≤ L → 2*L ≤ B → B ≤ M →
      TileGood j ν δ (wordWindow L (B-L+1) x) :=
  fun L B hl hb hu => h L B hl hb ((Nat.pow_le_pow_left hu 2).trans hM)

theorem TracksSample.symm (h : TracksSample l δ x y) : TracksSample l δ y x := by
  intro L B hl hb hu
  simpa only [ne_comm] using h L B hl hb hu

theorem TracksSample.via (h : TracksSample l δ x z) (h' : TracksSample l δ y z) :
    TracksSample l (2*δ) x y := by
  intro L B hl hb hu
  let D (x y : Word) := (Finset.Icc L B).filter fun n : ℕ => x n ≠ y n
  have hd : D x y ⊆ D x z ∪ D y z := by
    intro n hn
    obtain ⟨hn, hne⟩ := Finset.mem_filter.mp hn
    by_cases he : x n = z n
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hn, fun he' => hne (he.trans he'.symm)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, he⟩)
  have hle := (Finset.card_le_card hd).trans (Finset.card_union_le _ _)
  have hr : ((D x y).card : ℝ) ≤ (D x z).card + ((D y z).card : ℝ) := by exact_mod_cast hle
  refine hr.trans ((add_le_add (h L B hl hb hu) (h' L B hl hb hu)).trans ?_)
  exact le_of_eq (by ring)

/-! ## Forward and backward averages for one cylinder -/

private def sampleShift : Word ≃ᵐ Word where
  toFun := S
  invFun z t := z (t-1)
  left_inv z := by funext t; simp [S_apply, show 1+(t-1) = t by omega]
  right_inv z := by funext t; simp [S_apply, show 1+t-1 = t by omega]
  measurable_toFun := continuous_S.measurable
  measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _

private theorem backward_window (x : Word) (n a : ℕ) :
    wordWindow 0 a (sampleShift.symm^[n] x) = wordWindow (-(n : ℤ)) a x := by
  have he (t : ℤ) : sampleShift.symm^[n] x t = x (t-n) := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change sampleShift.symm^[n] x (t-1) = _
      rw [ih]
      congr 1
      omega
  funext i
  unfold wordWindow
  rw [he]
  congr 1
  omega

private def sampleHit (t : ℤ) (u : Fin a → Bool) (x : Word) : ℝ :=
  if wordWindow t a x = u then 1 else 0

private theorem sampleHit_birkhoff {U : Word → Word} (he : Ergodic U (ν : Measure Word))
    (hs : Stationary ν) (t : ℤ) (u : Fin a → Bool) :
    ∀ᵐ x ∂(ν : Measure Word), Tendsto
      (fun n => birkhoffAverage ℝ U (sampleHit t u) n x)
      atTop (𝓝 (Walks.patternProb ν u)) := by
  let E := {x : Word | wordWindow t a x = u}
  have hm : MeasurableSet E :=
    (isClosed_eq (continuous_wordWindow t a) continuous_const).measurableSet
  have heq : sampleHit t u = E.indicator (fun _ => (1 : ℝ)) := by
    ext x
    simp only [E, sampleHit, Set.indicator, mem_ofPred_eq]
  have hi : Integrable (sampleHit t u) (ν : Measure Word) := by
    rw [heq]
    exact (integrable_const _).indicator hm
  have hint : (∫ x, sampleHit t u x ∂(ν : Measure Word)) = Walks.patternProb ν u := by
    rw [heq, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
    exact hs.wordWindow_real t u
  rw [← hint]
  exact he.ae_tendsto_birkhoffAverage hi

private theorem forward_sum (x : Word) (u : Fin a → Bool) (N : ℕ) :
    birkhoffSum S (sampleHit 1 u) N x = segmentHits x 1 u N := by
  unfold birkhoffSum segmentHits
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [sampleHit, wordWindow_iterate, Nat.cast_add, Nat.cast_one]

theorem ae_windowFreq_forward (he : Ergodic S (ν : Measure Word)) :
    ∀ᵐ x ∂(ν : Measure Word), ∀ a : ℕ, ∀ u : Fin a → Bool,
      Tendsto (windowFreq x 0 u) atTop (𝓝 (Walks.patternProb ν u)) := by
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun u => ?_
  filter_upwards [sampleHit_birkhoff he he.toMeasurePreserving 1 u] with x hx
  apply hx.congr'
  exact Eventually.of_forall fun n => by
    simp only [windowFreq_zero_segmentHits, birkhoffAverage, smul_eq_mul, forward_sum, div_eq_inv_mul]

/-- Measurability here needs no preservation or inverse identities.
The two coordinate maps and the variable word shifts are measurable
before restricting to the valid tower. -/
theorem measurable_sample_name (b : Schedule) (g : Waves) {F : State → Bool}
    (hf : Measurable F) : Measurable (name b g F) := by
  have hh : Measurable (height b) := by
    apply Measurable.ite _ measurable_const measurable_const
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_eq_fun (measurable_pi_apply (b.r i)) measurable_const).inter
        (measurableSet_lt (measurable_pi_apply (b.r i+1)) measurable_const)
  have hr : Measurable rotate := Measurable.of_eval fun i =>
    (measurable_of_countable (fun t : ℕ => if i = 0 then 0 else (t+1) % period i)).comp
      (measurable_pi_apply i)
  have hb : Measurable back := Measurable.of_eval fun i =>
    (measurable_of_countable (fun t : ℕ => if i = 0 then 0 else (t+period i-1) % period i)).comp
      (measurable_pi_apply i)
  have hu : Measurable (up b) := Measurable.ite
    (measurableSet_lt (measurable_snd.add_const _) (hh.comp measurable_fst))
    (measurable_fst.prodMk (measurable_snd.add_const _))
    ((hr.comp measurable_fst).prodMk measurable_const)
  have hd : Measurable (down b) := Measurable.ite
    (measurableSet_eq_fun measurable_snd measurable_const)
    ((hb.comp measurable_fst).prodMk ((hh.comp (hb.comp measurable_fst)).sub_const _))
    (measurable_fst.prodMk (measurable_snd.sub_const _))
  have hj : Measurable (jump g) := by
    unfold jump
    exact Measurable.tsum fun i =>
      (measurable_of_countable (fun t => if i = 0 then 0 else increment g i t)).comp
        (measurable_pi_apply i)
  have hc : Measurable (clock b g) := Measurable.ite
    (measurableSet_eq_fun (measurable_snd.add_const _) (hh.comp measurable_fst))
    (hj.comp measurable_fst) measurable_const
  have hw {k : Base → ℤ} (hk : Measurable k) :
      Measurable (fun p : State => fun t : ℤ => p.2 (t + k p.1)) := by
    have he : Measurable (fun q : Word × ℤ => q.1 q.2) :=
      measurable_from_prod_countable_left fun i => measurable_pi_apply i
    exact Measurable.of_eval fun t =>
      he.comp (measurable_snd.prodMk (measurable_const.add (hk.comp measurable_fst)))
  have hT : Measurable (T b g) := (hu.comp measurable_fst).prodMk (hw hc)
  have hB : Measurable (Tback b g) := by
    unfold Tback
    simp only [sub_eq_add_neg]
    exact (hd.comp measurable_fst).prodMk (hw (hc.comp hd).neg)
  apply Measurable.of_eval
  intro i
  by_cases hi : 0 ≤ i
  · simp only [name, ite_eq_left hi]
    exact hf.comp (hT.iterate _)
  · simp only [name, ite_eq_right hi]
    exact hf.comp (hB.iterate _)

private theorem map_prob {μ : Measure State} {f : State → Word} (hf : Measurable f)
    (h : (ν : Measure Word) = μ.map f) : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have he : μ.map f univ = 1 := by rw [← h, measure_univ]
  simpa only [Measure.map_apply hf MeasurableSet.univ, preimage_univ] using he

/-! ## Cutting off exceptional tails -/

private theorem vanishing_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {E : ℕ → Set X}
    (hm : ∀ N, MeasurableSet (E N)) (hdecr : Antitone E)
    (ha : ∀ᵐ x ∂μ, ∀ᶠ N in atTop, x ∉ E N) :
    Tendsto (fun N => μ.real (E N)) atTop (𝓝 0) := by
  have hz : μ (⋂ N, E N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ha] with x hx he
    obtain ⟨n, hn⟩ := hx.exists
    exact hn (mem_iInter.mp he n)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hm n).nullMeasurableSet)
    hdecr ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  simpa only [Function.comp_def, Measure.real_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

theorem measurableSet_tileGood (s : ℤ) (d j : ℕ) (ν : Walks.Law) (δ : ℝ) :
    MeasurableSet {x | TileGood j ν δ (wordWindow s d x)} :=
  (continuous_wordWindow s d).measurable
    (isClosed_discrete {v | TileGood j ν δ (d := d) v}).measurableSet

theorem measurableSet_badTileBlocks (j : ℕ) (ν : Walks.Law) (δ : ℝ) (M : ℕ) :
    MeasurableSet (badTileBlocks j ν δ M) := by
  simp only [badTileBlocks, ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun d => (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun s => (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (measurableSet_tileGood s d j ν δ).compl))

private def poorPrefixes (j : ℕ) (ν : Walks.Law) (δ : ℝ) (N : ℕ) : Set Word :=
  {x | ∃ L B : ℕ, N ≤ L ∧ 2*L ≤ B ∧ ¬ TileGood j ν δ (wordWindow L (B-L+1) x)}

private theorem measurable_poorPrefixes (j : ℕ) (ν : Walks.Law) (δ : ℝ) (N : ℕ) :
    MeasurableSet (poorPrefixes j ν δ N) := by
  simp only [poorPrefixes, ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun B =>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_tileGood L (B-L+1) j ν δ).compl)

private theorem poorPrefixes_tendsto (he : Ergodic S (ν : Measure Word)) (hd : 0 < δ) (j : ℕ) :
    Tendsto (fun N => (ν : Measure Word).real (poorPrefixes j ν δ N)) atTop (𝓝 0) := by
  apply vanishing_tail (measurable_poorPrefixes _ _ _)
  · rintro i k hik x ⟨L, B, hl, hb, hbad⟩
    exact ⟨L, B, hik.trans hl, hb, hbad⟩
  · filter_upwards [ae_windowFreq_forward he] with x hx
    filter_upwards [eventually_tileGood_intervals (j := j) hd (ν := (ν : Measure Word))
      (x := x) (fun b _ _ u => hx b u)] with N hN
    rintro ⟨L, B, hl, hb, hbad⟩
    exact hbad (hN L B hl hb)

private theorem samples_index_tendsto {b : Schedule} (hb : Interleaved b) :
    Tendsto b.l atTop atTop := by
  apply StrictMono.tendsto_atTop
  exact strictMono_nat_of_lt_succ fun i => by
    have := hb i
    have := hb (i+1)
    omega

private theorem selected_floor_tendsto {b : Schedule} (hb : Interleaved b) :
    Tendsto (fun i => period (b.l i) ^ 2) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [(samples_index_tendsto hb).eventually (eventually_ge_atTop n)] with i hi
  have h := tile_period_ge (b.l i)
  exact (hi.trans h.le).trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))

/-- Discard one null set for the old tiling.
The remaining small loss is controlled by prefix convergence under ν. -/
private theorem large_good_samples {μ : Measure State} {f : State → Word}
    {U : TileFamily} {b : Schedule} (hb : Interleaved b) (hf : Measurable f)
    (hν : (ν : Measure Word) = μ.map f) (he : Ergodic S (ν : Measure Word))
    (ht : ∀ᵐ p ∂μ, f p ∈ tiledWords m U) (j : ℕ) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∃ B : Set State, MeasurableSet B ∧ 1-δ ≤ μ.real B ∧
      ∀ p ∈ B, f p ∈ tiledWords m U ∧ GoodSample j (b.l i) ν δ (f p) := by
  have hprob := map_prob hf hν
  let Z := (f ⁻¹' tiledWords m U)ᶜ
  have hmZ : MeasurableSet Z := ((isClosed_tiledWords _ _).measurableSet.preimage hf).compl
  have hz : μ Z = 0 := ae_iff.mp ht
  have hlim := (poorPrefixes_tendsto he hd j).comp (selected_floor_tendsto hb)
  filter_upwards [hlim.eventually (gt_mem_nhds hd)] with i hi
  let P := poorPrefixes j ν δ (period (b.l i) ^ 2)
  have hmP : MeasurableSet P := measurable_poorPrefixes _ _ _ _
  have hpre : μ.real (f ⁻¹' P) = (ν : Measure Word).real P := by
    rw [hν, Measure.real_def, Measure.real_def, Measure.map_apply hf hmP]
  refine ⟨(Z ∪ f ⁻¹' P)ᶜ, (hmZ.union (hmP.preimage hf)).compl, ?_, ?_⟩
  · rw [measureReal_compl (hmZ.union (hmP.preimage hf))]
    have hle := measureReal_union_le (μ := μ) Z (f ⁻¹' P)
    have hz' : μ.real Z = 0 := by simp [Measure.real_def, hz]
    have hu : μ.real univ = 1 := by simp [Measure.real_def]
    change (ν : Measure Word).real P < δ at hi
    linarith
  · intro p hp
    refine ⟨Classical.byContradiction fun h => hp (.inl h), ?_⟩
    intro L B hl hb' _
    by_contra hbad
    exact hp (.inr ⟨L, B, hl, hb', hbad⟩)

/-! ## Representative replacement -/

/-- Choose one good state per nonempty class of a tracking witness.
A single representative works for all intervals simultaneously. -/
private theorem replace_samples {μ : Measure State} [IsProbabilityMeasure μ]
    {f : State → Word} {U : TileFamily} {A B : Set State} {D : Finset State}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : 1-δ ≤ μ.real A) (hb' : 1-δ ≤ μ.real B)
    (hd : δ < 1/4)
    (hcover : ∀ p ∈ A, ∃ q ∈ D, TracksSample l δ (f p) (f q))
    (hgood : ∀ p ∈ B, f p ∈ tiledWords m U ∧ GoodSample j l ν δ (f p)) :
    ∃ xs : List Word, xs.length ≤ D.card ∧ xs ≠ [] ∧
      (∀ x ∈ xs, x ∈ tiledWords m U) ∧ (∀ x ∈ xs, GoodSample j l ν δ x) ∧
      ∃ E : Set State, MeasurableSet E ∧ 1-2*δ ≤ μ.real E ∧
        ∀ p ∈ E, ∃ x ∈ xs, TracksSample l (2*δ) (f p) x := by
  let E := A ∩ B
  have hmass : 1-2*δ ≤ μ.real E := by
    have he := measureReal_union_add_inter (μ := μ) (s := A) hb
    have hu : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
    unfold E
    linarith
  let P (q : State) := ∃ p ∈ E, TracksSample l δ (f p) (f q)
  have hsel (q : State) : ∃ p, P q → p ∈ E ∧ TracksSample l δ (f p) (f q) := by
    by_cases h : P q
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, fun _ => hp⟩
    exact ⟨q, fun hh => (h hh).elim⟩
  choose r hr using hsel
  let xs := (D.filter P).toList.map (fun q => f (r q))
  have hall : ∀ x ∈ xs, x ∈ tiledWords m U ∧ GoodSample j l ν δ x := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hp := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
    exact hgood _ (hr q hp).1.2
  have htrack : ∀ p ∈ E, ∃ x ∈ xs, TracksSample l (2*δ) (f p) x := by
    intro p hp
    obtain ⟨q, hq, ht⟩ := hcover p hp.1
    have hP : P q := ⟨p, hp, ht⟩
    exact ⟨f (r q), List.mem_map.mpr
      ⟨q, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hq, hP⟩), rfl⟩, ht.via (hr q hP).2⟩
  refine ⟨xs, ?_, ?_, fun x hx => (hall x hx).1, fun x hx => (hall x hx).2,
    E, ha.inter hb, hmass, htrack⟩
  · simp only [xs, List.length_map, Finset.length_toList]
    exact Finset.card_filter_le _ _
  · have hne : E.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h] at hmass
      simp only [measureReal_empty] at hmass
      linarith
    obtain ⟨p, hp⟩ := hne
    obtain ⟨x, hx, _⟩ := htrack p hp
    exact List.ne_nil_of_mem hx

private def sampleBit (v : Bool) : Fin 2 := if v then 1 else 0

private theorem sampleBit_injective : Function.Injective sampleBit := by
  intro v w
  cases v <;> cases w <;> simp [sampleBit]

variable {σ : Measure Residues} {b : Schedule} {g : Waves} {F : State → Bool}

private theorem sample_name_nat (b : Schedule) (g : Waves) (F : State → Bool) (p : State)
    (n : ℕ) : name b g F p n = F ((T b g)^[n] p) := by
  simp [name]

/-- The sample list for Theorem 5.3, before adjoining negatives.
The set E and the witness for a state work for all the indicated L and B.
The list uses only one trajectory for each retained tracking class. -/
theorem eventually_tile_samples (htrack : Tracking) (hm : Model σ b g)
    (hf : OddSign (law b σ) F)
    (hν : (ν : Measure Word) = (law b σ).map (name b g F))
    (he : Ergodic S (ν : Measure Word)) {U : TileFamily}
    (ht : ∀ᵐ p ∂law b σ, name b g F p ∈ tiledWords m U)
    (j : ℕ) (hd : 0 < δ) (hd' : δ < 1/4) :
    ∀ᶠ i in atTop, let l := b.l i
      ∃ xs : List Word, xs.length ≤ 2^(4*2^l) ∧ xs ≠ [] ∧
        (∀ x ∈ xs, x ∈ tiledWords m U) ∧ (∀ x ∈ xs, GoodSample j l ν δ x) ∧
        ∃ E : Set State, MeasurableSet E ∧ 1-2*δ ≤ (law b σ).real E ∧
          ∀ p ∈ E, ∃ x ∈ xs, TracksSample l (2*δ) (name b g F p) x := by
  have hname := measurable_sample_name b g hf.1
  have hprob := map_prob hname hν
  have hbit : Measurable sampleBit := Measurable.of_discrete
  have hcov := htrack σ b g hm 2 (sampleBit ∘ F) (hbit.comp hf.1) δ hd (by linarith)
    Set.univ (Eventually.of_forall fun _ => mem_univ _)
  filter_upwards [hcov, large_good_samples hm.2.1 hname hν he ht j hd] with i hi hi'
  obtain ⟨D, _, hD, A, ha, ha', hc⟩ := hi
  obtain ⟨B, hb, hb', hg⟩ := hi'
  have hc' : ∀ p ∈ A, ∃ q ∈ D, TracksSample (b.l i) δ (name b g F p) (name b g F q) := by
    intro p hp
    obtain ⟨q, hq, hh⟩ := hc p hp
    refine ⟨q, hq, fun L R hl hr hu => ?_⟩
    simpa only [Function.comp_apply, ne_eq, sampleBit_injective.eq_iff, sample_name_nat] using
      hh L R hl hr hu
  obtain ⟨xs, hlen, hrest⟩ := replace_samples ha hb ha' hb' hd' hc' hg
  exact ⟨xs, hlen.trans hD, hrest⟩

/-! ## All blocks straddling the origin -/

private theorem sum_bound_of_average {U : Word → Word} {f : Word → ℝ} {p ε : ℝ}
    (hh : Tendsto (fun n => birkhoffAverage ℝ U f n x) atTop (𝓝 p)) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, |birkhoffSum U f n x - (n : ℝ)*p| ≤ ε*n + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (Metric.tendsto_nhds.mp hh ε hε))
  let e (n : ℕ) := |birkhoffSum U f n x - (n : ℝ)*p|
  refine ⟨∑ k ∈ Finset.range N, e k, fun n => ?_⟩
  by_cases hn : n < N
  · exact le_add_of_nonneg_of_le (by positivity)
      (Finset.single_le_sum (f := e) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn))
  obtain ⟨hn', hb⟩ := hN n (le_of_not_gt hn)
  have hp : (0 : ℝ) < n := by positivity
  have he : |birkhoffSum U f n x / n - p| < ε := by
    rw [Real.dist_eq] at hb
    simpa only [birkhoffAverage, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using hb
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp] at he
  exact he.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- Start the positive side at 1, and the negative side at 0. Thus the
backward half has length 1-s for a block starting at s. -/
private theorem split_hits (x : Word) (s : ℤ) (d : ℕ) (u : Fin a → Bool)
    (hs : s ≤ 0) (hd : 0 < s+d) :
    let k := (-s).toNat+1
    segmentHits (fun i => x (s+i)) 0 u d =
      birkhoffSum sampleShift.symm (sampleHit 0 u) k x +
      birkhoffSum S (sampleHit 1 u) (d-k) x := by
  let k := (-s).toNat+1
  let y : Word := fun i => x (s+i)
  have hleft : segmentHits y 0 u k = birkhoffSum sampleShift.symm (sampleHit 0 u) k x := by
    unfold segmentHits birkhoffSum
    rw [← Finset.sum_range_reflect _ k]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.mp hn
    have hw : wordWindow (0+(k-1-n) : ℕ) a y = wordWindow (-(n : ℤ)) a x := by
      funext i
      simp only [wordWindow, y]
      congr 1
      unfold k at *
      omega
    simp only [sampleHit, backward_window, hw]
  have hright : segmentHits y (0+k) u (d-k) = birkhoffSum S (sampleHit 1 u) (d-k) x := by
    rw [forward_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hw : wordWindow (0+k+n : ℕ) a y = wordWindow (1+n : ℕ) a x := by
      funext i
      simp only [wordWindow, y]
      congr 1
      unfold k
      omega
    simp only [hw]
  have he := segmentHits_add y 0 u k (d-k)
  rw [hleft, hright, Nat.add_sub_of_le (show k ≤ d by unfold k; omega)] at he
  exact he

/-- The Birkhoff estimates allow a constant cost for each short side.
The truncation from counting all starts to counting contained occurrences
costs at most the pattern length, independent of the split point. -/
private theorem uniform_split_bound {p : ℝ} (u : Fin a → Bool) (hd : 0 < δ)
    (hleft : Tendsto (fun n => birkhoffAverage ℝ sampleShift.symm (sampleHit 0 u) n x)
      atTop (𝓝 p))
    (hright : Tendsto (fun n => birkhoffAverage ℝ S (sampleHit 1 u) n x)
      atTop (𝓝 p)) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℤ, s ≤ 0 → 0 < s+d →
      |tileFrequency (wordWindow s d x) u - p| ≤ δ := by
  have hδ : 0 < δ/2 := by positivity
  obtain ⟨C, hC⟩ := sum_bound_of_average hleft hδ
  obtain ⟨D, hD⟩ := sum_bound_of_average hright hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((C+D+a)/(δ/2))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with d hdN hd'
  have hcost : C+D+a ≤ δ/2*d := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact hN.le.trans (by exact_mod_cast hdN)
  have hpos : (0 : ℝ) < d := by positivity
  intro s hs hsd
  let y : Word := fun i => x (s+i)
  let k := (-s).toNat+1
  have hk : k ≤ d := by unfold k; omega
  have hc : ((d-k : ℕ) : ℝ) = (d : ℝ) - k := Nat.cast_sub hk
  have hw : wordWindow s d x = wordWindow (↑(0 : ℕ)) d y := by
    funext i
    simp [wordWindow, y]
  have he : segmentHits y 0 u d = birkhoffSum sampleShift.symm (sampleHit 0 u) k x +
      birkhoffSum S (sampleHit 1 u) (d-k) x := split_hits x s d u hs hsd
  have ht := segmentHits_diff y y 0 u (d-(a-1)) d 0 (d-(a-1)) a
    (by omega) (by omega) (by omega) (by omega) (by intros; rfl)
  have h₁ := hC k
  have h₂ := hD (d-k)
  rw [hc] at h₂
  rw [he] at ht
  rw [hw, segmentHits_tile, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  rw [abs_le] at h₁ h₂ ht ⊢
  constructor <;> linarith only [hcost, h₁, h₂, ht]

/-- Almost every name passes every sufficiently long interval test through
zero. Both the threshold and the null set may be chosen simultaneously for
all the patterns through length j. -/
theorem ae_eventually_tileGood_containing_zero (he : Ergodic S (ν : Measure Word))
    (j : ℕ) (hd : 0 < δ) :
    ∀ᵐ x ∂(ν : Measure Word), ∀ᶠ d : ℕ in atTop, ∀ s : ℤ, s ≤ 0 → 0 < s+d →
      TileGood j ν δ (wordWindow s d x) := by
  have hs : Stationary ν := he.toMeasurePreserving
  have hi : Ergodic sampleShift.symm (ν : Measure Word) :=
    Ergodic.symm (e := sampleShift) he
  have hpat : ∀ᵐ x ∂(ν : Measure Word), ∀ a : ℕ, ∀ u : Fin a → Bool,
      ∀ᶠ d : ℕ in atTop, ∀ s : ℤ, s ≤ 0 → 0 < s+d →
        |tileFrequency (wordWindow s d x) u - Walks.patternProb ν u| ≤ δ := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun u => ?_
    filter_upwards [sampleHit_birkhoff hi hs 0 u, sampleHit_birkhoff he hs 1 u]
      with x hl hr
    exact uniform_split_bound u hd hl hr
  filter_upwards [hpat] with x hx
  have hall : ∀ᶠ d : ℕ in atTop, ∀ a : Fin (j+1), ∀ u : Fin a.val → Bool, ∀ s : ℤ,
      s ≤ 0 → 0 < s+d →
        |tileFrequency (wordWindow s d x) u - Walks.patternProb ν u| ≤ δ :=
    eventually_all.mpr fun a => eventually_all.mpr fun u => hx a.val u
  filter_upwards [hall] with d hd'
  exact fun s hs hsd a _ ha u => hd' ⟨a, by omega⟩ u s hs hsd

theorem badTileBlocks_tendsto (he : Ergodic S (ν : Measure Word)) (j : ℕ) (hd : 0 < δ) :
    Tendsto (fun M => (ν : Measure Word).real (badTileBlocks j ν δ M)) atTop (𝓝 0) := by
  apply vanishing_tail (measurableSet_badTileBlocks _ _ _)
  · rintro M N h x ⟨d, hd, he⟩
    exact ⟨d, h.trans hd, he⟩
  · filter_upwards [ae_eventually_tileGood_containing_zero he j hd] with x hx
    obtain ⟨N, hn⟩ := eventually_atTop.mp hx
    filter_upwards [eventually_ge_atTop N] with M hm
    rintro ⟨d, hMd, s, hs, hsd, hfail⟩
    exact hfail (hn d (hm.trans hMd) s hs hsd)

/-- Use the same measurable exceptional set for every d ≥ M and every
choice of the block through zero. -/
theorem eventually_badTileBlocks (he : Ergodic S (ν : Measure Word)) (j : ℕ) (hd : 0 < δ) :
    ∀ᶠ M in atTop, MeasurableSet (badTileBlocks j ν δ M) ∧
      (ν : Measure Word).real (badTileBlocks j ν δ M) ≤ δ^2 := by
  filter_upwards [(badTileBlocks_tendsto he j hd).eventually
    (gt_mem_nhds (show 0 < δ^2 by positivity))] with M hM
  exact ⟨measurableSet_badTileBlocks _ _ _ _, hM.le⟩

theorem tileGood_of_notMem_badTileBlocks {d M : ℕ} {s : ℤ}
    {ρ : Walks.Law} (hx : x ∉ badTileBlocks j ρ δ M)
    (hd : M ≤ d) (hs : s ≤ 0) (hsd : 0 < s+d) :
    TileGood j ρ δ (wordWindow s d x) := by
  by_contra hbad
  exact hx ⟨d, hd, s, hs, hsd, hbad⟩

/-- Pull back the exceptional set before choosing the actual aligned block.
The bound applies to either length, with arbitrary dependence of the cuts
on the old name. -/
theorem eventually_tile_exceptions (hf : OddSign (law b σ) F)
    (hν : (ν : Measure Word) = (law b σ).map (name b g F))
    (he : Ergodic S (ν : Measure Word)) (j : ℕ) (hd : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ∃ E : Set State, MeasurableSet E ∧ (law b σ).real E ≤ δ^2 ∧
      ∀ p ∉ E, ∀ d : ℕ, M ≤ d → ∀ s : ℤ, s ≤ 0 → 0 < s+d →
        TileGood j ν δ (wordWindow s d (name b g F p)) := by
  have hname := measurable_sample_name b g hf.1
  filter_upwards [eventually_badTileBlocks he j hd] with M hM
  refine ⟨name b g F ⁻¹' badTileBlocks j ν δ M, hM.1.preimage hname, ?_, ?_⟩
  · have heq : (law b σ).real (name b g F ⁻¹' badTileBlocks j ν δ M) =
        (ν : Measure Word).real (badTileBlocks j ν δ M) := by
      rw [Measure.real_def, Measure.real_def, ← Measure.map_apply hname hM.1, ← hν]
    exact heq.le.trans hM.2
  · exact fun _ hp _ hd _ hs hsd => tileGood_of_notMem_badTileBlocks hp hd hs hsd

/-- Fix the list and covered set before choosing M. The same list works
for every M in the clock range. -/
theorem eventually_sampled_tile_step (htrack : Tracking) (hm : Model σ b g)
    (hf : OddSign (law b σ) F)
    (hν : (ν : Measure Word) = (law b σ).map (name b g F))
    (he : Ergodic S (ν : Measure Word)) {U : TileFamily}
    (ht : ∀ᵐ p ∂law b σ, name b g F p ∈ tiledWords m U)
    (j : ℕ) (hd : 0 < δ) (hd' : δ < 1/4) (hm' : 0 < m)
    (hU : ∀ d, m ≤ d → d ≤ m+1 → (U d).Nonempty) {W : Fin m → Bool}
    (hw : W ∈ U m) (hs : TileSymmetric m U) (hpat : SymmetricPatterns ν) :
    ∀ᶠ i in atTop, let l := b.l i
      ∃ (xs : List Word) (E : Set State), xs.length ≤ 2^(4*2^l) ∧ xs ≠ [] ∧
        MeasurableSet E ∧ 1-2*δ ≤ (law b σ).real E ∧
        (∀ p ∈ E, ∃ x ∈ xs, TracksSample l (2*δ) (name b g F p) x) ∧
        ∀ M : ℕ, period (l+1) ≤ (2*M)^2 → M^2 ≤ period (l+1) →
          ∃ (v : Fin M → Bool) (V : Fin (M+1) → Bool),
            FiniteTileStep U W j (period l ^ 2) M ν δ (withNegatives xs) v V := by
  have htiles := (samples_index_tendsto hm.2.1).eventually
    (eventually_finite_tile_step hm' hd j hU hw hs hpat)
  filter_upwards [eventually_tile_samples htrack hm hf hν he ht j hd hd', htiles] with i h hi
  obtain ⟨xs, hlen, hne, htiled, hgood, E, hE, hmass, hcover⟩ := h
  exact ⟨xs, E, hlen, hne, hE, hmass, hcover, fun M hlo hhi =>
    hi M xs hlo hlen hne htiled (fun x hx => (hgood x hx).through hhi)⟩

end StationaryWords.Shift
