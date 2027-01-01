-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! ## Finite windows of the two-sided shift

The paper and `Walks.patternProb` test a block beginning at time 1. A
neighborhood in the two-sided shift can instead test negative times. -/

/-- Consecutive coordinates, starting at the integer `h`. -/
def wordWindow (h : ℤ) (l : ℕ) (x : Word) (i : Fin l) : Bool :=
  x (h + i.val)

theorem continuous_wordWindow (h : ℤ) (l : ℕ) : Continuous (wordWindow h l) :=
  continuous_pi fun _ => continuous_apply _

theorem wordWindow_one (x : Word) (l : ℕ) :
    wordWindow 1 l x = Walks.block (Walks.forward x) 1 l := by
  funext i
  simp [wordWindow, Walks.block, Walks.forward]

private theorem window_iterate_coord (x : Word) (n : ℕ) (i : ℤ) :
    S^[n] x i = x ((n : ℤ) + i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S_apply, ih]
    push_cast
    rw [add_assoc]

theorem wordWindow_iterate (h : ℤ) (l : ℕ) (x : Word) (n : ℕ) :
    wordWindow h l (S^[n] x) = wordWindow (h + n) l x := by
  funext i
  simp only [wordWindow, window_iterate_coord]
  congr 1
  omega

variable {ν ρ : Law} {l : ℕ}

private theorem window_measurableSet (h : ℤ) (u : Fin l → Bool) :
    MeasurableSet {x | wordWindow h l x = u} :=
  (isClosed_eq (continuous_wordWindow h l) continuous_const).measurableSet

/-- Positive iterates suffice to compare any two starting positions. -/
theorem Stationary.wordWindow_real (hν : Stationary ν) (h : ℤ) (u : Fin l → Bool) :
    (ν : Measure Word).real {x | wordWindow h l x = u} = Walks.patternProb ν u := by
  have hm : MeasurePreserving S (ν : Measure Word) (ν : Measure Word) := hν
  have step (a b : ℤ) (hab : a ≤ b) :
      (ν : Measure Word).real {x | wordWindow b l x = u} =
        (ν : Measure Word).real {x | wordWindow a l x = u} := by
    have eq : {x | wordWindow b l x = u} =
        (S^[(b-a).toNat]) ⁻¹' {x | wordWindow a l x = u} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, wordWindow_iterate,
        show a + ((b-a).toNat : ℤ) = b by omega]
    rw [eq]
    exact (hm.iterate _).measureReal_preimage (window_measurableSet a u).nullMeasurableSet
  simp only [Walks.patternProb, ← wordWindow_one]
  rcases le_total h 1 with hh | hh
  · exact (step _ _ hh).symm
  · exact step _ _ hh

/-- Stationary laws agreeing on the paper's positive-time patterns agree
on the distribution of every consecutive window. -/
theorem wordWindow_map_eq_of_patternProb (hρ : Stationary ρ) (hν : Stationary ν)
    (heq : ∀ b : ℕ, ∀ u : Fin b → Bool, Walks.patternProb ρ u = Walks.patternProb ν u)
    (h : ℤ) (b : ℕ) :
    (ρ : Measure Word).map (wordWindow h b) = (ν : Measure Word).map (wordWindow h b) := by
  apply Measure.ext_of_singleton
  intro u
  have hw := (continuous_wordWindow h b).measurable
  rw [Measure.map_apply hw (measurableSet_singleton u),
    Measure.map_apply hw (measurableSet_singleton u)]
  have e := (hρ.wordWindow_real h u).trans ((heq b u).trans (hν.wordWindow_real h u).symm)
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp e

/-- A finite marginal is a projection of a consecutive window, even when
the coordinates straddle zero or have gaps. -/
private theorem window_covers_finset (s : Finset ℤ) :
    ∃ (a : ℤ) (b : ℕ) (p : (Fin b → Bool) → (s → Bool)),
      ∀ x : Word, p (wordWindow a b x) = s.restrict x := by
  obtain ⟨a, ha⟩ := s.exists_ge
  obtain ⟨z, hz⟩ := s.exists_le
  let b := (z - a).toNat + 1
  let idx (i : s) : Fin b := ⟨(i.val - a).toNat, by
    have := hz i i.property
    dsimp [b]
    omega⟩
  refine ⟨a, b, fun u i => u (idx i), ?_⟩
  intro x
  funext i
  change x (a + ((i.val - a).toNat : ℤ)) = x i.val
  have := ha i i.property
  congr 1
  omega

/-- The cylinder-to-law bridge for stationary two-sided words. -/
theorem stationary_eq_of_patternProb (hρ : Stationary ρ) (hν : Stationary ν)
    (heq : ∀ b : ℕ, ∀ u : Fin b → Bool, Walks.patternProb ρ u = Walks.patternProb ν u) :
    ρ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  let P (s : Finset ℤ) : Measure (s → Bool) :=
    (ν : Measure Word).map (s.restrict (π := fun _ => Bool))
  have hlim : IsProjectiveLimit (α := fun _ : ℤ => Bool) (ν : Measure Word) P :=
    fun _ => rfl
  have : ∀ s, IsFiniteMeasure (P s) := fun _ => by unfold P; infer_instance
  refine IsProjectiveLimit.unique ?_ hlim
  intro s
  obtain ⟨a, b, p, hp⟩ := window_covers_finset s
  have hw := (continuous_wordWindow a b).measurable
  have hm : Measurable p := Measurable.of_discrete
  have he := congrArg (Measure.map p) (wordWindow_map_eq_of_patternProb hρ hν heq a b)
  rw [Measure.map_map hm hw, Measure.map_map hm hw,
    show p ∘ wordWindow a b = s.restrict (π := fun _ => Bool) from funext hp] at he
  exact he

/-! ## Time frequencies and invariant probabilities -/

/-- Starts at positions `h+1` through `h+N`. The last block may extend
past `h+N`, as in `UniformGeneric`. -/
def windowFreq (x : Word) (h : ℤ) (u : Fin l → Bool) (N : ℕ) : ℝ :=
  Walks.mean (fun n => if wordWindow (h + n) l x = u then 1 else 0) N

theorem UniformGeneric.tendsto_windowFreq {x : Word} (hx : UniformGeneric x ν)
    (h : ℤ) (u : Fin l → Bool) :
    Tendsto (windowFreq x h u) atTop (𝓝 (Walks.patternProb ν u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx l u ε hε] with N hN
  rw [Real.dist_eq]
  exact hN h

theorem windowFreq_bounds (x : Word) (h : ℤ) (u : Fin l → Bool) (N : ℕ) :
    0 ≤ windowFreq x h u N ∧ windowFreq x h u N ≤ 1 := by
  unfold windowFreq Walks.mean
  rw [Finset.sum_boole]
  refine ⟨by positivity, ?_⟩
  by_cases hN : N = 0
  · simp [hN]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < N)).mpr
  rw [one_mul]
  exact_mod_cast (Finset.card_filter_le _ _).trans (show (Finset.Icc 1 N).card ≤ N by
    simp [Nat.card_Icc])

private theorem integrable_windowHit (ρ : Law) (a : ℤ) (u : Fin l → Bool) :
    Integrable (fun x => if wordWindow a l x = u then (1 : ℝ) else 0) (ρ : Measure Word) := by
  have eq : (fun x => if wordWindow a l x = u then (1 : ℝ) else 0) =
      {x | wordWindow a l x = u}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp only [Set.indicator, mem_ofPred_eq]
  rw [eq]
  exact (integrable_const _).indicator (window_measurableSet a u)

theorem Stationary.integral_windowFreq (hρ : Stationary ρ) (h : ℤ)
    (u : Fin l → Bool) {N : ℕ} (hN : 0 < N) :
    (∫ x, windowFreq x h u N ∂(ρ : Measure Word)) = Walks.patternProb ρ u := by
  have hi (a : ℤ) :
      (∫ x, (if wordWindow a l x = u then (1 : ℝ) else 0) ∂(ρ : Measure Word)) =
        Walks.patternProb ρ u := by
    rw [← hρ.wordWindow_real a u, ← integral_indicator_one (window_measurableSet a u)]
    simp only [Set.indicator, Pi.one_apply, mem_ofPred_eq]
  unfold windowFreq Walks.mean
  rw [integral_div, integral_finsetSum (Finset.Icc 1 N) (fun n _ => integrable_windowHit ρ (h+n) u)]
  simp only [hi, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Integrate pointwise convergence against a competing stationary law.
The convergence threshold may depend on the point. -/
theorem patternProb_eq_of_ae_uniformGeneric (hρ : Stationary ρ)
    (hg : ∀ᵐ x ∂(ρ : Measure Word), UniformGeneric x ν) (u : Fin l → Bool) :
    Walks.patternProb ρ u = Walks.patternProb ν u := by
  have ht : Tendsto (fun N => ∫ x, windowFreq x 0 u N ∂(ρ : Measure Word))
      atTop (𝓝 (∫ _ : Word, Walks.patternProb ν u ∂(ρ : Measure Word))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro N
      unfold windowFreq Walks.mean
      have hi := integrable_finsetSum (Finset.Icc 1 N) (fun n _ => integrable_windowHit ρ (0+n) u)
      exact (hi.div_const (N : ℝ)).aestronglyMeasurable
    · exact integrable_const _
    · intro N
      refine ae_of_all _ fun x => ?_
      obtain ⟨h₀, h₁⟩ := windowFreq_bounds x 0 u N
      rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
    · filter_upwards [hg] with x hx using hx.tendsto_windowFreq 0 u
  have hc : Tendsto (fun N => ∫ x, windowFreq x 0 u N ∂(ρ : Measure Word))
      atTop (𝓝 (Walks.patternProb ρ u)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN using
      (hρ.integral_windowFreq 0 u hN).symm
  simpa using tendsto_nhds_unique hc ht

/-- Theorem 5.3, uniqueness on the support. -/
theorem uniqueInvariant_of_uniformGeneric (hν : Stationary ν)
    (hg : ∀ x ∈ K ν, UniformGeneric x ν) : UniqueInvariant ν := by
  intro ρ hρ hK
  exact stationary_eq_of_patternProb hρ hν fun _ =>
    patternProb_eq_of_ae_uniformGeneric hρ (hK.mono hg)

/-! ## Positive cylinders and dense forward orbits -/

theorem Stationary.patternProb_pos_of_mem_K (hν : Stationary ν)
    {y : Word} (hy : y ∈ K ν) (h : ℤ) (b : ℕ) :
    0 < Walks.patternProb ν (wordWindow h b y) := by
  rw [← hν.wordWindow_real h, measureReal_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  have ho := (isOpen_discrete {wordWindow h b y}).preimage (continuous_wordWindow h b)
  exact ((Measure.mem_support_iff_forall y).mp hy _ (ho.mem_nhds (by simp))).ne'

/-- Positive limiting frequency forces at least one forward visit. -/
theorem UniformGeneric.visit {x : Word} (hx : UniformGeneric x ν) (h : ℤ)
    {u : Fin l → Bool} (hu : 0 < Walks.patternProb ν u) :
    ∃ n : ℕ, wordWindow h l (S^[n] x) = u := by
  by_contra! hmiss
  obtain ⟨N, hN⟩ := ((hx.tendsto_windowFreq h u).eventually (lt_mem_nhds hu)).exists
  have hz (n : ℕ) : wordWindow (h + n) l x ≠ u := by
    rw [← wordWindow_iterate]
    exact hmiss n
  simp [windowFreq, Walks.mean, hz] at hN

/-- Match an increasing family of windows centered at zero. The chosen
times need not increase, since the desired conclusion is orbit closure. -/
theorem UniformGeneric.support_subset_closure_orbit {x : Word} (hx : UniformGeneric x ν)
    (hν : Stationary ν) : K ν ⊆ closure (range fun n : ℕ => S^[n] x) := by
  intro y hy
  choose n hn using fun k : ℕ =>
    hx.visit (-(k : ℤ)) (hν.patternProb_pos_of_mem_K hy (-(k : ℤ)) (2*k+1))
  have ht : Tendsto (fun k => S^[n k] x) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i.natAbs] with k hk
    have hi := congrFun (hn k) (⟨(i + k).toNat, by omega⟩ : Fin (2*k+1))
    simp only [wordWindow, show -(k : ℤ) + ((i + k).toNat : ℤ) = i by omega] at hi
    exact hi.symm
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun k => ⟨n k, rfl⟩)

/-- Theorem 5.3, minimality on the support. -/
theorem minimal_of_uniformGeneric (hν : Stationary ν)
    (hg : ∀ x ∈ K ν, UniformGeneric x ν) : Minimal ν :=
  fun x hx => (hg x hx).support_subset_closure_orbit hν

/-! ## Passing from the tile estimates to uniform genericity -/

/-- The estimate in the paper with the start positions used by `UniformGeneric`.
Only nonempty patterns and positive sample sizes need an estimate. -/
def WindowEstimates (A : Set Word) (m : ℕ → ℕ) (δ : ℕ → ℝ) (laws : ℕ → Walks.Law) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ b : ℕ, 1 ≤ b → b ≤ j → ∀ u : Fin b → Bool,
    ∀ N : ℕ, 0 < N → ∀ x ∈ A, ∀ h : ℤ,
      |windowFreq x h u N - Walks.patternProb (laws (j-1)) u| ≤
        4 * δ j + 2 * (b : ℝ) / m j + 4 * ((m j : ℝ) + 1) / N

/-- Convergence on all nonempty positive-time cylinders. -/
def PatternConvergence (laws : ℕ → Walks.Law) (ν : Law) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ u : Fin b → Bool,
    Tendsto (fun j => Walks.patternProb (laws j) u) atTop (𝓝 (Walks.patternProb ν u))

variable {A : Set Word} {m : ℕ → ℕ} {δ : ℕ → ℝ} {laws : ℕ → Walks.Law}

/-- Choose a single level for the given pattern and tolerance, then send
the interval length to infinity. Both the word and the translate are uniform. -/
theorem WindowEstimates.eventually_lt (he : WindowEstimates A m δ laws)
    (hm : Tendsto m atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hc : PatternConvergence laws ν) (u : Fin l → Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x ∈ A, ∀ h : ℤ, |windowFreq x h u N - Walks.patternProb ν u| < ε := by
  by_cases hl : l = 0
  · subst l
    have hfull : {x | Walks.block (Walks.forward x) 1 0 = u} = univ :=
      eq_univ_of_forall fun _ => Subsingleton.elim _ _
    filter_upwards [eventually_gt_atTop 0] with N hN
    intro x _ h
    have heq (n : ℕ) : wordWindow (h + n) 0 x = u := Subsingleton.elim _ _
    simpa [windowFreq, Walks.mean, heq, Nat.card_Icc, Walks.patternProb, hfull,
      (by positivity : (N : ℝ) ≠ 0)] using hε
  have hl' : 1 ≤ l := Nat.pos_of_ne_zero hl
  have hsub : Tendsto (fun j : ℕ => j - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+1)] with j hj
    omega
  have hm' : Tendsto (fun j => (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hsmall : Tendsto (fun j => 4 * δ j + 2 * (l : ℝ) / m j +
      |Walks.patternProb (laws (j-1)) u - Walks.patternProb ν u|) atTop (𝓝 0) := by
    have hr : Tendsto (fun j => 2 * (l : ℝ) / m j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm'
    simpa only [Function.comp_def, sub_self, abs_zero, mul_zero, add_zero] using
      (((hδ.const_mul 4).add hr).add (((hc l hl' u).comp hsub).sub_const
        (Walks.patternProb ν u)).abs)
  obtain ⟨j, hj, hs⟩ := ((eventually_ge_atTop l).and
    (hsmall.eventually (gt_mem_nhds hε))).exists
  have htail : Tendsto (fun N : ℕ => 4 * ((m j : ℝ) + 1) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    htail.eventually (gt_mem_nhds (sub_pos.mpr hs))] with N hN ht
  intro x hx h
  refine (abs_sub_le _ (Walks.patternProb (laws (j-1)) u) _).trans_lt ?_
  have hb := he j (hl'.trans hj) l hl' hj u N hN x hx h
  linarith

theorem uniformGeneric_of_windowEstimates (he : WindowEstimates A m δ laws)
    (hm : Tendsto m atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hc : PatternConvergence laws ν) : ∀ x ∈ A, UniformGeneric x ν := by
  intro x hx b u ε hε
  filter_upwards [he.eventually_lt hm hδ hc u hε] with N hN using hN x hx

/-! ## A single support point with all the distinguished prefixes -/

/-- A block seen anywhere on the support can be placed at time one on
the support, including when its original start was negative. -/
theorem Stationary.exists_prefix_of_occurrence (hν : Stationary ν)
    {u : Fin l → Bool} {y : Word} (hy : y ∈ K ν) {a : ℤ} (hu : wordWindow a l y = u) :
    ∃ x ∈ K ν, wordWindow 1 l x = u := by
  have hp := hν.patternProb_pos_of_mem_K hy a l
  rw [hu, ← hν.wordWindow_real 1 u, measureReal_def] at hp
  by_contra! hn
  have hz : (ν : Measure Word) {x | wordWindow 1 l x = u} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have hK : ∀ᵐ x ∂(ν : Measure Word), x ∈ K ν := Measure.support_mem_ae
    exact hK.mono hn
  simp [hz] at hp

/-- The one-step prefix property of the distinguished words. -/
def NestedPrefixes (m : ℕ → ℕ) (W : ∀ j, Fin (m j) → Bool) : Prop :=
  ∀ j, ∃ hj : m j ≤ m (j+1), ∀ i : Fin (m j), W (j+1) (Fin.castLE hj i) = W j i

theorem exists_support_prefixes (hν : Stationary ν) {W : ∀ j, Fin (m j) → Bool}
    (hn : NestedPrefixes m W)
    (ho : ∀ j, ∃ y ∈ K ν, ∃ a : ℤ, wordWindow a (m j) y = W j) :
    ∃ w ∈ K ν, ∀ j, wordWindow 1 (m j) w = W j := by
  let B (j : ℕ) := K ν ∩ {x | wordWindow 1 (m j) x = W j}
  have hclosed (j : ℕ) : IsClosed (B j) :=
    Measure.isClosed_support.inter (isClosed_eq (continuous_wordWindow 1 _) continuous_const)
  have hne (j : ℕ) : (B j).Nonempty := by
    obtain ⟨y, hy, _, hu⟩ := ho j
    exact hν.exists_prefix_of_occurrence hy hu
  have hstep (j : ℕ) : B (j+1) ⊆ B j := by
    obtain ⟨hj, hp⟩ := hn j
    rintro x ⟨hx, heq⟩
    refine ⟨hx, ?_⟩
    change wordWindow 1 (m (j+1)) x = W (j+1) at heq
    change wordWindow 1 (m j) x = W j
    funext i
    exact (congrFun heq (Fin.castLE hj i)).trans (hp i)
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    B hstep hne (hclosed 0).isCompact hclosed
  exact ⟨w, (mem_iInter.mp hw 0).1, fun j => (mem_iInter.mp hw j).2⟩

/-! ## Stabilization of the names -/

section Stabilization

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → Word} {g : X → Word}

/-- A common conull set of stabilization at every coordinate gives
convergence of the name in the product topology. -/
theorem ae_tendsto_word_of_stabilization
    (hs : ∀ i, ∀ᵐ y ∂μ, ∀ᶠ j in atTop, f j y i = g y i) :
    ∀ᵐ y ∂μ, Tendsto (fun j => f j y) atTop (𝓝 (g y)) := by
  filter_upwards [ae_all_iff.mpr hs] with y hy
  exact tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr'
    (Eventually.mono (hy i) fun _ h => h.symm)

/-- Any closed constraint holding at all sufficiently late stages passes
to the entire support of the limit law. -/
theorem support_subset_of_ae_tendsto (hg : AEMeasurable g μ)
    (hν : (ν : Measure Word) = μ.map g)
    (ht : ∀ᵐ y ∂μ, Tendsto (fun j => f j y) atTop (𝓝 (g y)))
    (hA : IsClosed A) (hmem : ∀ᶠ j in atTop, ∀ᵐ y ∂μ, f j y ∈ A) :
    K ν ⊆ A := by
  apply Measure.support_subset_of_isClosed hA
  change ∀ᵐ x ∂(ν : Measure Word), x ∈ A
  rw [hν]
  apply (ae_map_iff hg (p := fun x => x ∈ A) hA.measurableSet).mpr
  obtain ⟨k, hk⟩ := eventually_atTop.1 hmem
  have hall : ∀ᵐ y ∂μ, ∀ j, k ≤ j → f j y ∈ A := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases hj : k ≤ j
    · exact (hk j hj).mono fun _ hy _ => hy
    · exact ae_of_all _ fun _ h => (hj h).elim
  filter_upwards [ht, hall] with y hy h
  exact hA.mem_of_tendsto hy (eventually_atTop.2 ⟨k, h⟩)

/-- Stabilization also gives convergence of the positive-time pattern laws.
No stationarity of the approximating laws is needed here. -/
theorem patternConvergence_of_ae_tendsto [IsFiniteMeasure μ]
    (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (hν : (ν : Measure Word) = μ.map g)
    (ht : ∀ᵐ y ∂μ, Tendsto (fun j => f j y) atTop (𝓝 (g y))) :
    PatternConvergence (fun j => μ.map (f j)) ν := by
  intro b _ u
  let B := {x | wordWindow 1 b x = u}
  have hB : MeasurableSet B := window_measurableSet _ _
  have eq (v : X → Word) (hv : Measurable v) :
      Walks.patternProb (μ.map v) u = ∫ y, (v ⁻¹' B).indicator (1 : X → ℝ) y ∂μ := by
    rw [integral_indicator_one (hB.preimage hv), measureReal_def]
    simp only [Walks.patternProb, ← wordWindow_one, measureReal_def,
      Measure.map_apply hv hB, B]
  rw [hν, eq g hg]
  simp only [eq _ (hf _)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro j
    exact (measurable_const.indicator (hB.preimage (hf j))).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact ae_of_all _ fun y => by simp [Set.indicator]; split <;> simp
  · filter_upwards [ht] with y hy
    have hw := ((continuous_wordWindow 1 b).tendsto _).comp hy
    have he : ∀ᶠ j in atTop, wordWindow 1 b (f j y) = wordWindow 1 b (g y) :=
      hw.eventually ((isOpen_discrete {wordWindow 1 b (g y)}).mem_nhds rfl)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with j hj
    simp only [Set.indicator, mem_preimage, B, mem_ofPred_eq, hj]

end Stabilization

/-! ## The space of tilings

A second two-sided Boolean sequence marks the left endpoints of tiles.
The allowed contents are specified separately at every length. -/

abbrev TileFamily := (d : ℕ) → Set (Fin d → Bool)

/-- For d positive and a cut at t, test the tile content and that the next cut is at t+d. -/
def TileAt (T : TileFamily) (x c : Word) (t : ℤ) (d : ℕ) : Prop :=
  wordWindow t d x ∈ T d ∧ c (t+d) = true ∧
    wordWindow (t+1) (d-1) c = fun _ => false

/-- The gaps between cuts are `a` or `a+1`. The first condition excludes
a missing infinite tail of cuts in either direction. -/
def TileCuts (a : ℕ) (T : TileFamily) (x c : Word) : Prop :=
  ∀ t : ℤ, (∃ i : Fin (a+1), c (t + i.val) = true) ∧
    (c t = false ∨ TileAt T x c t a ∨ TileAt T x c t (a+1))

def tiledWords (a : ℕ) (T : TileFamily) : Set Word := {x | ∃ c, TileCuts a T x c}

section Tiling

variable {a : ℕ} {T : TileFamily} {x c : Word}

theorem TileCuts.next_tile (hc : TileCuts a T x c) {t : ℤ} (ht : c t = true) :
    ∃ d : ℕ, a ≤ d ∧ d ≤ a+1 ∧ TileAt T x c t d := by
  rcases (hc t).2 with hf | hs | hl
  · simp [ht] at hf
  · exact ⟨a, le_rfl, Nat.le_succ _, hs⟩
  · exact ⟨a+1, Nat.le_succ _, le_rfl, hl⟩

private theorem isClosed_tileAt (T : TileFamily) (t : ℤ) (d : ℕ) :
    IsClosed {p : Word × Word | TileAt T p.1 p.2 t d} := by
  simp only [TileAt, ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact (isClosed_discrete (T d)).preimage ((continuous_wordWindow t d).comp continuous_fst)
  · exact isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const
  · exact isClosed_eq ((continuous_wordWindow _ _).comp continuous_snd) continuous_const

/-- Closedness follows by projecting a compact space of pairs of words
and cut markers. The local tests are finite-coordinate conditions. -/
theorem isClosed_tiledWords (a : ℕ) (T : TileFamily) : IsClosed (tiledWords a T) := by
  let P := {p : Word × Word | TileCuts a T p.1 p.2}
  have hP : IsClosed P := by
    simp only [P, TileCuts, ofPred_forall, ofPred_and, ofPred_exists, ofPred_or]
    refine isClosed_iInter fun t => IsClosed.inter (isClosed_iUnion_of_finite fun i => ?_)
      (IsClosed.union ?_ ((isClosed_tileAt T t a).union (isClosed_tileAt T t (a+1))))
    · exact isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const
    · exact isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const
  have eq : tiledWords a T = Prod.fst '' P := by
    ext x
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨(x,c), hc, rfl⟩
    · rintro ⟨⟨y,c⟩, hc, rfl⟩
      exact ⟨c, hc⟩
  rw [eq]
  exact (hP.isCompact.image continuous_fst).isClosed

end Tiling

/-! ## Counting boundary errors -/

/-- Starts at offset `n` inside a tile, requiring the whole pattern to fit. -/
def tileContains {d : ℕ} (v : Fin d → Bool) (u : Fin l → Bool) (n : ℕ) : Prop :=
  ∃ hn : n + l ≤ d, (fun i : Fin l => v ⟨n + i.val, by omega⟩) = u

/-- Number of contained occurrences divided by the full tile length. -/
def tileFrequency {d : ℕ} (v : Fin d → Bool) (u : Fin l → Bool) : ℝ :=
  (∑ n ∈ Finset.range (d - (l-1)), if tileContains v u n then (1 : ℝ) else 0) / d

section Counting

private def windowHits (x : Word) (t : ℤ) (u : Fin l → Bool) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if wordWindow (t+n) l x = u then 1 else 0

private theorem windowFreq_eq_hits (x : Word) (h : ℤ) (u : Fin l → Bool) (N : ℕ) :
    windowFreq x h u N = windowHits x (h+1) u N / N := by
  unfold windowFreq Walks.mean windowHits
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N+1) by ext; simp,
    Finset.sum_Ico_eq_sum_range]
  simp [add_assoc]

private theorem hits_add (x : Word) (t : ℤ) (u : Fin l → Bool) (N M : ℕ) :
    windowHits x t u (N+M) = windowHits x t u N + windowHits x (t+N) u M := by
  simp only [windowHits, Finset.sum_range_add, Nat.cast_add, add_assoc]

private theorem hits_bounds (x : Word) (t : ℤ) (u : Fin l → Bool) (N : ℕ) :
    0 ≤ windowHits x t u N ∧ windowHits x t u N ≤ N := by
  unfold windowHits
  rw [Finset.sum_boole]
  refine ⟨by positivity, ?_⟩
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range N).le

private theorem tileFrequency_eq_hits (x : Word) (t : ℤ) (d : ℕ) (u : Fin l → Bool) :
    tileFrequency (wordWindow t d x) u = windowHits x t u (d - (l-1)) / d := by
  unfold tileFrequency windowHits
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  have hc : tileContains (wordWindow t d x) u n ↔ wordWindow (t+n) l x = u := by
    have hd : n + l ≤ d := by omega
    have hw : (fun i : Fin l => wordWindow t d x ⟨n + i.val, by omega⟩) =
        wordWindow (t+n) l x := by
      funext i
      simp [wordWindow, add_assoc]
    exact ⟨fun ⟨_, h⟩ => hw.symm.trans h, fun h => ⟨hd, hw.trans h⟩⟩
  simp only [hc]

/-- At most `l-1` extra starts are counted at a right edge. -/
private theorem hits_le_tile_error (x : Word) (t : ℤ) (u : Fin l → Bool)
    {d : ℕ} (hd : 0 < d) {p e : ℝ}
    (he : |tileFrequency (wordWindow t d x) u - p| ≤ e) :
    |windowHits x t u d - d * p| ≤ e * d + l := by
  let k := d - (l-1)
  have hk : k ≤ d := Nat.sub_le _ _
  have hsmall : ((d-k : ℕ) : ℝ) ≤ l := by
    exact_mod_cast (show d - k ≤ l by dsimp [k]; omega)
  have hs : |windowHits x t u k - d * p| ≤ e * d := by
    rw [tileFrequency_eq_hits] at he
    have hd' : (0 : ℝ) < d := by positivity
    have := mul_le_mul_of_nonneg_right he hd'.le
    conv_lhs at this => rhs; rw [← abs_of_pos hd']
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hd'.ne', mul_comm p] at this
    exact this
  have hsplit : windowHits x t u d =
      windowHits x t u k + windowHits x (t+k) u (d-k) := by
    rw [← hits_add, Nat.add_sub_of_le hk]
  obtain ⟨h₀, h₁⟩ := hits_bounds x (t+k) u (d-k)
  rw [hsplit]
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hs])

private theorem hits_error_add (x : Word) (t : ℤ) (u : Fin l → Bool) (p : ℝ) (N M : ℕ) :
    |windowHits x t u (N+M) - ((N+M : ℕ) : ℝ) * p| ≤
      |windowHits x t u N - N * p| + |windowHits x (t+N) u M - M * p| := by
  rw [hits_add, Nat.cast_add, add_mul, add_sub_add_comm]
  exact abs_add_le _ _

private theorem hits_error_crude (x : Word) (t : ℤ) (u : Fin l → Bool) (N : ℕ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |windowHits x t u N - N * p| ≤ N := by
  obtain ⟨h₀, h₁⟩ := hits_bounds x t u N
  have hle : (N : ℝ) * p ≤ N := mul_le_of_le_one_right (by positivity) hp.2
  have hge : 0 ≤ (N : ℝ) * p := mul_nonneg (by positivity) hp.1
  rw [abs_le]
  constructor <;> linarith

variable {a : ℕ} {T : TileFamily} {x c : Word} {u : Fin l → Bool} {p e : ℝ}

/-- Starting at a cut leaves only the partial tile at the far end.
Induct on the remaining length, removing one full tile at each step. -/
private theorem hits_error_from_cut (hc : TileCuts a T x c) (ha : 0 < a)
    (hp : p ∈ Icc (0 : ℝ) 1) (he : 0 ≤ e)
    (hgood : ∀ d, a ≤ d → d ≤ a+1 → ∀ v ∈ T d, |tileFrequency v u - p| ≤ e)
    (N : ℕ) (t : ℤ) (ht : c t = true) :
    |windowHits x t u N - N * p| ≤ (e + 2 * (l : ℝ) / a) * N + (a + 1 : ℝ) := by
  induction N using Nat.strong_induction_on generalizing t with
  | ind N ih =>
    obtain ⟨d, had, hda, hv, hc', _⟩ := hc.next_tile ht
    have hd := ha.trans_le had
    by_cases hN : d ≤ N
    · have hfull : |windowHits x t u d - d * p| ≤ (e + 2 * (l : ℝ) / a) * d := by
        refine (hits_le_tile_error x t u hd (hgood d had hda _ hv)).trans ?_
        rw [add_mul]
        apply add_le_add le_rfl
        calc
          (l : ℝ) ≤ 2 * (l : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) l)]
          _ = 2 * (l : ℝ) / a * a := (div_mul_cancel₀ _ (by positivity : (a : ℝ) ≠ 0)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast had) (by positivity)
      have hrest := ih (N-d) (by omega) (t+d) hc'
      have hadd := hits_error_add x t u p d (N-d)
      rw [Nat.add_sub_of_le hN] at hadd
      refine hadd.trans ((add_le_add hfull hrest).trans ?_)
      rw [← add_assoc, ← mul_add, ← Nat.cast_add, Nat.add_sub_of_le hN]
    · refine (hits_error_crude _ _ _ _ hp).trans ?_
      have hshort : (N : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (show N ≤ a+1 by omega)
      exact hshort.trans (le_add_of_nonneg_left (by positivity))

/-- The estimate of Theorem 5.3. The first cut costs at most one extra
partial tile. The assumptions involve only the individual allowed tiles. -/
theorem windowFreq_bound_of_tiled (hx : x ∈ tiledWords a T) (ha : 0 < a)
    (hp : p ∈ Icc (0 : ℝ) 1) (he : 0 ≤ e)
    (hgood : ∀ d, a ≤ d → d ≤ a+1 → ∀ v ∈ T d, |tileFrequency v u - p| ≤ e)
    (h : ℤ) {N : ℕ} (hN : 0 < N) :
    |windowFreq x h u N - p| ≤ e + 2 * (l : ℝ) / a + 4 * ((a : ℝ) + 1) / N := by
  obtain ⟨c, hc⟩ := hx
  let t := h + 1
  obtain ⟨r, hr⟩ := (hc t).1
  have hra : (r.val : ℝ) ≤ a := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  have hmain : |windowHits x t u N - N * p| ≤
      (e + 2 * (l : ℝ) / a) * N + 4 * ((a : ℝ) + 1) := by
    by_cases hrN : r.val ≤ N
    · have hleft := hits_error_crude x t u r.val hp
      have hrest := hits_error_from_cut hc ha hp he hgood (N-r.val) _ hr
      have hadd := hits_error_add x t u p r.val (N-r.val)
      rw [Nat.add_sub_of_le hrN] at hadd
      have hm : (e + 2 * (l : ℝ) / a) * ((N-r.val : ℕ) : ℝ) ≤
          (e + 2 * (l : ℝ) / a) * N :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N r.val) (by positivity)
      linarith
    · refine (hits_error_crude _ _ _ _ hp).trans ?_
      have hn : (N : ℝ) < r.val := by exact_mod_cast Nat.lt_of_not_ge hrN
      apply le_add_of_nonneg_of_le (by positivity)
      linarith
  have hN' : (0 : ℝ) < N := by positivity
  rw [windowFreq_eq_hits, div_sub' hN'.ne', abs_div, abs_of_pos hN',
    div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
  exact hmain

end Counting

/-! ## Support conclusions from the stage data -/

/-- The per-tile frequency hypothesis, with the full tile length in the
denominator. The family is consulted only at the two possible lengths. -/
def TileEstimates (families : ℕ → TileFamily) (m : ℕ → ℕ) (δ : ℕ → ℝ)
    (laws : ℕ → Walks.Law) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ b : ℕ, 1 ≤ b → b ≤ j → ∀ u : Fin b → Bool,
    ∀ d, m j ≤ d → d ≤ m j + 1 → ∀ v ∈ families j d,
      |tileFrequency v u - Walks.patternProb (laws (j-1)) u| ≤ 4 * δ j

variable {families : ℕ → TileFamily} {W : ∀ j, Fin (m j) → Bool}

theorem windowEstimates_of_tilings (hprob : ∀ j, IsProbabilityMeasure (laws j))
    (hm : ∀ j, 1 ≤ j → 0 < m j) (hd : ∀ j, 1 ≤ j → 0 ≤ δ j)
    (ht : ∀ j, 1 ≤ j → A ⊆ tiledWords (m j) (families j))
    (he : TileEstimates families m δ laws) : WindowEstimates A m δ laws := by
  intro j hj b hb hbj u N hN x hx h
  have : IsProbabilityMeasure (laws (j-1)) := hprob _
  exact windowFreq_bound_of_tiled (ht j hj hx) (hm j hj)
    (p := Walks.patternProb (laws (j-1)) u) ⟨measureReal_nonneg, measureReal_le_one⟩
    (mul_nonneg (by norm_num) (hd j hj)) (he j hj b hb hbj u) h hN

theorem tileContains.occurs {d n : ℕ} {t : ℤ} {x : Word} {u : Fin l → Bool}
    (hu : tileContains (wordWindow t d x) u n) : wordWindow (t+n) l x = u := by
  obtain ⟨hn, he⟩ := hu
  refine Eq.trans ?_ he
  funext i
  simp [wordWindow, add_assoc]

/-- Each level-`j+1` tile contains the distinguished level-`j` word. -/
def ContainsPrefixes (families : ℕ → TileFamily) (m : ℕ → ℕ)
    (W : ∀ j, Fin (m j) → Bool) : Prop :=
  ∀ j d, m (j+1) ≤ d → d ≤ m (j+1) + 1 → ∀ v ∈ families (j+1) d,
    ∃ n, tileContains v (W j) n

theorem exists_prefixes_of_tilings (hν : Stationary ν)
    (ht : ∀ j, 1 ≤ j → K ν ⊆ tiledWords (m j) (families j))
    (hn : NestedPrefixes m W) (hc : ContainsPrefixes families m W) :
    ∃ w ∈ K ν, ∀ j, wordWindow 1 (m j) w = W j := by
  have ha : ∀ᵐ y ∂(ν : Measure Word), y ∈ K ν := Measure.support_mem_ae
  obtain ⟨y, hy⟩ := ha.exists
  apply exists_support_prefixes hν hn
  intro j
  obtain ⟨c, hcuts⟩ := ht (j+1) (by omega) hy
  obtain ⟨r, hr⟩ := (hcuts 0).1
  obtain ⟨d, hd, hd', hv, _⟩ := hcuts.next_tile hr
  obtain ⟨n, hn⟩ := hc j d hd hd' _ hv
  exact ⟨y, hy, _, hn.occurs⟩

/-- Support and genericity in Theorem 5.3, for arbitrary measurable
approximating names. The same point realizes every distinguished prefix. -/
theorem support_of_tiled_limits {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : ℕ → X → Word} {g : X → Word}
    (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (hlaw : (ν : Measure Word) = μ.map g) (hν : Stationary ν)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun j => f j y) atTop (𝓝 (g y)))
    (hm : ∀ j, 1 ≤ j → 0 < m j) (hm' : Tendsto m atTop atTop)
    (hd : ∀ j, 1 ≤ j → 0 ≤ δ j) (hd' : Tendsto δ atTop (𝓝 0))
    (ht : ∀ j, 1 ≤ j → ∀ᶠ k in atTop, ∀ᵐ y ∂μ, f k y ∈ tiledWords (m j) (families j))
    (he : TileEstimates families m δ (fun j => μ.map (f j)))
    (hn : NestedPrefixes m W) (hc : ContainsPrefixes families m W) :
    (∀ j, 1 ≤ j → K ν ⊆ tiledWords (m j) (families j)) ∧
    (∀ x ∈ K ν, UniformGeneric x ν) ∧ Minimal ν ∧ UniqueInvariant ν ∧
    ∃ w ∈ K ν, UniformGeneric w ν ∧ ∀ j, wordWindow 1 (m j) w = W j := by
  have hK (j : ℕ) (hj : 1 ≤ j) : K ν ⊆ tiledWords (m j) (families j) :=
    support_subset_of_ae_tendsto hg.aemeasurable hlaw hlim (isClosed_tiledWords _ _) (ht j hj)
  have hprob (j : ℕ) : IsProbabilityMeasure (μ.map (f j)) :=
    ⟨by rw [Measure.map_apply (hf j) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hu := uniformGeneric_of_windowEstimates (windowEstimates_of_tilings hprob hm hd hK he)
    hm' hd' (patternConvergence_of_ae_tendsto hf hg hlaw hlim)
  obtain ⟨w, hw, hw'⟩ := exists_prefixes_of_tilings hν hK hn hc
  exact ⟨hK, hu, minimal_of_uniformGeneric hν hu, uniqueInvariant_of_uniformGeneric hν hu,
    w, hw, hu w hw, hw'⟩

/-! ## The limiting odd reading -/

section Readings

variable {μ : Measure State} {F : ℕ → State → Bool} {C : ℕ → ℝ}
    {b : Schedule} {g : Waves}

/-- The eventual value of the reading, with value false where there is
no eventual value. The latter set is null under summable changes. -/
def stabilizedSign (F : ℕ → State → Bool) (p : State) : Bool :=
  if ∀ᶠ j in atTop, F j p = true then true else false

theorem measurable_stabilizedSign (hf : ∀ j, Measurable (F j)) : Measurable (stabilizedSign F) := by
  have hm : MeasurableSet {p | ∀ᶠ j in atTop, F j p = true} := by
    simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hf j) (measurableSet_singleton _)
  exact Measurable.ite hm measurable_const measurable_const

theorem stabilizedSign_eq_of_eventually {p : State} {v : Bool}
    (hv : ∀ᶠ j in atTop, F j p = v) : stabilizedSign F p = v := by
  cases v with
  | true => exact ite_eq_left hv
  | false =>
    apply ite_eq_right
    intro h
    obtain ⟨_, h₁, h₂⟩ := (h.and hv).exists
    simp [h₁] at h₂

private theorem stable_after {p : State} {n : ℕ} (hn : ∀ j ≥ n, F (j+1) p = F j p) :
    ∀ j ≥ n, F j p = F n p := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (hn j hj).trans ih

/-- `C j` controls the change from stage `j` to stage `j+1`. -/
def ChangeBounds (μ : Measure State) (F : ℕ → State → Bool) (C : ℕ → ℝ) : Prop :=
  ∀ j, μ.real {p | F (j+1) p ≠ F j p} ≤ C j

variable [IsFiniteMeasure μ]

private theorem sum_changes_le (hc : ChangeBounds μ F C) (hs : Summable C) (n : ℕ) :
    (∑' k, μ {p | F (k+n+1) p ≠ F (k+n) p}) ≤ ENNReal.ofReal (∑' k, C (k+n)) := by
  have hpos : ∀ k, 0 ≤ C (k+n) := fun k => measureReal_nonneg.trans (hc _)
  rw [ENNReal.ofReal_tsum_of_nonneg hpos ((summable_nat_add_iff n).mpr hs)]
  refine tsum_le_tsum fun k => ?_
  simpa using ENNReal.ofReal_le_ofReal (hc (k+n))

/-- Borel–Cantelli gives almost sure eventual equality. -/
theorem ChangeBounds.ae_stabilizes (hc : ChangeBounds μ F C) (hs : Summable C) :
    ∀ᵐ p ∂μ, ∀ᶠ j in atTop, F j p = stabilizedSign F p := by
  have hsum := (sum_changes_le hc hs 0).trans_lt ENNReal.ofReal_lt_top
  simp only [Nat.add_zero] at hsum
  filter_upwards [ae_eventually_notMem hsum.ne] with p hp
  obtain ⟨n, hn⟩ := eventually_atTop.mp hp
  have hv : ∀ᶠ j in atTop, F j p = F n p :=
    eventually_atTop.mpr ⟨n, stable_after fun j hj => not_not.mp (hn j hj)⟩
  rwa [stabilizedSign_eq_of_eventually hv]

/-- Oddness passes to the eventual value on the same conull set, by
comparing the readings at both signs at each stage. -/
theorem ChangeBounds.oddSign (hc : ChangeBounds μ F C) (hs : Summable C)
    (ho : ∀ j, OddSign μ (F j)) : OddSign μ (stabilizedSign F) := by
  refine ⟨measurable_stabilizedSign fun j => (ho j).1, ?_⟩
  filter_upwards [hc.ae_stabilizes hs, ae_all_iff.mpr fun j => (ho j).2] with p hp hodd
  apply stabilizedSign_eq_of_eventually
  filter_upwards [hp] with j hj
  rw [hodd j, hj]

/-- Union bound for the disagreement with any fixed stage. -/
theorem ChangeBounds.tail_error (hc : ChangeBounds μ F C) (hs : Summable C) (n : ℕ) :
    μ.real {p | stabilizedSign F p ≠ F n p} ≤ ∑' k, C (k+n) := by
  have hsub : {p | stabilizedSign F p ≠ F n p} ⊆
      ⋃ k : ℕ, {p | F (k+n+1) p ≠ F (k+n) p} := by
    intro p hp
    by_contra h
    apply hp
    apply stabilizedSign_eq_of_eventually
    refine eventually_atTop.mpr ⟨n, stable_after ?_⟩
    intro j hj
    by_contra hdiff
    exact h (mem_iUnion.mpr ⟨j-n, by simpa [Nat.sub_add_cancel hj] using hdiff⟩)
  have hle := (measure_mono (μ := μ) hsub).trans
    ((measure_iUnion_le _).trans (sum_changes_le hc hs n))
  have hpos : 0 ≤ ∑' k, C (k+n) := tsum_nonneg fun k => measureReal_nonneg.trans (hc _)
  rw [measureReal_def, ← ENNReal.ofReal_le_ofReal_iff hpos,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hle

/-- Transport eventual equality through every forward and backward iterate,
then intersect the countably many conull sets. -/
theorem ChangeBounds.ae_tendsto_names (hc : ChangeBounds μ F C) (hs : Summable C)
    (hp : MeasurePreserving (T b g) μ μ) (hb : MeasurePreserving (Tback b g) μ μ) :
    ∀ᵐ p ∂μ, Tendsto (fun j => name b g (F j) p) atTop
      (𝓝 (name b g (stabilizedSign F) p)) := by
  apply ae_tendsto_word_of_stabilization
  intro i
  by_cases hi : 0 ≤ i
  · simpa only [name, ite_eq_left hi] using
      (hp.iterate i.toNat).quasiMeasurePreserving.ae (hc.ae_stabilizes hs)
  · simpa only [name, ite_eq_right hi] using
      (hb.iterate (-i).toNat).quasiMeasurePreserving.ae (hc.ae_stabilizes hs)

end Readings

/-! ## The paper's geometric tolerances -/

/-- Only indices `j ≥ 1` are used for the tile tests. -/
def tileTolerance (ε : ℝ) (j : ℕ) : ℝ := min 1 ε / 2 ^ (j+6)

/-- The change from stage `j` to stage `j+1`. -/
def tileChangeBudget (ε : ℝ) (j : ℕ) : ℝ := 2 * tileTolerance ε (j+1) ^ 2

theorem tileTolerance_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    0 < tileTolerance ε j := by
  unfold tileTolerance
  positivity

theorem tileTolerance_tendsto (ε : ℝ) : Tendsto (tileTolerance ε) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n+6)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 6)
  exact tendsto_const_nhds.div_atTop ht

private theorem tileChangeBudget_add (ε : ℝ) (n k : ℕ) :
    tileChangeBudget ε (k+n) = tileChangeBudget ε n * (1/4 : ℝ) ^ k := by
  have he : tileTolerance ε (k+n+1) = tileTolerance ε (n+1) / 2 ^ k := by
    unfold tileTolerance
    rw [show k+n+1+6 = (n+1+6)+k by omega, pow_add, div_div]
  unfold tileChangeBudget
  rw [he, div_pow, one_div, inv_pow, ← pow_mul, mul_comm k, pow_mul]
  norm_num
  ring

theorem summable_tileChangeBudget (ε : ℝ) : Summable (tileChangeBudget ε) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num : (1/4 : ℝ) < 1)).mul_left (tileChangeBudget ε 0)
  exact hs.congr fun k => by simpa using (tileChangeBudget_add ε 0 k).symm

/-- Sum of the squared-error tail, beginning with the change into stage `n+1`. -/
theorem tsum_tileChangeBudget (ε : ℝ) (n : ℕ) :
    (∑' k, tileChangeBudget ε (k+n)) = 8 * tileTolerance ε (n+1) ^ 2 / 3 := by
  simp only [tileChangeBudget_add ε n, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) < 1)]
  unfold tileChangeBudget
  ring

section TowerSupport

variable {μ : Measure State} [IsProbabilityMeasure μ] {F : ℕ → State → Bool}
    {b : Schedule} {g : Waves} {ε : ℝ}

/-- The numerical estimate used at the start of the matching argument. -/
theorem tile_tail_error (hc : ChangeBounds μ F (tileChangeBudget ε)) (n : ℕ) :
    μ.real {p | stabilizedSign F p ≠ F n p} ≤ 8 * tileTolerance ε (n+1) ^ 2 / 3 := by
  rw [← tsum_tileChangeBudget]
  exact hc.tail_error (summable_tileChangeBudget ε) n

theorem tile_initial_error (hc : ChangeBounds μ F (tileChangeBudget ε)) (hε : 0 < ε) :
    μ.real {p | stabilizedSign F p ≠ F 0 p} < ε := by
  refine (tile_tail_error hc 0).trans_lt ?_
  have hmin : 0 < min 1 ε := lt_min zero_lt_one hε
  have hsq : (min 1 ε)^2 ≤ min 1 ε := by
    rw [sq]
    exact mul_le_of_le_one_right hmin.le (min_le_left _ _)
  norm_num [tileTolerance]
  linarith [min_le_right (1 : ℝ) ε]

omit [IsProbabilityMeasure μ] in
private theorem measurable_tower_name
    (hp : MeasurePreserving (T b g) μ μ) (hb : MeasurePreserving (Tback b g) μ μ)
    {H : State → Bool} (hm : Measurable H) : Measurable (name b g H) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : 0 ≤ i
  · simp only [name, ite_eq_left hi]
    exact hm.comp (hp.measurable.iterate i.toNat)
  · simp only [name, ite_eq_right hi]
    exact hm.comp (hb.measurable.iterate (-i).toNat)

/-- Theorem 5.3, from odd readings and their stage data to the limit and
its support. The construction of the stages and the matching argument
are separate. Stationarity may be supplied by the name-shift theorem. -/
theorem support_of_tiled_readings (hε : 0 < ε)
    (hp : MeasurePreserving (T b g) μ μ) (hb : MeasurePreserving (Tback b g) μ μ)
    (ho : ∀ j, OddSign μ (F j)) (hch : ChangeBounds μ F (tileChangeBudget ε))
    (hlaw : (ν : Measure Word) = μ.map (name b g (stabilizedSign F))) (hν : Stationary ν)
    (hm : ∀ j, 1 ≤ j → 0 < m j) (hm' : Tendsto m atTop atTop)
    (ht : ∀ j, 1 ≤ j → ∀ᶠ k in atTop, ∀ᵐ p ∂μ,
      name b g (F k) p ∈ tiledWords (m j) (families j))
    (he : TileEstimates families m (tileTolerance ε) (fun j => μ.map (name b g (F j))))
    (hn : NestedPrefixes m W) (hc : ContainsPrefixes families m W) :
    OddSign μ (stabilizedSign F) ∧ μ.real {p | stabilizedSign F p ≠ F 0 p} < ε ∧
    (∀ j, 1 ≤ j → K ν ⊆ tiledWords (m j) (families j)) ∧
    (∀ x ∈ K ν, UniformGeneric x ν) ∧ Minimal ν ∧ UniqueInvariant ν ∧
    ∃ w ∈ K ν, UniformGeneric w ν ∧ ∀ j, wordWindow 1 (m j) w = W j := by
  have hs := summable_tileChangeBudget ε
  have hodd := hch.oddSign hs ho
  exact ⟨hodd, tile_initial_error hch hε,
    support_of_tiled_limits (fun j => measurable_tower_name hp hb (ho j).1)
      (measurable_tower_name hp hb hodd.1) hlaw hν (hch.ae_tendsto_names hs hp hb) hm hm'
      (fun j _ => (tileTolerance_pos hε j).le) (tileTolerance_tendsto ε) ht he hn hc⟩

end TowerSupport

end StationaryWords.Shift
