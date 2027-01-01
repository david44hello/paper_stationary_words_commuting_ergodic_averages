-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpData
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! ## Theorem 4.5, light visits

Retain visits whose shifted path satisfies the return bound past a common
cutoff. The first retained visit to a site is the origin for counting all
later retained visits there. Include this first visit in the cutoff test. -/

/-! ### A maximal inequality for bad starting positions -/

section Maximal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X}

/-- The uniform-in-N exceptional visit count uses times 1 through N.
Apply the maximal ergodic inequality to the indicator pulled back once. -/
private theorem bad_prefix_bound (hs : MeasurePreserving T μ μ)
    {B : Set X} (hm : MeasurableSet B) {δ : ℝ} (hd : 0 < δ) :
    μ.real {x | ¬ ∀ N : ℕ,
      (((Finset.Icc 1 N).filter fun n => T^[n] x ∈ B).card : ℝ) ≤ δ * N} ≤
        μ.real B / δ := by
  let A := T ⁻¹' B
  have hA : MeasurableSet A := hs.measurable hm
  let f := A.indicator (fun _ => (1 : ℝ))
  let g := f - fun _ => δ
  let E := {x | 0 < birkhoffSumSup T g x}
  have hf : Integrable f μ := (integrable_const _).indicator hA
  have hmax : 0 ≤ ∫ x in E, f x - δ ∂μ :=
    setIntegral_birkhoffSumSup_nonneg μ hs (hf.sub (integrable_const _))
  rw [integral_sub hf.integrableOn (integrable_const δ), setIntegral_const, smul_eq_mul,
    sub_nonneg] at hmax
  have hE : μ.real E * δ ≤ μ.real B := by
    refine hmax.trans ((setIntegral_le_integral hf ?_).trans ?_)
    · filter_upwards with x
      simp only [f, Set.indicator, Pi.zero_apply]
      split <;> norm_num
    · have ha : μ.real A = μ.real B := by
        rw [Measure.real, Measure.real, show μ A = μ B from hs.measure_preimage hm.nullMeasurableSet]
      simp only [f, integral_indicator_const _ hA, smul_eq_mul, mul_one, ha, le_refl]
  refine (measureReal_mono ?_).trans ((le_div_iff₀ hd).mpr hE)
  intro x hx
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨N, hn⟩ := hx
  change 0 < birkhoffSumSup T g x
  rw [birkhoffSumSup]
  refine lt_iSup_iff.mpr ⟨N, EReal.coe_pos.mpr ?_⟩
  have hsum : birkhoffSum T f N x =
      (((Finset.Icc 1 N).filter fun n => T^[n] x ∈ B).card : ℝ) := by
    rw [birkhoffSum, ← Finset.sum_boole,
      show Finset.Icc 1 N = Finset.Ico 1 (N+1) by ext; simp, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, A, Set.indicator, mem_preimage, Nat.add_comm 1 i,
      Function.iterate_succ_apply']
  rw [show g = f - (fun _ => δ) from rfl, birkhoffSum_sub_apply, sub_pos, hsum]
  simpa only [birkhoffSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hn

/-- For a decreasing null tail some cutoff works for every prefix, almost
surely. This needs no ergodicity of T. -/
private theorem ae_uniform_cutoff (hs : MeasurePreserving T μ μ)
    (B : ℕ → Set X) (hm : ∀ K, MeasurableSet (B K)) (hmono : Antitone B)
    (ht : ∀ᵐ x ∂μ, ∃ K, x ∉ B K) {δ : ℝ} (hd : 0 < δ) :
    ∀ᵐ x ∂μ, ∃ K, ∀ N : ℕ,
      (((Finset.Icc 1 N).filter fun n => T^[n] x ∈ B K).card : ℝ) ≤ δ * N := by
  have hnull : μ (⋂ K, B K) = 0 := by
    rw [ae_iff] at ht
    convert ht using 2
    ext x
    simp
  have hlim : Tendsto (fun K => μ.real (B K)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := B)
      (fun K => (hm K).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
    rw [hnull] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have h := hlim.div_const δ
  rw [zero_div] at h
  apply ge_of_tendsto h
  filter_upwards with K
  refine (measureReal_mono ?_).trans (bad_prefix_bound hs (hm K) hd)
  exact fun x hx hk => hx ⟨K, hk⟩

end Maximal

section Visits

variable {G : Type*} [AddCommGroup G]

omit [AddCommGroup G] in
private theorem shift_coord (c : Increments G) (n : ℕ) (i : ℤ) :
    (shift^[n] c) i = c ((n:ℤ)+i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[n] c) (1+i) = _
    rw [ih]
    push_cast
    rw [add_assoc]

private theorem return_from_visit (c : Increments G) {n m : ℕ}
    (hn : n ≤ m) (he : position c m = position c n) :
    position (shift^[n] c) (m-n) = 0 := by
  have h : position c (n+(m-n)) = position c n + position (shift^[n] c) (m-n) := by
    simp only [position, Finset.sum_range_add, shift_coord, Nat.cast_add]
  rw [Nat.add_sub_of_le hn, he] at h
  exact add_eq_left.mp h.symm

/-- Subtract the time of the first retained visit. All nonzero offsets
are distinct returns of its shifted walk, within the same horizon N. -/
private theorem site_count (c : Increments G) {N : ℕ} (S : Finset ℕ)
    (hs : S ⊆ Finset.Icc 1 N) (a : G)
    (ha : (S.filter fun n => position c n = a).Nonempty) :
    ∃ n ∈ S, (S.filter fun m => position c m = a).card ≤ 1 + visits (shift^[n] c) 0 N := by
  let F := S.filter fun m => position c m = a
  let n := F.min' ha
  have hn : n ∈ F := Finset.min'_mem _ _
  obtain ⟨hsn, hna⟩ := Finset.mem_filter.mp hn
  let A := (Finset.Icc 1 N).filter fun r => position (shift^[n] c) r = 0
  refine ⟨n, hsn, ?_⟩
  calc
    F.card ≤ (insert 0 A).card := by
      apply Finset.card_le_card_of_injOn (fun m => m-n)
      · intro m hm
        have hl : n ≤ m := Finset.min'_le _ _ hm
        obtain ⟨hms, hma⟩ := Finset.mem_filter.mp hm
        have hu := (Finset.mem_Icc.mp (hs hms)).2
        rcases hl.eq_or_lt with he | he
        · simp [he]
        exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr (by change 1 ≤ m-n ∧ m-n ≤ N; omega),
            return_from_visit c hl (hma.trans hna.symm)⟩))
      · intro m hm k hk he
        have hm' : n ≤ m := Finset.min'_le _ _ hm
        have hk' : n ≤ k := Finset.min'_le _ _ hk
        change m-n = k-n at he
        omega
    _ ≤ A.card + 1 := Finset.card_insert_le _ _
    _ = 1 + visits (shift^[n] c) 0 N := Nat.add_comm _ _

private def ell (N : ℕ) : ℝ := Real.log (Real.log (Real.log N))

private theorem ell_pos : ∀ᶠ N : ℕ in atTop, 0 < ell N := by
  have h : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact (h.eventually (eventually_gt_atTop 1)).mono fun _ hn => Real.log_pos hn

private theorem ell_small : Tendsto (fun N : ℕ => ell N / N) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h' : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
  · filter_upwards [ell_pos] with N hn
    exact div_nonneg hn.le (Nat.cast_nonneg _)
  · filter_upwards [h.eventually (eventually_gt_atTop 0), h'.eventually (eventually_gt_atTop 0)]
      with N hn hn'
    exact div_le_div_of_nonneg_right
      ((Real.log_le_self hn.le).trans (Real.log_le_self hn'.le)) (Nat.cast_nonneg _)

private def bad (ε : ℝ) (K : ℕ) : Set (Increments G) :=
  {c | ∃ N ≥ K, ε < (1 + (visits c 0 N : ℝ)) * ell N / N}

private theorem third_cutoff {c : Increments G} (ht : ThirdLog c) {ε : ℝ} (he : 0 < ε) :
    ∃ K, c ∉ bad ε K := by
  have h : Tendsto (fun N : ℕ => (1 + (visits c 0 N : ℝ)) * ell N / N) atTop (𝓝 0) := by
    simpa only [ell, add_mul, one_mul, add_div, add_zero] using ell_small.add ht
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  exact ⟨K, fun ⟨N, hn, hbad⟩ => (hK N hn).not_gt hbad⟩

private theorem retained_bound (c : Increments G) {ε : ℝ} (he : 0 < ε)
    {K N : ℕ} (hn : K ≤ N) (hl : 0 < ell N)
    (S : Finset ℕ) (hs : S ⊆ Finset.Icc 1 N)
    (hg : ∀ n ∈ S, shift^[n] c ∉ bad ε K) (a : G) :
    (((S.filter fun n => position c n = a).card : ℝ) / N) * ell N ≤ ε := by
  by_cases ha : (S.filter fun n => position c n = a).Nonempty
  · obtain ⟨n, hn', hcount⟩ := site_count c S hs a ha
    have hgood : (1 + (visits (shift^[n] c) 0 N : ℝ)) * ell N / N ≤ ε :=
      le_of_not_gt fun h => hg n hn' ⟨N, hn, h⟩
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcount) hl.le) (Nat.cast_nonneg _)).trans hgood
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
    simpa using he.le

variable [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]

private theorem measurable_origin_count (N : ℕ) :
    Measurable (fun c : Increments G => visits c 0 N) := by
  have hp (n : ℕ) : Measurable (fun c : Increments G => position c n) := by
    unfold position
    fun_prop
  simp only [visits, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun n _ =>
    Measurable.ite (hp n (measurableSet_singleton _)) measurable_const measurable_const

private theorem measurable_bad (ε : ℝ) (K : ℕ) :
    MeasurableSet (bad (G := G) ε K) := by
  unfold bad
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun N => (MeasurableSet.const _).inter ?_
  have hm : Measurable (fun c : Increments G => (visits c 0 N : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_origin_count N)
  exact measurableSet_lt measurable_const (((measurable_const.add hm).mul_const _).div_const _)

private theorem cutoff_ae {μ : Measure (Increments G)} [IsProbabilityMeasure μ]
    (hs : MeasurePreserving shift μ μ) (ht : ∀ᵐ c ∂μ, ThirdLog c)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᵐ c ∂μ, ∃ K, ∀ N : ℕ,
      (((Finset.Icc 1 N).filter fun n => shift^[n] c ∈ bad ε K).card : ℝ) ≤ ε * N := by
  apply ae_uniform_cutoff hs (bad ε) (measurable_bad ε) _ _ he
  · intro K M h c hc
    obtain ⟨N, hn, hbad⟩ := hc
    exact ⟨N, h.trans hn, hbad⟩
  · exact ht.mono fun _ hc => third_cutoff hc he

end Visits

/-- The third logarithm return condition lets us discard a small proportion
of times and control the retained visits uniformly over all sites. -/
theorem light_of_third {G : Type*} [AddCommGroup G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {μ : Measure (Increments G)} [IsProbabilityMeasure μ]
    (hs : MeasurePreserving shift μ μ) (ht : ∀ᵐ c ∂μ, ThirdLog c) :
    ∀ᵐ c ∂μ, Light (position c) := by
  have h := ae_all_iff.mpr (fun j : ℕ => cutoff_ae hs ht (1 / (j+1)) (by positivity))
  filter_upwards [h] with c hc
  intro δ hd η hη
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hd hη)
  let ε : ℝ := 1 / (j+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K, hK⟩ := hc j
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0, ell_pos] with N hn hn' hl
  let S := (Finset.Icc 1 N).filter fun n => shift^[n] c ∉ bad ε K
  have hs' : S ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  refine ⟨S, hs', ?_, fun a => ?_⟩
  · have heq : Finset.Icc 1 N \ S = (Finset.Icc 1 N).filter
        fun n => shift^[n] c ∈ bad ε K := by
      ext n
      simp only [Finset.mem_sdiff, S, Finset.mem_filter]
      tauto
    rw [heq]
    exact ((div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr (hK N)).trans
      (lt_min_iff.mp hj).1.le
  · exact (retained_bound c he hn hl S hs' (fun _ h => (Finset.mem_filter.mp h).2) a).trans
      (lt_min_iff.mp hj).2.le

end StationaryWords.Walks.Jumps
