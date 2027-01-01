-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MovingAxes

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

/-! Converse in Section 3.4. Either infinitely many whole blocks are constant,
or each parity of sufficiently late blocks uses pairwise disjoint starts.
In both cases a disjoint subsequence preserves divergence of the series.
Positive and negative excursions on that subsequence exclude any limit. -/

theorem moving_block_series (M v : ℕ → ℕ) (hv : StrictMono v)
    (hM : ¬ Summable (fun j => (1 / 2 : ℝ) ^ M j))
    (c : ℝ) (hc : 0 < c) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hl : ∀ j, (M j : ℝ) ≤ c * 2 ^ (v j) → (1 / 2 : ℝ) ^ (M j + 1) ≤ f j) :
    ¬ Summable f := by
  intro hs
  apply hM
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 : ℝ)/2 < 1)
  refine Summable.of_norm_bounded_eventually_nat ((hs.mul_left 2).add hg) ?_
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with j hj
  rw [pow_one, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)] at hj
  have hj' := hj.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show j ≤ v j from hv.id_le j)) hc.le)
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1/2) ^ M j)]
  by_cases hm : (M j : ℝ) ≤ c * 2 ^ v j
  · have h := hl j hm
    rw [pow_succ] at h
    linarith [show (0 : ℝ) ≤ (1/2) ^ j by positivity]
  · have hjm : j ≤ M j := by exact_mod_cast (hj'.trans (lt_of_not_ge hm)).le
    exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hjm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hf j)))

private theorem moving_infinitely_often {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (hm : ∀ j, MeasurableSet (E j))
    (hi : iIndepSet E μ) (hs : ¬ Summable (fun j => μ.real (E j))) :
    ∀ᵐ x ∂μ, ∃ᶠ j in atTop, x ∈ E j := by
  have ht : ∑' j, μ (E j) = ∞ := by
    by_contra ht
    exact hs (ENNReal.summable_toReal ht)
  have hE : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat']
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun j => hm (j + n)
  have h1 := measure_limsup_eq_one hm hi ht
  have hae : ∀ᵐ x ∂μ, x ∈ limsup E atTop := by
    rw [ae_iff]
    change μ (limsup E atTop)ᶜ = 0
    rw [measure_compl hE (measure_ne_top _ _), measure_univ, h1, tsub_self]
  exact hae.mono fun _ hx => mem_limsup_iff_frequently_mem.mp hx

theorem moving_block_limit (f : ℕ → ℝ) {z : ℂ}
    (hz : Tendsto (avg fun n => (f n : ℂ)) atTop (𝓝 z)) :
    Tendsto (fun j => (∑ n ∈ block j, f n) / (2 : ℝ) ^ j) atTop (𝓝 z.re) := by
  let s (j : ℕ) := 2^j - 1
  have ht : Tendsto s atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
    apply tendsto_atTop.2
    intro m
    filter_upwards [h.eventually (eventually_ge_atTop (m + 1))] with j hj
    unfold s
    omega
  have hreal : Tendsto (fun j => (avg (fun n => (f n : ℂ)) (s j)).re) atTop (𝓝 z.re) :=
    (hz.comp ht).re
  have hi : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hratio : Tendsto (fun j => (s j : ℝ) / 2 ^ j) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hi.inv_tendsto_atTop
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with j
    simp only [Pi.inv_apply, s, Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))), Nat.cast_one,
      Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self (by positivity : (2 : ℝ)^j ≠ 0), one_div]
  let P (j : ℕ) := ∑ n ∈ Finset.Ico 1 (2 ^ j), f n
  have hp : Tendsto (fun j => P j / (2 : ℝ) ^ j) atTop (𝓝 z.re) := by
    have h := hreal.mul hratio
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
    have hI : Finset.Ico 1 (2 ^ j) = Finset.Icc 1 (s j) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico, s]
      omega
    simp only [avg, P, hI, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.ofReal_re]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity : (s j : ℝ) ≠ 0)]
  have h := ((hp.comp (tendsto_add_atTop_nat 1)).const_mul 2).sub hp
  rw [show 2 * z.re - z.re = z.re by ring] at h
  apply h.congr'
  filter_upwards with j
  have e : P (j + 1) = P j + ∑ n ∈ block j, f n := by
    unfold P block
    rw [Finset.sum_Ico_consecutive f (by exact one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))
      (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (Nat.le_succ j))]
  dsimp only [Function.comp_apply]
  rw [e, pow_succ]
  ring

private theorem moving_mem_block {j n : ℕ} (hn : n ∈ block j) :
    0 < n ∧ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) :=
  ⟨lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hn).1, Finset.mem_Ico.mp hn⟩

private theorem moving_first (j : ℕ) : 2 ^ j ∈ block j :=
  Finset.mem_Ico.mpr ⟨le_rfl, pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self _)⟩

private theorem moving_before {i j m n : ℕ} (h : i < j) (hm : m ∈ block i) (hn : n ∈ block j) :
    m < n :=
  (moving_mem_block hm).2.2.trans_le
    ((pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) h).trans (moving_mem_block hn).2.1)

theorem moving_subsequence {k : ℕ} (u : Path k) (hs : SingleIntervals u)
    {δ : ℝ} (_hδ : 0 < δ) (hδ' : δ < 1)
    (hh : ¬ Summable (fun j => (1 / 2 : ℝ) ^ occupation u j δ)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      Pairwise (fun i j => Disjoint ((block (v i)).image u) ((block (v j)).image u)) ∧
      ¬ Summable (fun j => (1 / 2 : ℝ) ^ occupation u (v j) δ) := by
  let C (j : ℕ) := ∀ n ∈ block j, u n = u (2 ^ j)
  by_cases hc : ∃ᶠ j in atTop, C j
  · let last (j : ℕ) := C j ∧ ∀ i > j, C i → u (2 ^ i) ≠ u (2 ^ j)
    have hl (N : ℕ) : ∃ j > N, last j := by
      obtain ⟨j, hj, hjc⟩ := frequently_atTop'.mp hc N
      obtain ⟨l, r, _, _, h⟩ := hs (u (2 ^ j)) ⟨2 ^ j, by positivity, rfl⟩
      let A := (Finset.range (r + 1)).filter fun i => C i ∧ u (2 ^ i) = u (2 ^ j)
      have hm (i) (hi : C i) (he : u (2 ^ i) = u (2 ^ j)) : i ∈ A := by
        have hle := ((h (2 ^ i) (by positivity)).mp he).2
        have hpow := Nat.lt_two_pow_self (n := i)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, he⟩
      have hjA := hm j hjc rfl
      have hn : A.Nonempty := ⟨j, hjA⟩
      obtain ⟨_, ha, he⟩ := Finset.mem_filter.mp (A.max'_mem hn)
      exact ⟨A.max' hn, hj.trans_le (A.le_max' j hjA), ha, fun i hi hi' he' =>
        hi.not_ge (A.le_max' i (hm i hi' (he'.trans he)))⟩
    obtain ⟨v, hv, hlast⟩ := Nat.exists_strictMono_subsequence hl
    refine ⟨v, hv, ?_, ?_⟩
    · have hd {i j : ℕ} (h : i < j) :
          Disjoint ((block (v i)).image u) ((block (v j)).image u) := by
        rw [Finset.disjoint_left]
        intro a hi hj
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hj
        exact (hlast i).2 _ (hv h) (hlast j).1
          (((hlast j).1 n hn).symm.trans (he.trans ((hlast i).1 m hm)))
      intro i j hij
      exact (lt_or_gt_of_ne hij).elim hd (fun h => (hd h).symm)
    · intro hsum
      have hM (j) : occupation u (v j) δ ≤ 1 := by
        have hV : visits u (v j) {u (2 ^ v j)} = 2 ^ v j := by
          rw [visits, Finset.filter_true_of_mem (fun n hn =>
            Finset.mem_singleton.mpr ((hlast j).1 n hn)), block_card]
        apply Nat.sInf_le
        refine ⟨{u (2 ^ v j)}, Finset.card_singleton _, ?_⟩
        rw [hV, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_of_le_one_left (by positivity) hδ'.le
      obtain ⟨j, hj⟩ := (hsum.tendsto_atTop_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).exists
      have hle := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num) (hM j)
      rw [pow_one] at hle
      exact hj.not_ge hle
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.mp hc)
    let f (j : ℕ) := (1/2 : ℝ) ^ occupation u (j + N) δ
    have hbad : ¬ Summable f := fun h => hh ((summable_nat_add_iff N).mp h)
    have hex : ∃ a : ℕ, ¬ Summable (fun j => f (2 * j + a)) := by
      by_contra! h
      exact hbad (Summable.even_add_odd (h 0) (h 1))
    obtain ⟨a, ha⟩ := hex
    let v (j : ℕ) := 2 * j + a + N
    refine ⟨v, by intro i j h; unfold v; omega, ?_, ha⟩
    have hd {i j : ℕ} (h : i < j) :
        Disjoint ((block (v i)).image u) ((block (v j)).image u) := by
      rw [Finset.disjoint_left]
      intro a' hi hj
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hj
      obtain ⟨l, r, _, _, hh'⟩ := hs (u m) ⟨m, (moving_mem_block hm).1, rfl⟩
      have hleft := ((hh' m (moving_mem_block hm).1).mp rfl).1
      have hright := ((hh' n (moving_mem_block hn).1).mp he).2
      have heq (b) (hb : b ∈ block (v i + 1)) : u b = u m := by
        apply (hh' b (moving_mem_block hb).1).mpr
        exact ⟨hleft.trans (moving_before (Nat.lt_succ_self _) hm hb).le,
          (moving_before (by unfold v; omega : v i + 1 < v j) hb hn).le.trans hright⟩
      apply hN (v i + 1) (by unfold v; omega)
      exact fun b hb => (heq b hb).trans (heq _ (moving_first _)).symm
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim hd (fun h => (hd h).symm)

theorem moving_progression {k q : ℕ} (hq : 0 < q) (u : Path k) (hs : SingleIntervals u)
    (j : ℕ) (F : Sites k) :
    visits u j F ≤ q * (((block j).filter fun n : ℕ => Allowed q n ∧ u n ∈ F).card + F.card) := by
  let B := block j
  let A := B.filter fun n : ℕ => Allowed q n
  let m (n : ℕ) := 1 + q * ((n-1)/q)
  have hm (n : ℕ) (hn : 0 < n) : m n + (n-1)%q = n := by
    unfold m
    have := Nat.mod_add_div (n-1) q
    omega
  have ha (n) : Allowed q (m n) := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(((n-1)/q : ℕ) : ℤ), ?_⟩
    simp only [m, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  have hv (v : Site k) :
      (B.filter fun n => u n = v).card ≤ q * ((A.filter fun n => u n = v).card + 1) := by
    let S := B.filter fun n => u n = v
    let T := A.filter fun n => u n = v
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      obtain ⟨haB, hav⟩ := Finset.mem_filter.mp (S.min'_mem hne)
      obtain ⟨l, r, _, _, h⟩ := hs v ⟨a, (moving_mem_block haB).1, hav⟩
      have mem (n) (hn : n ∈ S) : m n ∈ insert (m a) T := by
        have han : a ≤ n := S.min'_le n hn
        obtain ⟨hnB, hnv⟩ := Finset.mem_filter.mp hn
        obtain ⟨hpos, hlo, hhi⟩ := moving_mem_block hnB
        have hmn : m n ≤ n := Nat.le.intro (hm n hpos)
        by_cases hx : m n = m a
        · exact Finset.mem_insert.mpr (Or.inl hx)
        have hma : m a ≤ m n :=
          Nat.add_le_add_left (Nat.mul_le_mul_left q
            (Nat.div_le_div_right (Nat.sub_le_sub_right han 1))) 1
        have ham : a ≤ m n := by
          have hmod := Nat.mod_lt (a-1) hq
          have he := hm a (moving_mem_block haB).1
          have hquot : (a-1)/q < (n-1)/q := by
            by_contra! hh
            exact hx (le_antisymm
              (Nat.add_le_add_left (Nat.mul_le_mul_left q hh) 1) hma)
          have hgap := Nat.mul_le_mul_left q (show (a-1)/q + 1 ≤ (n-1)/q from hquot)
          rw [Nat.mul_add, Nat.mul_one] at hgap
          unfold m at *
          omega
        have hmb : m n ∈ block j := Finset.mem_Ico.mpr
          ⟨(moving_mem_block haB).2.1.trans ham, hmn.trans_lt hhi⟩
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hmb, ha n⟩,
           (h _ (moving_mem_block hmb).1).mpr
            ⟨((h a (moving_mem_block haB).1).mp hav).1.trans ham,
              hmn.trans ((h n hpos).mp hnv).2⟩⟩))
      calc
        S.card ≤ ((Finset.range q) ×ˢ (insert (m a) T)).card := by
          refine Finset.card_le_card_of_injOn (fun n => ((n-1)%q, m n)) ?_ ?_
          · intro n hn
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), mem n hn⟩
          · intro n hn b hb he
            have hn' := hm n (moving_mem_block (Finset.mem_filter.mp hn).1).1
            have hb' := hm b (moving_mem_block (Finset.mem_filter.mp hb).1).1
            obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
            exact hn'.symm.trans (by rw [h₁, h₂]; exact hb')
        _ ≤ q * (T.card + 1) := by
          rw [Finset.card_product, Finset.card_range]
          exact Nat.mul_le_mul_left _ (Finset.card_insert_le _ _)
    · change S.card ≤ _
      simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  have hsum := Finset.sum_le_sum (s := F) (fun v _ => hv v)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_card_fiberwise_eq_card_filter] at hsum
  simpa only [visits, A, B, Finset.filter_filter] using hsum

variable {k : ℕ}

private theorem moving_flip_other' (i : Fin k) {a b : Site k}
    (ha : layer a = 0) (hb : layer b = 0) (h : b ≠ a) (D : Axes k) :
    axialProduct (movingFlip i a D) b = axialProduct D b :=
  movingFlip_other (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) i
    (fun e => h (congrArg Subtype.val e)) D

private theorem moving_reverse (i : Fin k) (G : Sites k) (hG : ∀ v ∈ G, layer v = 0) :
    ∃ T : Axes k → Axes k, MeasurePreserving T (axesLaw k) (axesLaw k) ∧
      ∀ D, ∀ v ∈ G, axialProduct (T D) v = -axialProduct D v := by
  suffices h : ∃ T : Axes k → Axes k, MeasurePreserving T (axesLaw k) (axesLaw k) ∧
      ∀ D, ∀ v, layer v = 0 →
        axialProduct (T D) v = if v ∈ G then -axialProduct D v else axialProduct D v by
    obtain ⟨T, ht, he⟩ := h
    exact ⟨T, ht, fun D v hv => by simpa only [ite_eq_left hv] using he D v (hG v hv)⟩
  induction G using Finset.induction_on with
  | empty => exact ⟨id, MeasurePreserving.id _, by simp⟩
  | @insert a G ha ih =>
    obtain ⟨T, ht, he⟩ := ih fun v hv => hG v (Finset.mem_insert_of_mem hv)
    have ha' := hG a (Finset.mem_insert_self _ _)
    refine ⟨movingFlip i a ∘ T, (movingFlip_preserving i a).comp ht, ?_⟩
    intro D v hv
    by_cases h : v = a
    · subst v
      simp [movingFlip_neg, he D a ha', ha]
    · simp [moving_flip_other' i ha' hv h, he D v hv, h]

private theorem moving_half (μ : Measure (Axes k)) [IsProbabilityMeasure μ]
    (B E : Set (Axes k)) (hB : MeasurableSet B)
    (T : Axes k → Axes k) (hT : MeasurePreserving T μ μ)
    (he : E ⊆ B ∪ T ⁻¹' B) : μ.real E / 2 ≤ μ.real B := by
  have h := (measureReal_mono (μ := μ) he).trans (measureReal_union_le B (T ⁻¹' B))
  rw [hT.measureReal_preimage hB.nullMeasurableSet] at h
  linarith

private theorem moving_force (i : Fin k) (G : Sites k) (hG : ∀ v ∈ G, layer v = 0)
    (E : Set (Axes k)) (hm : MeasurableSet E) (b : Bool)
    (he : ∀ v ∈ G, ∀ D ∈ E, movingFlip i v D ∈ E) :
    (1/2 : ℝ) ^ G.card * (axesLaw k).real E ≤
      (axesLaw k).real {D ∈ E | ∀ v ∈ G, axialProduct D v = sign b} := by
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  induction G using Finset.induction_on with
  | empty => simp
  | @insert a G ha ih =>
    have hi := ih (fun v hv => hG v (Finset.mem_insert_of_mem hv))
      (fun v hv => he v (Finset.mem_insert_of_mem hv))
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    let A := {D ∈ E | ∀ v ∈ G, axialProduct D v = sign b}
    let B := {D ∈ E | ∀ v ∈ insert a G, axialProduct D v = sign b}
    have hB : MeasurableSet B := by
      change MeasurableSet {D | D ∈ E ∧ ∀ v ∈ insert a G, axialProduct D v = sign b}
      rw [Set.ofPred_and]
      refine hm.inter ?_
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
        (moving_axial_measurable v) (measurableSet_singleton _)
    have hsub : A ⊆ B ∪ (movingFlip i a) ⁻¹' B := by
      rintro D ⟨hD, h⟩
      by_cases haD : axialProduct D a = sign b
      · exact Or.inl ⟨hD, by rw [Finset.forall_mem_insert]; exact ⟨haD, h⟩⟩
      refine Or.inr ⟨he a (Finset.mem_insert_self _ _) D hD, ?_⟩
      rw [Finset.forall_mem_insert]
      constructor
      · rw [movingFlip_neg]
        rcases moving_axial_sign a D with hx | hx <;> cases b <;> simp [hx, sign] at haD ⊢
      · intro v hv
        have hva : v ≠ a := by rintro rfl; exact ha hv
        rw [moving_flip_other' i (hG a (Finset.mem_insert_self _ _))
          (hG v (Finset.mem_insert_of_mem hv)) hva, h v hv]
    have hhalf := moving_half _ _ _ hB _ (movingFlip_preserving i a) hsub
    exact (show _ ≤ (axesLaw k).real A / 2 by
      change _ ≤ (axesLaw k).real A at hi
      linarith).trans hhalf

theorem moving_block_tail {k q : ℕ} (hk : 3 ≤ k) (u : Path k) (hu : InLayer u)
    (j : ℕ) (F : Sites k) (b : Bool) :
    (1 / 2 : ℝ) ^ (F.card + 1) ≤ (axesLaw k).real {D |
      (((block j).filter fun n : ℕ => Allowed q n ∧ u n ∈ F).card : ℝ) ≤
        sign b * ∑ n ∈ block j, if Allowed q n then axialProduct D (u n) else 0} := by
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  let i : Fin k := ⟨0, by omega⟩
  let W := (block j).filter fun n : ℕ => Allowed q n ∧ u n ∈ F
  let L := (block j).filter fun n : ℕ => Allowed q n ∧ u n ∉ F
  let G := W.image u
  have hG (v) (hv : v ∈ G) : layer v = 0 := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    exact hu n (moving_mem_block (Finset.mem_filter.mp hn).1).1
  have hsub : G ⊆ F := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hn).2.2
  have hL (n) (hn : n ∈ L) := hu n (moving_mem_block (Finset.mem_filter.mp hn).1).1
  let g (D : Axes k) := ∑ n ∈ L, sign b * axialProduct D (u n)
  let E := {D | 0 ≤ g D}
  have hm : MeasurableSet E := by
    unfold E g axialProduct
    exact measurableSet_le measurable_const (by fun_prop)
  have hE : 1/2 ≤ (axesLaw k).real E := by
    obtain ⟨T, ht, he⟩ := moving_reverse i (L.image u) (by
      intro a ha
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      exact hL _ hn)
    have hrev (D) : g (T D) = -g D := by
      unfold g
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n hn => by
        rw [he D _ (Finset.mem_image_of_mem _ hn), mul_neg]
    rw [← probReal_univ (μ := axesLaw k)]
    apply moving_half _ _ _ hm T ht
    intro D _
    change 0 ≤ g D ∨ 0 ≤ g (T D)
    rw [hrev, neg_nonneg]
    exact le_total _ _
  have hinv (v) (hv : v ∈ G) (D) (hD : D ∈ E) : movingFlip i v D ∈ E := by
    have he : g (movingFlip i v D) = g D := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnv : u n ≠ v := fun h => (Finset.mem_filter.mp hn).2.2 (h.symm ▸ hsub hv)
      rw [moving_flip_other' i (hG v hv) (hL n hn) hnv]
    exact show 0 ≤ g (movingFlip i v D) by rw [he]; exact hD
  rw [pow_succ]
  refine (mul_le_mul (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (Finset.card_le_card hsub)) hE (by norm_num) (by positivity)).trans ?_
  refine (moving_force i G hG E hm b hinv).trans (measureReal_mono ?_)
  rintro D ⟨hD, h⟩
  change (W.card : ℝ) ≤ sign b * ∑ n ∈ block j, if Allowed q n then axialProduct D (u n) else 0
  have he : sign b * (∑ n ∈ block j, if Allowed q n then axialProduct D (u n) else 0) =
      (W.card : ℝ) + g D := by
    have hW : (∑ n ∈ W, sign b * axialProduct D (u n)) = (W.card : ℝ) := by
      have hsign : sign b * sign b = 1 := by cases b <;> norm_num [sign]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun n hn => by
        rw [h _ (Finset.mem_image_of_mem u hn), hsign])]
      simp
    rw [← hW, Finset.mul_sum]
    unfold W g L
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : Allowed q n <;> by_cases hv : u n ∈ F <;> simp [hn, hv]
  rw [he]
  exact le_add_of_nonneg_right hD

private theorem moving_events_indep {k : ℕ}
    (keys : ℕ → Finset (Fin k × Site k)) (hd : Pairwise fun i j => Disjoint (keys i) (keys j))
    (E : ℕ → Set (Axes k)) (hm : ∀ j, MeasurableSet (E j))
    (he : ∀ i D D', (∀ x ∈ keys i, D x = D' x) → (D ∈ E i ↔ D' ∈ E i)) :
    iIndepSet E (axesLaw k) := by
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  have hi : iIndepFun (fun i (D : Axes k) => D i) (axesLaw k) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  let R (s : Finset (Fin k × Site k)) (D : Axes k) (i : ↥s) := D i.val
  have rep (s : Finset (Fin k × Site k)) (B : Set (Axes k))
      (h : ∀ D D', (∀ i ∈ s, D i = D' i) → (D ∈ B ↔ D' ∈ B)) :
      ∃ U : Set (↥s → Bool), MeasurableSet U ∧ B = R s ⁻¹' U := by
    refine ⟨R s '' B, Set.Finite.measurableSet (Set.toFinite _), ?_⟩
    ext D
    exact ⟨fun hD => ⟨D, hD, rfl⟩, fun ⟨D', hD', hR⟩ =>
      (h D' D (fun i hi => congrFun hR ⟨i, hi⟩)).mp hD'⟩
  rw [iIndepSet_iff_meas_biInter hm]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    have hins : (⋂ j ∈ insert i S, E j) = E i ∩ ⋂ j ∈ S, E j := by
      ext D
      simp only [Set.mem_iInter, Finset.forall_mem_insert, Set.mem_inter_iff]
    rw [hins, Finset.prod_insert hn, ← ih]
    have hd' : Disjoint (keys i) (S.biUnion keys) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hx'
      exact Finset.disjoint_left.mp (hd (show i ≠ j from fun e => hn (e.symm ▸ hj))) hx h
    obtain ⟨U, hmU, hU⟩ := rep (keys i) (E i) (he i)
    obtain ⟨V, hmV, hV⟩ := rep (S.biUnion keys) (⋂ j ∈ S, E j) (by
      intro D D' h
      simp only [Set.mem_iInter]
      exact forall_congr' fun j => forall_congr' fun hj =>
        he j D D' (fun x hx => h x (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩)))
    rw [hU, hV]
    exact (hi.indepFun_finset _ _ hd' (fun i => measurable_pi_apply i)).measure_inter_preimage_eq_mul
      U V hmU hmV

private theorem moving_event_measurable {k : ℕ} (q : ℕ) (u : Path k) (b : Bool)
    (j : ℕ) (a : ℝ) :
    MeasurableSet {D : Axes k | a ≤
      sign b * ∑ n ∈ block j, if Allowed q n then axialProduct D (u n) else 0} := by
  apply measurableSet_le measurable_const
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro n _
  by_cases h : Allowed q n
  · simp only [ite_eq_left h]
    exact moving_axial_measurable _
  · simp [h]

theorem moving_block_indep {k q : ℕ} (_hk : 3 ≤ k) (u : Path k) (hu : InLayer u)
    (v : ℕ → ℕ)
    (hd : Pairwise (fun i j => Disjoint ((block (v i)).image u) ((block (v j)).image u)))
    (b : Bool) (a : ℕ → ℝ) :
    iIndepSet (fun j => {D : Axes k | a j ≤
      sign b * ∑ n ∈ block (v j), if Allowed q n then axialProduct D (u n) else 0})
      (axesLaw k) := by
  let keys (j : ℕ) := (block (v j)).biUnion fun n =>
    Finset.univ.image (fun i => axialKey i (u n))
  refine moving_events_indep keys ?_ _ (fun j => moving_event_measurable q u b (v j) (a j)) ?_
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨n, hn, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨m, hm, hx'⟩ := Finset.mem_biUnion.mp hx'
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, he⟩ := Finset.mem_image.mp hx'
    have hba : b = a := congrArg Prod.fst he
    subst b
    have hmn := axialKey_injective_on_layer a
      ((hu m (moving_mem_block hm).1).trans (hu n (moving_mem_block hn).1).symm) he
    exact Finset.disjoint_left.mp (hd hij) (Finset.mem_image_of_mem _ hn)
      (Finset.mem_image.mpr ⟨m, hm, hmn⟩)
  · intro i D D' h
    have hsum : (∑ n ∈ block (v i), if Allowed q n then axialProduct D (u n) else 0) =
        ∑ n ∈ block (v i), if Allowed q n then axialProduct D' (u n) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      have he : axialProduct D (u n) = axialProduct D' (u n) :=
        Finset.prod_congr rfl fun l hl =>
          congrArg sign (h _ (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem _ hl⟩))
      rw [he]
    simp only [Set.mem_ofPred_eq, hsum]

/-- Failure of the series gives both signs of large deviations infinitely
often on a subsequence of disjoint blocks. No assumption on a putative
random limit is needed. -/
theorem moving_necessary {k : ℕ} (p : Params k) (u : Path k) (hu : InLayer u)
    (hs : SingleIntervals u) (hh : ¬ HeavyVisits u) :
    ∀ᵐ D ∂axesLaw k, ¬ ∃ v : ℂ, Tendsto
      (avg fun n => if Allowed p.q n then (axialProduct D (u n) : ℂ) else 0)
      atTop (𝓝 v) := by
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  unfold HeavyVisits at hh
  push Not at hh
  obtain ⟨δ, hδ, hδ', hh⟩ := hh
  obtain ⟨v, hv, hd, hdiv⟩ := moving_subsequence u hs hδ hδ' hh
  have hq : 0 < p.q := by have := p.hk; have := p.hq; omega
  have hqR : (0 : ℝ) < p.q := by exact_mod_cast hq
  let c := δ / (2 * (p.q : ℝ))
  have hc : 0 < c := by unfold c; positivity
  let X (D : Axes k) (n : ℕ) := if Allowed p.q n then axialProduct D (u n) else 0
  let Z (D : Axes k) (j : ℕ) := (∑ n ∈ block (v j), X D n) / (2 : ℝ) ^ v j
  have extremes (b : Bool) : ∀ᵐ D ∂axesLaw k, ∃ᶠ j in atTop, c ≤ sign b * Z D j := by
    let E (j : ℕ) := {D : Axes k | c * 2 ^ (v j) ≤ sign b * ∑ n ∈ block (v j), X D n}
    have hm (j) : MeasurableSet (E j) := moving_event_measurable p.q u b (v j) _
    have hi : iIndepSet E (axesLaw k) :=
      moving_block_indep (q := p.q) p.hk u hu v hd b (fun j => c * 2 ^ (v j))
    have hns : ¬ Summable (fun j => (axesLaw k).real (E j)) := by
      apply moving_block_series (fun j => occupation u (v j) δ) v hv hdiv c hc _
        (fun _ => measureReal_nonneg)
      intro j hj
      obtain ⟨F, hF, hV⟩ := occupation_attained u (v j) hδ'.le
      let W := (block (v j)).filter fun n : ℕ => Allowed p.q n ∧ u n ∈ F
      have hprog : (visits u (v j) F : ℝ) ≤ (p.q : ℝ) * ((W.card : ℝ) + F.card) := by
        exact_mod_cast moving_progression hq u hs (v j) F
      rw [← hF] at hj ⊢
      have hw : c * 2 ^ v j ≤ (W.card : ℝ) := by
        have he : (p.q : ℝ) * (c * 2 ^ v j) = δ * 2 ^ v j / 2 := by
          unfold c
          field_simp
        apply le_of_mul_le_mul_left _ hqR
        linarith [mul_le_mul_of_nonneg_left hj hqR.le]
      refine (moving_block_tail (q := p.q) p.hk u hu (v j) F b).trans (measureReal_mono ?_)
      exact fun D hD => hw.trans hD
    filter_upwards [moving_infinitely_often _ E hm hi hns] with D hD
    exact hD.mono fun j hj => by
      unfold Z
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ v j)]
      exact hj
  filter_upwards [extremes true, extremes false] with D hp hn
  rintro ⟨z, hz⟩
  have hz' : Tendsto (avg fun n => (X D n : ℂ)) atTop (𝓝 z) := by
    simpa only [X, apply_ite Complex.ofReal, Complex.ofReal_zero] using hz
  have hlim : Tendsto (Z D) atTop (𝓝 z.re) :=
    (moving_block_limit _ hz').comp hv.tendsto_atTop
  have hp' := ge_of_tendsto_of_frequently (hlim.const_mul (sign true)) hp
  have hn' := ge_of_tendsto_of_frequently (hlim.const_mul (sign false)) hn
  norm_num [sign] at hp' hn'
  linarith


end StationaryWords.Fields
