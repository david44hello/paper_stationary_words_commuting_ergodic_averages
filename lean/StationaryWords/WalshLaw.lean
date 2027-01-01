-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.OddWalsh
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private def flipAt (k : ℤ) (D : Word) : Word :=
  Function.update D k (!D k)

private lemma measurable_flipAt (k : ℤ) : Measurable (flipAt k) := by
  unfold flipAt
  apply measurable_pi_lambda
  intro i
  by_cases h : i = k
  · subst h
    have : (fun x : Word => Function.update x i (!x i) i) = (fun x : Word => !x i) := by
      ext x; simp
    rw [this]
    exact (measurable_of_countable (fun b : Bool => !b)).comp (measurable_pi_apply i)
  · have : (fun x : Word => Function.update x k (!x k) i) = (fun x : Word => x i) := by
      ext x; simp [h]
    rw [this]
    exact measurable_pi_apply i

private lemma flipAt_involutive (k : ℤ) : Function.Involutive (flipAt k) := by
  intro D
  ext i
  unfold flipAt
  by_cases h : i = k
  · subst h; simp
  · simp [h]

private lemma measurable_walsh (E : Finset ℤ) : Measurable (walsh E) := by
  unfold walsh
  apply Finset.measurable_prod
  intro j _
  have hm : Measurable sign := measurable_of_countable sign
  exact hm.comp (measurable_pi_apply j)

private lemma measurable_decide_pos : Measurable (fun x : ℝ => decide (0 < x)) := by
  intro s _
  have hpred : MeasurableSet {x : ℝ | 0 < x} := measurableSet_Ioi
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have : (fun x : ℝ => decide (0 < x)) ⁻¹' s = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      cases h : decide (0 < x)
      · exact hf
      · exact ht
    rw [this]
    exact MeasurableSet.univ
  · have : (fun x : ℝ => decide (0 < x)) ⁻¹' s = {x : ℝ | 0 < x} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_setOf_eq]
      cases h : decide (0 < x)
      · simp only [decide_eq_false_iff_not] at h
        exact ⟨fun hfs => False.elim (hf hfs), fun hx => False.elim (h hx)⟩
      · simp only [decide_eq_true_eq] at h
        exact ⟨fun _ => h, fun _ => ht⟩
    rw [this]
    exact hpred
  · have : (fun x : ℝ => decide (0 < x)) ⁻¹' s = {x : ℝ | 0 < x}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq]
      cases h : decide (0 < x)
      · simp only [decide_eq_false_iff_not] at h
        exact ⟨fun _ => h, fun _ => hf⟩
      · simp only [decide_eq_true_eq] at h
        exact ⟨fun hts => False.elim (ht hts), fun hx => False.elim (hx h)⟩
    rw [this]
    exact hpred.compl
  · have : (fun x : ℝ => decide (0 < x)) ⁻¹' s = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      cases h : decide (0 < x)
      · exact hf
      · exact ht
    rw [this]
    exact MeasurableSet.empty

private lemma measurable_walshField (E : Finset ℤ) : Measurable (walshField E) := by
  unfold walshField
  apply measurable_pi_lambda
  intro j
  have hshift : Measurable (fun D : Word => fun i : ℤ => D (i + j)) := by
    apply measurable_pi_lambda
    intro i
    exact measurable_pi_apply (i + j)
  have hw : Measurable (fun D : Word => walsh E (fun i => D (i + j))) :=
    (measurable_walsh E).comp hshift
  exact measurable_decide_pos.comp hw

private lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private lemma walsh_ne_zero (E : Finset ℤ) (D : Word) : walsh E D ≠ 0 := by
  unfold walsh
  rw [Finset.prod_ne_zero_iff]
  intro a _
  cases D a <;> simp [sign]

private lemma walshField_flipAt_eq {E : Finset ℤ} {t k : ℤ} (h : k - t ∉ E) (D : Word) :
    walshField E (flipAt k D) t = walshField E D t := by
  unfold walshField walsh
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  have hik : i + t ≠ k := by
    intro heq
    apply h
    rw [← heq, add_sub_cancel_right]
    exact hi
  simp [flipAt, hik]

private lemma walshField_flipAt_not {E : Finset ℤ} {t k : ℤ} (h : k - t ∈ E) (D : Word) :
    walshField E (flipAt k D) t = !walshField E D t := by
  have hprod : walsh E (fun i => flipAt k D (i + t)) = -walsh E (fun i => D (i + t)) := by
    unfold walsh
    rw [← Finset.mul_prod_erase E _ h, ← Finset.mul_prod_erase E _ h]
    dsimp only
    have h1 : flipAt k D (k - t + t) = !D (k - t + t) := by
      rw [sub_add_cancel]
      simp [flipAt]
    have h2 : ∏ x ∈ E.erase (k - t), sign (flipAt k D (x + t)) =
        ∏ x ∈ E.erase (k - t), sign (D (x + t)) := by
      apply Finset.prod_congr rfl
      intro x hx
      have hne : x ≠ k - t := (Finset.mem_erase.mp hx).1
      have hxk : x + t ≠ k := by omega
      simp [flipAt, hxk]
    rw [h1, sign_not, h2, neg_mul]
  unfold walshField
  rw [hprod]
  have hnz : walsh E (fun i => D (i + t)) ≠ 0 := walsh_ne_zero E _
  rcases lt_trichotomy (walsh E (fun i => D (i + t))) 0 with hlt | heq | hgt
  · have hpos : 0 < -walsh E (fun i => D (i + t)) := neg_pos.mpr hlt
    have hn : ¬(0 < walsh E (fun i => D (i + t))) := not_lt.mpr (le_of_lt hlt)
    simp [hpos, hn]
  · exact absurd heq hnz
  · have hneg : ¬(0 < -walsh E (fun i => D (i + t))) := not_lt.mpr (neg_nonpos.mpr (le_of_lt hgt))
    simp [hgt, hneg]

private lemma uniformOn_bool_singleton (b : Bool) :
    uniformOn (Set.univ : Set Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton]
  have hcard : Fintype.card Bool = 2 := rfl
  rw [hcard, Nat.cast_two, one_div]

private lemma uniformOn_bool_not (s : Set Bool) :
    uniformOn (Set.univ : Set Bool) ((fun b => !b) ⁻¹' s) = uniformOn (Set.univ : Set Bool) s := by
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    have hp : (fun b => !b) ⁻¹' Set.univ = Set.univ := rfl
    rw [hs, hp]
  · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
    have hp : (fun b => !b) ⁻¹' ({true} : Set Bool) = {false} := by
      ext b; cases b <;> simp
    rw [hs, hp, uniformOn_bool_singleton, uniformOn_bool_singleton]
  · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
    have hp : (fun b => !b) ⁻¹' ({false} : Set Bool) = {true} := by
      ext b; cases b <;> simp
    rw [hs, hp, uniformOn_bool_singleton, uniformOn_bool_singleton]
  · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    have hp : (fun b => !b) ⁻¹' (∅ : Set Bool) = ∅ := rfl
    rw [hs, hp]

private lemma uniformOn_bool_sum (s : Set Bool) :
    uniformOn (Set.univ : Set Bool) s = ∑ b : Bool, if b ∈ s then (2 : ℝ≥0∞)⁻¹ else 0 := by
  have htwo : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [hs, measure_univ, Fintype.sum_bool]
    simp only [Set.mem_univ, ↓reduceIte, htwo]
  · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
    rw [hs, uniformOn_bool_singleton true, Fintype.sum_bool]
    simp
  · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
    rw [hs, uniformOn_bool_singleton false, Fintype.sum_bool]
    simp
  · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    rw [hs, measure_empty, Fintype.sum_bool]
    simp

private lemma measurePreserving_flipAt (k : ℤ) :
    MeasurePreserving (flipAt k) (Walks.fair ℤ) (Walks.fair ℤ) := by
  refine ⟨measurable_flipAt k, ?_⟩
  unfold Walks.fair
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_flipAt k) (MeasurableSet.pi s.countable_toSet ht)]
  let t' : ℤ → Set Bool := fun i => if i = k then (fun b => !b) ⁻¹' t i else t i
  have hpre : flipAt k ⁻¹' Set.pi s t = Set.pi s t' := by
    ext D
    simp only [Set.mem_preimage, Set.mem_pi, t']
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro _
    by_cases hik : i = k
    · subst hik
      simp [flipAt]
    · simp [flipAt, hik]
  have ht' : ∀ i ∈ s, MeasurableSet (t' i) := by
    intro i _
    exact MeasurableSet.of_discrete
  rw [hpre, Measure.infinitePi_pi _ ht']
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [t']
  split_ifs with hik
  · exact uniformOn_bool_not (t i)
  · rfl

private lemma measurableSet_pattern (E S : Finset ℤ) (p : S → Bool) :
    MeasurableSet {D : Word | ∀ t : S, walshField E D t.1 = p t} := by
  have : {D : Word | ∀ t : S, walshField E D t.1 = p t} =
      ⋂ t : S, (fun D => walshField E D t.1) ⁻¹' {p t} := by
    ext D
    simp
  rw [this]
  apply MeasurableSet.iInter
  intro t
  exact ((measurable_pi_apply t.1).comp (measurable_walshField E)) (MeasurableSet.singleton (p t))

private lemma walsh_cylinder {E : Finset ℤ} (he : E.Nonempty) :
    ∀ (S : Finset ℤ) (p : S → Bool),
      (Walks.fair ℤ) {D | ∀ t : S, walshField E D t.1 = p t} = ((2 : ℝ≥0∞)⁻¹) ^ S.card := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro p
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · have hu : {D : Word | ∀ t : (∅ : Finset ℤ), walshField E D t.1 = p t} = Set.univ := by
        ext D; simp
      have hn : n = 0 := by simpa using hcard.symm
      rw [hu, hn, pow_zero, measure_univ]
    · let t₀ := S.max' hSne
      have ht₀ : t₀ ∈ S := Finset.max'_mem S hSne
      let S' := S.erase t₀
      have hcard_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
      have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem ht₀
      have hS'_lt : S'.card < n := by omega
      let p' : S' → Bool := fun t => p ⟨t.1, Finset.mem_of_mem_erase t.2⟩
      let p_opp : S → Bool := fun t => if t.1 = t₀ then !(p t) else p t
      let A := {D : Word | ∀ t : S, walshField E D t.1 = p t}
      let B := {D : Word | ∀ t : S, walshField E D t.1 = p_opp t}
      let C := {D : Word | ∀ t : S', walshField E D t.1 = p' t}
      have hA_meas : MeasurableSet A := measurableSet_pattern E S p
      have hB_meas : MeasurableSet B := measurableSet_pattern E S p_opp
      have hAB_disj : Disjoint A B := by
        rw [Set.disjoint_left]
        intro D hDA hDB
        have h1 := hDA ⟨t₀, ht₀⟩
        have h2 := hDB ⟨t₀, ht₀⟩
        simp only [p_opp, ↓reduceIte] at h2
        rw [h1] at h2
        cases p ⟨t₀, ht₀⟩ <;> simp at h2
      have hAB_union : A ∪ B = C := by
        ext D
        simp only [Set.mem_union, Set.mem_setOf_eq, A, B, C, p_opp, p']
        constructor
        · rintro (hA | hB) ⟨t, ht⟩
          · exact hA ⟨t, Finset.mem_of_mem_erase ht⟩
          · have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
            have := hB ⟨t, Finset.mem_of_mem_erase ht⟩
            simpa [hne] using this
        · intro hC
          by_cases hval : walshField E D t₀ = p ⟨t₀, ht₀⟩
          · left
            rintro ⟨t, ht⟩
            by_cases hteq : t = t₀
            · subst t; exact hval
            · exact hC ⟨t, Finset.mem_erase.mpr ⟨hteq, ht⟩⟩
          · right
            rintro ⟨t, ht⟩
            by_cases hteq : t = t₀
            · subst t
              simp only [↓reduceIte]
              cases h1 : walshField E D t₀ <;> cases h2 : p ⟨t₀, ht₀⟩ <;> simp_all
            · simp only [hteq, ↓reduceIte]
              exact hC ⟨t, Finset.mem_erase.mpr ⟨hteq, ht⟩⟩
      let e₀ := E.max' he
      have he₀ : e₀ ∈ E := Finset.max'_mem E he
      let k := t₀ + e₀
      have hpre_flip : flipAt k ⁻¹' B = A := by
        ext D
        simp only [Set.mem_preimage, Set.mem_setOf_eq, A, B, p_opp]
        apply forall_congr'
        rintro ⟨t, ht⟩
        by_cases hteq : t = t₀
        · subst t
          have hk : k - t₀ ∈ E := by
            have : k - t₀ = e₀ := by dsimp [k]; omega
            rw [this]; exact he₀
          rw [walshField_flipAt_not hk D]
          simp only [↓reduceIte]
          cases walshField E D t₀ <;> cases p ⟨t₀, ht⟩ <;> simp
        · have hlt : t < t₀ := lt_of_le_of_ne (Finset.le_max' S t ht) hteq
          have hk : k - t ∉ E := by
            intro hmem
            have hle : k - t ≤ e₀ := Finset.le_max' E (k - t) hmem
            dsimp [k] at hle
            omega
          rw [walshField_flipAt_eq hk D]
          simp [hteq]
      have hmeas_eq : (Walks.fair ℤ) B = (Walks.fair ℤ) A := by
        rw [← (measurePreserving_flipAt k).measure_preimage hB_meas.nullMeasurableSet, hpre_flip]
      have hC_meas : (Walks.fair ℤ) C = ((2 : ℝ≥0∞)⁻¹) ^ S'.card :=
        ih S'.card hS'_lt S' rfl p'
      have hsum : (Walks.fair ℤ) A + (Walks.fair ℤ) A = ((2 : ℝ≥0∞)⁻¹) ^ S'.card := by
        rw [← hC_meas, ← hAB_union, measure_union hAB_disj hB_meas, hmeas_eq]
      have hpow : ((2 : ℝ≥0∞)⁻¹) ^ S'.card =
          ((2 : ℝ≥0∞)⁻¹) ^ S.card + ((2 : ℝ≥0∞)⁻¹) ^ S.card := by
        have hS_eq : S.card = S'.card + 1 := by omega
        rw [hS_eq, pow_succ, ← mul_two]
        have htwo : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        rw [mul_assoc, htwo, mul_one]
      rw [hpow] at hsum
      have hmul : (2 : ℝ≥0∞) * (Walks.fair ℤ) A = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ S.card := by
        simpa [two_mul] using hsum
      have hA_eq : (Walks.fair ℤ) A = ((2 : ℝ≥0∞)⁻¹) ^ S.card :=
        (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hmul
      simpa only [A, hcard] using hA_eq

theorem walsh_law {E : Finset ℤ} (he : E.Nonempty) :
    MeasurePreserving (walshField E) (Walks.fair ℤ) (Walks.fair ℤ) := by
  refine ⟨measurable_walshField E, ?_⟩
  change Measure.map (walshField E) (Walks.fair ℤ) =
    Measure.infinitePi (fun _ : ℤ => uniformOn (Set.univ : Set Bool))
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_walshField E) (MeasurableSet.pi s.countable_toSet ht)]
  let piece : (s → Bool) → Set Word := fun p =>
    if ∀ i : s, p i ∈ t i.1 then {D : Word | ∀ i : s, walshField E D i.1 = p i} else ∅
  have hdecomp : walshField E ⁻¹' Set.pi s t = ⋃ (p : s → Bool), piece p := by
    ext D
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨fun i : s => walshField E D i.1, ?_⟩
      have hp : ∀ i : s, walshField E D i.1 ∈ t i.1 := fun i => h i.1 i.2
      dsimp only [piece]
      rw [if_pos hp]
      intro _
      rfl
    · rintro ⟨p, hD⟩ i hi
      dsimp only [piece] at hD
      by_cases hp : ∀ j : s, p j ∈ t j.1
      · rw [if_pos hp] at hD
        simp only [Set.mem_setOf_eq] at hD
        rw [hD ⟨i, hi⟩]
        exact hp ⟨i, hi⟩
      · rw [if_neg hp] at hD
        exact False.elim hD
  have hdisj : Pairwise fun (p q : s → Bool) => Disjoint (piece p) (piece q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro D hDp hDq
    dsimp only [piece] at hDp hDq
    split_ifs at hDp with hp
    · split_ifs at hDq with hq
      · simp only [Set.mem_setOf_eq] at hDp hDq
        apply hpq
        ext i
        rw [← hDp i, ← hDq i]
      · exact hDq
    · exact hDp
  have hmeas : ∀ p : s → Bool, MeasurableSet (piece p) := by
    intro p
    dsimp only [piece]
    split_ifs
    · exact measurableSet_pattern E s p
    · exact MeasurableSet.empty
  rw [hdecomp, measure_iUnion hdisj hmeas, tsum_fintype]
  have hterm : ∀ p : s → Bool,
      (Walks.fair ℤ) (piece p) = ∏ i : s, (if p i ∈ t i.1 then (2 : ℝ≥0∞)⁻¹ else 0) := by
    intro p
    dsimp only [piece]
    by_cases hp : ∀ i : s, p i ∈ t i.1
    · rw [if_pos hp, walsh_cylinder he s p]
      have hprod : (∏ i : s, (if p i ∈ t i.1 then (2 : ℝ≥0∞)⁻¹ else 0)) =
          ∏ _i : s, (2 : ℝ≥0∞)⁻¹ := by
        apply Finset.prod_congr rfl
        intro i _
        rw [if_pos (hp i)]
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    · rw [if_neg hp, measure_empty]
      have hex : ∃ i₀ : s, p i₀ ∉ t i₀.1 := not_forall.mp hp
      rcases hex with ⟨i₀, hi₀⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      rw [if_neg hi₀]
  rw [Finset.sum_congr rfl (fun p _ => hterm p)]
  have hprod_sum :
      (∑ p : s → Bool, ∏ i : s, (if p i ∈ t i.1 then (2 : ℝ≥0∞)⁻¹ else 0)) =
      ∏ i : s, ∑ b : Bool, (if b ∈ t i.1 then (2 : ℝ≥0∞)⁻¹ else 0) := by
    symm
    apply Fintype.prod_sum
  rw [hprod_sum]
  have hfactors :
      (∏ i : s, ∑ b : Bool, if b ∈ t i.1 then (2 : ℝ≥0∞)⁻¹ else 0) =
      ∏ i : s, uniformOn (Set.univ : Set Bool) (t i.1) := by
    apply Finset.prod_congr rfl
    intro i _
    exact (uniformOn_bool_sum (t i.1)).symm
  rw [hfactors]
  exact Finset.prod_coe_sort s (fun j => uniformOn (Set.univ : Set Bool) (t j))

end StationaryWords.Shift
