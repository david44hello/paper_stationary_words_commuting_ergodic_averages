-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
public import StationaryWords.WeightDistance
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.DistanceProof
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
open ProbabilityTheory

private def bitsLaw (m : Measure Bool) [IsProbabilityMeasure m] : Law :=
  Measure.infinitePi (fun _ : ℤ => m)

private instance bitsLaw_probability (m : Measure Bool) [IsProbabilityMeasure m] :
    IsProbabilityMeasure (bitsLaw m) := by
  unfold bitsLaw
  infer_instance

private def noiseBox (s : Finset ℤ) (t : ℤ → Set Bool) : Set Name :=
  (s : Set ℤ).pi t

private def noiseBoxes : Set (Set Name) :=
  {E | ∃ (s : Finset ℤ) (t : ℤ → Set Bool), E = noiseBox s t}

private lemma measurable_noiseBox (s : Finset ℤ) (t : ℤ → Set Bool) :
    MeasurableSet (noiseBox s t) := by
  unfold noiseBox
  exact MeasurableSet.pi s.countable_toSet
    (fun i _ => (Set.toFinite (t i)).measurableSet)

private lemma noiseBoxes_generate :
    (inferInstance : MeasurableSpace Name) =
      MeasurableSpace.generateFrom noiseBoxes := by
  apply le_antisymm
  · change (⨆ i : ℤ, MeasurableSpace.comap (fun x : Name => x i)
        (inferInstance : MeasurableSpace Bool)) ≤ _
    apply iSup_le
    intro i E hE
    obtain ⟨t, _, rfl⟩ := hE
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{i}, fun _ => t, ?_⟩
    ext x
    change x i ∈ t ↔ ∀ j ∈ ({i} : Finset ℤ), x j ∈ t
    simp
  · apply MeasurableSpace.generateFrom_le
    rintro E ⟨s, t, rfl⟩
    exact measurable_noiseBox s t

private lemma noiseBoxes_pi : IsPiSystem noiseBoxes := by
  classical
  rintro _ ⟨s, t, rfl⟩ _ ⟨r, p, rfl⟩ _
  refine ⟨s ∪ r, fun i =>
    (if i ∈ s then t i else univ) ∩ (if i ∈ r then p i else univ), ?_⟩
  ext x
  change ((∀ i ∈ s, x i ∈ t i) ∧ (∀ i ∈ r, x i ∈ p i)) ↔
    ∀ i ∈ s ∪ r, x i ∈
      ((if i ∈ s then t i else univ) ∩ (if i ∈ r then p i else univ))
  constructor
  · rintro ⟨hs, hr⟩ i _
    constructor
    · by_cases hi : i ∈ s
      · simpa only [if_pos hi] using hs i hi
      · simp [hi]
    · by_cases hi : i ∈ r
      · simpa only [if_pos hi] using hr i hi
      · simp [hi]
  · intro h
    constructor
    · intro i hi
      have hx := (h i (Finset.mem_union.mpr (Or.inl hi))).1
      simpa only [if_pos hi] using hx
    · intro i hi
      have hx := (h i (Finset.mem_union.mpr (Or.inr hi))).2
      simpa only [if_pos hi] using hx

private lemma law_ext_noiseBox {μ ν : Law} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ (s : Finset ℤ) (t : ℤ → Set Bool), μ (noiseBox s t) = ν (noiseBox s t)) :
    μ = ν := by
  apply Measure.ext
  intro E hE
  induction E, hE using MeasurableSpace.induction_on_inter
      noiseBoxes_generate noiseBoxes_pi with
  | empty => simp
  | basic E hE =>
    obtain ⟨s, t, rfl⟩ := hE
    exact h s t
  | compl E hE ih =>
    rw [measure_compl hE (measure_ne_top μ E),
      measure_compl hE (measure_ne_top ν E), ih]
    simp
  | iUnion f hd hm ih =>
    first
    | rw [measure_iUnion hd hm, measure_iUnion hd hm]
      exact tsum_congr ih
    | rw [measure_iUnion hm hd, measure_iUnion hm hd]
      exact tsum_congr ih

private lemma bitsLaw_coordinates (m : Measure Bool) [IsProbabilityMeasure m]
    {ι : Type} (s : Finset ι) (f : ι → ℤ) (hf : Function.Injective f)
    (a : ι → Set Bool) :
    bitsLaw m {x : Name | ∀ i ∈ s, x (f i) ∈ a i} =
      ∏ i ∈ s, m (a i) := by
  classical
  let t : ℤ → Set Bool := fun j => {b | ∃ i, f i = j ∧ b ∈ a i}
  have ht (i : ι) : t (f i) = a i := by
    ext b
    simp [t, hf.eq_iff]
  have he : {x : Name | ∀ i ∈ s, x (f i) ∈ a i} =
      noiseBox (s.image f) t := by
    ext x
    change (∀ i ∈ s, x (f i) ∈ a i) ↔ ∀ j ∈ s.image f, x j ∈ t j
    constructor
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [ht]
      exact h i hi
    · intro h i hi
      have hx := h (f i) (Finset.mem_image_of_mem f hi)
      rwa [ht] at hx
  rw [he]
  calc
    bitsLaw m (noiseBox (s.image f) t) =
        ∏ j ∈ s.image f, m (t j) := by
      unfold bitsLaw noiseBox
      apply Measure.infinitePi_pi
      all_goals
        intros
        exact (Set.toFinite _).measurableSet
    _ = ∏ i ∈ s, m (a i) := by
      rw [Finset.prod_image hf.injOn]
      simp only [ht]

private lemma measurable_noiseShift : Measurable (shift (A := Bool)) := by
  exact Measurable.of_eval fun i => measurable_pi_apply (1 + i)

private lemma bitsLaw_stationary (m : Measure Bool) [IsProbabilityMeasure m] :
    Stationary (bitsLaw m) := by
  refine ⟨inferInstance, measurable_noiseShift, ?_⟩
  letI : IsProbabilityMeasure ((bitsLaw m).map shift) := by
    constructor
    rw [Measure.map_apply measurable_noiseShift MeasurableSet.univ]
    simp
  apply law_ext_noiseBox
  intro s t
  rw [Measure.map_apply measurable_noiseShift (measurable_noiseBox s t)]
  have hf : Function.Injective (fun i : ℤ => 1 + i) := by
    intro i j hij
    change 1 + i = 1 + j at hij
    exact add_left_cancel hij
  exact (bitsLaw_coordinates m s (fun i : ℤ => 1 + i) hf t).trans
    (bitsLaw_coordinates m s id Function.injective_id t).symm

private def bitProduct (a b : Bool) : Bool :=
  if a then b else !b

private def productName (x : Name × Name) : Name :=
  fun i => bitProduct (x.1 i) (x.2 i)

private lemma measurable_productName : Measurable productName := by
  apply Measurable.of_eval
  intro i
  have h₁ : Measurable (fun x : Name × Name => x.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h₂ : Measurable (fun x : Name × Name => x.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have h : Measurable (fun b : Bool × Bool => bitProduct b.1 b.2) := by
    apply measurable_of_countable
  exact h.comp (h₁.prodMk h₂)

private lemma productName_stationary {ν τ : Law} (hν : Stationary ν)
    (hτ : Stationary τ) : Stationary ((ν.prod τ).map productName) := by
  letI : IsProbabilityMeasure ν := hν.1
  letI : IsProbabilityMeasure τ := hτ.1
  have hp : MeasurePreserving
      (Prod.map (shift (A := Bool)) (shift (A := Bool))) (ν.prod τ) (ν.prod τ) := by
    first
    | exact hν.2.prod hτ.2
    | exact hν.2.prodMap hτ.2
  have hc : (shift (A := Bool)) ∘ productName =
      productName ∘ Prod.map (shift (A := Bool)) (shift (A := Bool)) := by
    rfl
  refine ⟨?_, measurable_noiseShift, ?_⟩
  · constructor
    rw [Measure.map_apply measurable_productName MeasurableSet.univ]
    simp
  · rw [Measure.map_map measurable_noiseShift measurable_productName, hc,
      ← Measure.map_map measurable_productName hp.measurable, hp.map_eq]

private def patternEvent {l : ℕ} (u : Fin l → Bool) : Set Name :=
  {x | block (forward x) 1 l = u}

private lemma measurable_patternEvent {l : ℕ} (u : Fin l → Bool) :
    MeasurableSet (patternEvent u) := by
  have hm : Measurable (fun x : Name => block (forward x) 1 l) := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply ((1 + i.val : ℕ) : ℤ)
  exact hm (measurableSet_singleton u)

private lemma patternEvent_disjoint {l : ℕ} {v w : Fin l → Bool} (h : v ≠ w) :
    Disjoint (patternEvent v) (patternEvent w) := by
  apply Set.disjoint_left.mpr
  intro x hv hw
  change block (forward x) 1 l = v at hv
  change block (forward x) 1 l = w at hw
  exact h (hv.symm.trans hw)

private lemma real_measure_finite_union {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {ι : Type} [Fintype ι]
    (E : ι → Set α) (hm : ∀ i, MeasurableSet (E i))
    (hd : Pairwise fun i j => Disjoint (E i) (E j)) :
    μ.real (⋃ i, E i) = ∑ i, μ.real (E i) := by
  change (μ (⋃ i, E i)).toReal = ∑ i, (μ (E i)).toReal
  rw [measure_iUnion hd hm, tsum_fintype,
    ENNReal.toReal_sum (fun i _ => measure_ne_top μ (E i))]

private lemma sum_patternProb (ν : Law) [IsProbabilityMeasure ν] (l : ℕ) :
    ∑ v : Fin l → Bool, patternProb ν v = 1 := by
  have hu : (⋃ v : Fin l → Bool, patternEvent v) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨block (forward x) 1 l, rfl⟩
  have hd : Pairwise fun v w : Fin l → Bool =>
      Disjoint (patternEvent v) (patternEvent w) := by
    intro v w hvw
    exact patternEvent_disjoint hvw
  change (∑ v : Fin l → Bool, ν.real (patternEvent v)) = 1
  rw [← real_measure_finite_union ν (fun v : Fin l → Bool => patternEvent v)
    (fun v => measurable_patternEvent v) hd, hu]
  simp [Measure.real]

private lemma bitsLaw_pattern (m : Measure Bool) [IsProbabilityMeasure m]
    {l : ℕ} (u : Fin l → Bool) :
    patternProb (bitsLaw m) u = ∏ i : Fin l, m.real {u i} := by
  let f : Fin l → ℤ := fun i => ((1 + i.val : ℕ) : ℤ)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    dsimp [f] at hij
    omega
  have he : patternEvent u =
      {x : Name | ∀ i ∈ (Finset.univ : Finset (Fin l)),
        x (f i) ∈ ({u i} : Set Bool)} := by
    ext x
    change ((fun i : Fin l => x (f i)) = u) ↔
      ∀ i ∈ (Finset.univ : Finset (Fin l)), x (f i) ∈ ({u i} : Set Bool)
    simp [funext_iff]
  change ((bitsLaw m) (patternEvent u)).toReal =
    ∏ i : Fin l, (m {u i}).toReal
  rw [he, bitsLaw_coordinates m Finset.univ f hf (fun i => {u i}),
    ENNReal.toReal_prod]

private def requiredBits {l : ℕ} (v u : Fin l → Bool) : Fin l → Bool :=
  fun i => if v i = u i then true else false

private lemma bitProduct_iff (a b c : Bool) :
    bitProduct a b = c ↔ b = (if a = c then true else false) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma productName_mem_patternEvent {l : ℕ} (u : Fin l → Bool)
    (x : Name × Name) :
    productName x ∈ patternEvent u ↔
      x.2 ∈ patternEvent (requiredBits (block (forward x.1) 1 l) u) := by
  change block (forward (productName x)) 1 l = u ↔
    block (forward x.2) 1 l = requiredBits (block (forward x.1) 1 l) u
  simp only [funext_iff]
  apply forall_congr'
  intro i
  exact bitProduct_iff (x.1 ((1 + i.val : ℕ) : ℤ))
    (x.2 ((1 + i.val : ℕ) : ℤ)) (u i)

private lemma productName_pattern (ν τ : Law) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] {l : ℕ} (u : Fin l → Bool) :
    patternProb ((ν.prod τ).map productName) u =
      ∑ v : Fin l → Bool, patternProb ν v * patternProb τ (requiredBits v u) := by
  classical
  let E : (Fin l → Bool) → Set (Name × Name) := fun v =>
    patternEvent v ×ˢ patternEvent (requiredBits v u)
  have he : productName ⁻¹' patternEvent u = ⋃ v, E v := by
    ext x
    rw [mem_preimage, productName_mem_patternEvent, mem_iUnion]
    constructor
    · intro hx
      exact ⟨block (forward x.1) 1 l, rfl, hx⟩
    · rintro ⟨v, hv, hx⟩
      change block (forward x.1) 1 l = v at hv
      subst v
      exact hx
  have hm : ∀ v, MeasurableSet (E v) := by
    intro v
    exact (measurable_patternEvent v).prod
      (measurable_patternEvent (requiredBits v u))
  have hd : Pairwise fun v w => Disjoint (E v) (E w) := by
    intro v w hvw
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (patternEvent_disjoint hvw) hx.1 hy.1
  change (((ν.prod τ).map productName) (patternEvent u)).toReal = _
  rw [Measure.map_apply measurable_productName (measurable_patternEvent u), he]
  change (ν.prod τ).real (⋃ v, E v) = _
  rw [real_measure_finite_union (ν.prod τ) E hm hd]
  apply Finset.sum_congr rfl
  intro v _
  change ((ν.prod τ) (patternEvent v ×ˢ patternEvent (requiredBits v u))).toReal =
    (ν (patternEvent v)).toReal * (τ (patternEvent (requiredBits v u))).toReal
  rw [Measure.prod_prod, ENNReal.toReal_mul]

private def bitChance (h : ℝ) (b : Bool) : ℝ :=
  if b then (1 + rho h) / 2 else (1 - rho h) / 2

private lemma bitChance_nonneg (h : ℝ) (b : Bool) : 0 ≤ bitChance h b := by
  have hr : 0 ≤ rho h ∧ rho h ≤ 1 := by
    by_cases hh : h ∈ entropyRange
    · exact rho_mem hh
    · simp [rho, halfEntropyInverse, hh]
  unfold bitChance
  split <;> linarith [hr.1, hr.2]

private lemma bitChance_sum (h : ℝ) :
    bitChance h true + bitChance h false = 1 := by
  change (1 + rho h) / 2 + (1 - rho h) / 2 = 1
  ring

private def noiseCoin (h : ℝ) : Measure Bool :=
  ENNReal.ofReal (bitChance h true) • Measure.dirac true +
    ENNReal.ofReal (bitChance h false) • Measure.dirac false

private instance noiseCoin_probability (h : ℝ) :
    IsProbabilityMeasure (noiseCoin h) := by
  constructor
  have ht : (Measure.dirac true) (univ : Set Bool) = 1 := by simp
  have hf : (Measure.dirac false) (univ : Set Bool) = 1 := by simp
  simp only [noiseCoin, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ht, hf, mul_one]
  rw [← ENNReal.ofReal_add (bitChance_nonneg h true) (bitChance_nonneg h false),
    bitChance_sum, ENNReal.ofReal_one]

private lemma noiseCoin_singleton (h : ℝ) (b : Bool) :
    (noiseCoin h).real {b} = bitChance h b := by
  cases b <;>
    simp [Measure.real, noiseCoin, Measure.add_apply, Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply, Set.indicator,
      ENNReal.toReal_ofReal (bitChance_nonneg h true),
      ENNReal.toReal_ofReal (bitChance_nonneg h false)]

private lemma uniformBool_singleton (b : Bool) :
    (uniformOn (univ : Set Bool)).real {b} = (1 : ℝ) / 2 := by
  have hcount : (Measure.count : Measure Bool) univ = 2 := by
    have hu : (univ : Set Bool) = {true} ∪ {false} := by
      ext x
      cases x <;> simp
    rw [hu, measure_union (by simp) (measurableSet_singleton false)]
    norm_num [Measure.count_singleton]
  change ((((Measure.count (univ : Set Bool))⁻¹ •
    (Measure.count : Measure Bool).restrict univ : Measure Bool) {b}).toReal) = _
  rw [hcount, Measure.restrict_univ, Measure.smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, ENNReal.toReal_inv]
  norm_num

private lemma noiseCoin_pattern (h : ℝ) {l : ℕ} (v u : Fin l → Bool) :
    patternProb (bitsLaw (noiseCoin h)) (requiredBits v u) =
      ∏ i : Fin l, if v i = u i then (1 + rho h) / 2 else (1 - rho h) / 2 := by
  rw [bitsLaw_pattern]
  apply Finset.prod_congr rfl
  intro i _
  rw [noiseCoin_singleton]
  by_cases hi : v i = u i <;> simp [requiredBits, bitChance, hi]

private lemma fair_noise_pattern (ν : Law) [IsProbabilityMeasure ν]
    {l : ℕ} (u : Fin l → Bool) :
    patternProb (fair ℤ) u =
      ∑ v : Fin l → Bool, patternProb ν v *
        ∏ i : Fin l, if v i = u i then (1 + rho (Real.log 2)) / 2
          else (1 - rho (Real.log 2)) / 2 := by
  change patternProb (bitsLaw (uniformOn (univ : Set Bool))) u = _
  rw [bitsLaw_pattern]
  simp only [uniformBool_singleton, rho_log_two, add_zero, sub_zero, ite_self]
  rw [← Finset.sum_mul, sum_patternProb ν l, one_mul]

theorem proveNoiseLaws : targetNoiseLaws := by
  intro ν hν
  letI : IsProbabilityMeasure ν := hν.1
  let σ : ℝ → Law := fun h =>
    if h = Real.log 2 then fair ℤ
    else (ν.prod (bitsLaw (noiseCoin h))).map productName
  refine ⟨σ, ?_, by simp [σ]⟩
  intro h hh
  by_cases he : h = Real.log 2
  · subst h
    rw [show σ (Real.log 2) = fair ℤ by simp [σ]]
    refine ⟨bitsLaw_stationary (uniformOn (univ : Set Bool)), ?_⟩
    intro l u
    exact fair_noise_pattern ν u
  · rw [show σ h = (ν.prod (bitsLaw (noiseCoin h))).map productName by simp [σ, he]]
    refine ⟨productName_stationary hν (bitsLaw_stationary (noiseCoin h)), ?_⟩
    intro l u
    rw [productName_pattern]
    apply Finset.sum_congr rfl
    intro v _
    rw [noiseCoin_pattern]

end StationaryWords.Walks.DistanceProof
