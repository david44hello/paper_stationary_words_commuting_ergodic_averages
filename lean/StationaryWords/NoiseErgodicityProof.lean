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

private def atTime (f : Name → ℝ) (n : ℕ) (z : Name) : ℝ :=
  f (shift^[n] z)

private lemma read_time (z : Name) (n : ℕ) (i : ℤ) :
    (shift^[n] z) i = z ((n : ℤ) + i) :=
  nameShift_iterate z n i

private lemma continuous_time {f : Name → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (atTime f n) := by
  apply hf.comp
  apply continuous_pi
  intro i
  simp only [read_time]
  exact continuous_apply _

private lemma int_cont (μ : Law) [IsProbabilityMeasure μ]
    {f : Name → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_time {μ : Law} (hμ : MeasurePreserving shift μ μ)
    {f : Name → ℝ} (hf : Measurable f) (n : ℕ) :
    (∫ z, atTime f n z ∂μ) = ∫ z, f z ∂μ := by
  have hn := hμ.iterate n
  calc
    _ = ∫ z, f z ∂(μ.map (shift^[n])) :=
      (integral_map hn.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [hn.map_eq]

private def letterKernel (r : ℝ) (a : Bool → ℝ) (b : Bool) : ℝ :=
  ∑ d : Bool, (if b = d then (1 + r) / 2 else (1 - r) / 2) * a d

private lemma letterKernel_one (r : ℝ) (b : Bool) :
    letterKernel r (fun _ => 1) b = 1 := by
  cases b <;> simp [letterKernel, Fintype.sum_bool] <;> ring

private def tensor (s : Finset ℤ) (a : ℤ → Bool → ℝ) (z : Name) : ℝ :=
  ∏ i ∈ s, a i (z i)

private lemma continuous_tensor (s : Finset ℤ) (a : ℤ → Bool → ℝ) :
    Continuous (tensor s a) := by
  unfold tensor
  apply continuous_finsetProd
  intro i _
  have ha : Continuous (a i) := continuous_of_discreteTopology
  exact ha.comp (continuous_apply i)

private lemma integral_block (μ : Law) [IsProbabilityMeasure μ]
    {l : ℕ} (F : (Fin l → Bool) → ℝ) :
    (∫ z, F (block (forward z) 1 l) ∂μ) =
      ∑ u : Fin l → Bool, patternProb μ u * F u := by
  classical
  let B : Name → Fin l → Bool := fun z => block (forward z) 1 l
  have hB : Measurable B := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply ((1 + i.val : ℕ) : ℤ)
  have hm (u : Fin l → Bool) : MeasurableSet {z | B z = u} :=
    hB (measurableSet_singleton u)
  have he (z : Name) :
      F (B z) = ∑ u : Fin l → Bool,
        ({y | B y = u} : Set Name).indicator (fun _ => F u) z := by
    simp [Set.indicator]
  change (∫ z, F (B z) ∂μ) = _
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro u _
    rw [integral_indicator (hm u), setIntegral_const]
    simp [patternProb, B, smul_eq_mul]
  · intro u _
    exact (integrable_const (F u)).indicator (hm u)

private lemma integral_block_product {ν : Law} {σ : ℝ → Law}
    [IsProbabilityMeasure ν] (hp : NoisyPatterns ν σ)
    {h : ℝ} (hh : h ∈ entropyRange) {l : ℕ}
    (a : Fin l → Bool → ℝ) :
    (∫ z, ∏ i : Fin l, a i (block (forward z) 1 l i) ∂σ h) =
      ∫ z, ∏ i : Fin l,
        letterKernel (rho h) (a i) (block (forward z) 1 l i) ∂ν := by
  classical
  haveI : IsProbabilityMeasure (σ h) := (hp h hh).1.1
  rw [integral_block (σ h) (fun u : Fin l → Bool => ∏ i, a i (u i)),
      integral_block ν (fun v : Fin l → Bool =>
        ∏ i, letterKernel (rho h) (a i) (v i))]
  simp_rw [(hp h hh).2 l, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp only [mul_assoc, ← Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  congr 1
  unfold letterKernel
  rw [Fintype.prod_sum]

private def radius (s : Finset ℤ) : ℕ :=
  ∑ i ∈ s, i.natAbs

private lemma le_radius {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    i.natAbs ≤ radius s := by
  unfold radius
  exact Finset.single_le_sum (f := fun j : ℤ => j.natAbs)
    (fun _ _ => Nat.zero_le _) hi

private def coordinate (k : ℕ) {l : ℕ} (i : Fin l) : ℤ :=
  ((1 + i.val : ℕ) : ℤ) - (k : ℤ)

private def padded (s : Finset ℤ) (k l : ℕ) (a : ℤ → Bool → ℝ)
    (i : Fin l) (b : Bool) : ℝ :=
  if coordinate k i ∈ s then a (coordinate k i) b else 1

private lemma padded_product (s : Finset ℤ) (k l : ℕ)
    (hk : k = radius s + 1) (hl : l = 2 * radius s + 1)
    (a : ℤ → Bool → ℝ) (z : Name) :
    (∏ i : Fin l, padded s k l a i (block (forward z) 1 l i)) =
      atTime (tensor s a) k z := by
  classical
  unfold padded
  rw [← Finset.prod_filter]
  unfold atTime tensor
  refine Finset.prod_bij (fun i _ => coordinate k i) ?_ ?_ ?_ ?_
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ hij
    apply Fin.ext
    unfold coordinate at hij
    omega
  · intro j hj
    have hb := le_radius hj
    let i : Fin l := ⟨(j + (k : ℤ) - 1).toNat, by omega⟩
    have he : coordinate k i = j := by
      unfold coordinate i
      dsimp
      omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    rwa [he]
  · intro i _
    rw [read_time]
    change a (coordinate k i) (z ((1 + i.val : ℕ) : ℤ)) = _
    have he : (k : ℤ) + coordinate k i = ((1 + i.val : ℕ) : ℤ) := by
      unfold coordinate
      omega
    rw [he]

private lemma integral_tensor {ν : Law} {σ : ℝ → Law}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving shift ν ν)
    (hp : NoisyPatterns ν σ) {h : ℝ} (hh : h ∈ entropyRange)
    (s : Finset ℤ) (a : ℤ → Bool → ℝ) :
    (∫ z, tensor s a z ∂σ h) =
      ∫ z, tensor s (fun i => letterKernel (rho h) (a i)) z ∂ν := by
  classical
  let k := radius s + 1
  let l := 2 * radius s + 1
  let b := fun i => letterKernel (rho h) (a i)
  have he (i : Fin l) (d : Bool) :
      letterKernel (rho h) (padded s k l a i) d = padded s k l b i d := by
    by_cases hi : coordinate k i ∈ s
    · have ha : padded s k l a i = a (coordinate k i) := by
        funext x
        simp [padded, hi]
      rw [ha]
      simp [padded, hi, b]
    · have ha : padded s k l a i = fun _ => 1 := by
        funext x
        simp [padded, hi]
      rw [ha, letterKernel_one]
      simp [padded, hi]
  have H := integral_block_product hp hh (padded s k l a)
  simp_rw [he, padded_product s k l rfl rfl] at H
  rw [integral_time (hp h hh).1.2 (continuous_tensor s a).measurable,
      integral_time hν (continuous_tensor s b).measurable] at H
  exact H

private def translatedSet (s : Finset ℤ) (n : ℕ) : Finset ℤ :=
  s.image fun i => (n : ℤ) + i

private def translatedLetters (a : ℤ → Bool → ℝ) (n : ℕ) (i : ℤ) : Bool → ℝ :=
  a (i - (n : ℤ))

private lemma tensor_translate (s : Finset ℤ) (a : ℤ → Bool → ℝ) (n : ℕ) :
    tensor (translatedSet s n) (translatedLetters a n) = atTime (tensor s a) n := by
  funext z
  unfold tensor translatedSet
  rw [Finset.prod_image]
  · simp [translatedLetters, atTime, tensor, read_time]
  · intro i _ j _ hij
    exact add_left_cancel (show (n : ℤ) + i = (n : ℤ) + j from hij)

private lemma separated_translates (s : Finset ℤ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Disjoint (translatedSet s j) (translatedSet s n) := by
  filter_upwards [eventually_ge_atTop (j + 2 * radius s + 1)] with n hn
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hy
  have hi' := le_radius hi
  have hk' := le_radius hk
  omega

private lemma tensor_union (s t : Finset ℤ) (hd : Disjoint s t)
    (a b : ℤ → Bool → ℝ) (K : (Bool → ℝ) → Bool → ℝ) :
    tensor (s ∪ t) (fun i => K (if i ∈ s then a i else b i)) =
      fun z => tensor s (fun i => K (a i)) z * tensor t (fun i => K (b i)) z := by
  classical
  funext z
  unfold tensor
  rw [Finset.prod_union hd]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [if_pos hi]
  · apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ s := fun hs => Finset.disjoint_left.mp hd hs hi
    simp only [if_neg hn]

private lemma integral_tensor_pair {μ ν : Law}
    (K : (Bool → ℝ) → Bool → ℝ)
    (ht : ∀ (s : Finset ℤ) (a : ℤ → Bool → ℝ),
      (∫ z, tensor s a z ∂μ) = ∫ z, tensor s (fun i => K (a i)) z ∂ν)
    {s t : Finset ℤ} (hd : Disjoint s t) (a b : ℤ → Bool → ℝ) :
    (∫ z, tensor s a z * tensor t b z ∂μ) =
      ∫ z, tensor s (fun i => K (a i)) z * tensor t (fun i => K (b i)) z ∂ν := by
  classical
  have H := ht (s ∪ t) (fun i => if i ∈ s then a i else b i)
  have h₁ : tensor (s ∪ t) (fun i => if i ∈ s then a i else b i) =
      fun z => tensor s a z * tensor t b z :=
    tensor_union s t hd a b id
  rw [h₁, tensor_union s t hd a b K] at H
  exact H

private lemma integral_tensor_times {μ ν : Law}
    (K : (Bool → ℝ) → Bool → ℝ)
    (ht : ∀ (s : Finset ℤ) (a : ℤ → Bool → ℝ),
      (∫ z, tensor s a z ∂μ) = ∫ z, tensor s (fun i => K (a i)) z ∂ν)
    (s : Finset ℤ) (a : ℤ → Bool → ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∫ z, atTime (tensor s a) j z * atTime (tensor s a) n z ∂μ) =
        ∫ z, atTime (tensor s (fun i => K (a i))) j z *
          atTime (tensor s (fun i => K (a i))) n z ∂ν := by
  filter_upwards [separated_translates s j] with n hd
  have H := integral_tensor_pair K ht hd (translatedLetters a j) (translatedLetters a n)
  change (∫ z, tensor (translatedSet s j) (translatedLetters a j) z *
      tensor (translatedSet s n) (translatedLetters a n) z ∂μ) =
    ∫ z, tensor (translatedSet s j) (translatedLetters (fun i => K (a i)) j) z *
      tensor (translatedSet s n) (translatedLetters (fun i => K (a i)) n) z ∂ν at H
  simp only [tensor_translate] at H
  exact H

private lemma integral_centered_mul (μ : Law) [IsProbabilityMeasure μ]
    {f g : Name → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    (∫ z, (f z - c) * (g z - c) ∂μ) =
      (∫ z, f z * g z ∂μ) - c * (∫ z, f z ∂μ) -
        c * (∫ z, g z ∂μ) + c * c := by
  have he (z : Name) :
      (f z - c) * (g z - c) = f z * g z - c * f z - c * g z + c * c := by
    ring
  simp_rw [he]
  have h₁ : Integrable (fun z => f z * g z) μ := int_cont μ (hf.mul hg)
  have h₂ : Integrable (fun z => c * f z) μ := (int_cont μ hf).const_mul c
  have h₃ : Integrable (fun z => c * g z) μ := (int_cont μ hg).const_mul c
  have h₁₂ : Integrable (fun z => f z * g z - c * f z) μ := h₁.sub h₂
  have h₁₂₃ : Integrable (fun z => f z * g z - c * f z - c * g z) μ :=
    h₁₂.sub h₃
  rw [integral_add h₁₂₃ (integrable_const (c * c)),
      integral_sub h₁₂ h₃, integral_sub h₁ h₂,
      integral_const_mul, integral_const_mul]
  simp

private def average0 (f : Name → ℝ) (n : ℕ) (z : Name) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, atTime f i z

private lemma continuous_average0 {f : Name → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (average0 f n) := by
  unfold average0
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact continuous_time hf i

private lemma average0_bound {f : Name → ℝ} {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) (n : ℕ) (z : Name) :
    ‖average0 f n z‖ ≤ C := by
  by_cases hn : n = 0
  · subst n
    simpa [average0] using (norm_nonneg (f z)).trans (hC z)
  have hn' : 0 < (n : ℝ) := by positivity
  rw [average0, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
      inv_mul_le_iff₀ hn']
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖atTime f i z‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, C := by
      apply Finset.sum_le_sum
      intro i _
      exact hC _
    _ = _ := by simp

private lemma small_correlation {ν : Law} [IsProbabilityMeasure ν]
    (hν : Ergodic shift ν) {G q : Name → ℝ}
    (hG : Continuous G) (hq : Continuous q) (hq₀ : (∫ z, q z ∂ν) = 0)
    (k : ℕ) :
    ∃ n ≥ k, (∫ z, G z * atTime q n z ∂ν) ≤ 1 := by
  let r := atTime q k
  have hr : Continuous r := continuous_time hq k
  have hr₀ : (∫ z, r z ∂ν) = 0 :=
    (integral_time hν.toMeasurePreserving hq.measurable k).trans hq₀
  have hb : ∀ᵐ z ∂ν, Tendsto (fun n => average0 r n z) atTop (𝓝 0) := by
    have H := hν.ae_tendsto_birkhoffAverage (int_cont ν hr)
    rw [hr₀] at H
    simpa only [average0, atTime, birkhoffAverage, birkhoffSum, smul_eq_mul] using H
  obtain ⟨C, hC⟩ := (isCompact_range hr.norm).bddAbove
  have hCr (z : Name) : ‖r z‖ ≤ C := hC ⟨z, rfl⟩
  have ht : Tendsto (fun n => ∫ z, G z * average0 r n z ∂ν)
      atTop (𝓝 (∫ _z : Name, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖G z‖ * C)
      ?_ ?_ ?_ ?_
    · intro n
      exact (hG.mul (continuous_average0 hr n)).aestronglyMeasurable
    · exact (int_cont ν hG.norm).mul_const C
    · intro n
      exact Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (average0_bound hCr n z) (norm_nonneg _)
    · filter_upwards [hb] with z hz
      simpa using (tendsto_const_nhds (x := G z)).mul hz
  rw [integral_zero] at ht
  by_contra! h
  obtain ⟨N, hN, hlt⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  change (∫ z, G z * average0 r N z ∂ν) < 1 at hlt
  have he (z : Name) :
      G z * average0 r N z =
        (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, G z * atTime r i z := by
    unfold average0
    rw [← Finset.mul_sum]
    ring
  simp_rw [he] at hlt
  rw [integral_const_mul, integral_finsetSum] at hlt
  · have hN' : 0 < (N : ℝ) := by positivity
    have hsum : (N : ℝ) ≤
        ∑ i ∈ Finset.range N, ∫ z, G z * atTime r i z ∂ν := by
      calc
        _ = ∑ _i ∈ Finset.range N, (1 : ℝ) := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          have he' : atTime r i = atTime q (k + i) := by
            funext z
            simp only [atTime, r, Function.iterate_add_apply]
          rw [he']
          exact (h (k + i) (by omega)).le
    have hle :
        1 ≤ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, ∫ z, G z * atTime r i z ∂ν := by
      rw [le_inv_mul_iff₀ hN']
      simpa using hsum
    exact (not_lt_of_ge hle) hlt
  · intro i _
    exact int_cont ν (hG.mul (continuous_time hr i))

private def moment (μ : Law) (E : Set Name) (f : Name → ℝ) : ℝ :=
  ∫ z, E.indicator f z ∂μ

private lemma moment_add (μ : Law) [IsProbabilityMeasure μ]
    {E : Set Name} (hE : MeasurableSet E) {f g : Name → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    moment μ E (fun z => f z + g z) = moment μ E f + moment μ E g := by
  have he : E.indicator (fun z => f z + g z) =
      fun z => E.indicator f z + E.indicator g z := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  unfold moment
  rw [he, integral_add ((int_cont μ hf).indicator hE) ((int_cont μ hg).indicator hE)]

private lemma moment_time {μ : Law} (hμ : MeasurePreserving shift μ μ)
    {E : Set Name} (hE : MeasurableSet E) (hi : shift ⁻¹' E =ᵐ[μ] E)
    {f : Name → ℝ} (hf : Continuous f) (n : ℕ) :
    moment μ E (atTime f n) = moment μ E f := by
  have hi' (m : ℕ) : ∀ᵐ z ∂μ, (shift^[m] z ∈ E) = (z ∈ E) := by
    induction m with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ m ih =>
      filter_upwards [ih, (hμ.iterate m).quasiMeasurePreserving.ae hi] with z hz hz'
      rw [Function.iterate_succ_apply']
      exact Eq.trans (propext hz') hz
  have he : E.indicator (atTime f n) =ᵐ[μ] atTime (E.indicator f) n := by
    filter_upwards [hi' n] with z hz
    by_cases h : z ∈ E
    · have h' : shift^[n] z ∈ E := Eq.mpr hz h
      simp only [atTime, Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : shift^[n] z ∉ E := fun hx => h (Eq.mp hz hx)
      simp only [atTime, Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  unfold moment
  exact (integral_congr_ae he).trans (integral_time hμ (hf.measurable.indicator hE) n)

private lemma moment_sq_le (μ : Law) [IsProbabilityMeasure μ]
    {E : Set Name} (hE : MeasurableSet E)
    {f : Name → ℝ} (hf : Continuous f) :
    (moment μ E f) ^ 2 ≤ ∫ z, (f z) ^ 2 ∂μ := by
  let c := moment μ E f
  have hi := ((int_cont μ hf).indicator hE).const_mul (2 * c)
  have hle : (∫ z, 2 * c * E.indicator f z - c ^ 2 ∂μ) ≤
      ∫ z, (f z) ^ 2 ∂μ := by
    apply integral_mono (hi.sub (integrable_const _)) (int_cont μ (hf.pow 2))
    intro z
    change 2 * c * E.indicator f z - c ^ 2 ≤ (f z) ^ 2
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      nlinarith [sq_nonneg (f z - c)]
    · rw [Set.indicator_of_notMem hz]
      nlinarith [sq_nonneg c, sq_nonneg (f z)]
  rw [integral_sub hi (integrable_const _), integral_const_mul] at hle
  have hc : (∫ z, E.indicator f z ∂μ) = c := rfl
  rw [hc] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  change c ^ 2 ≤ _
  linarith

private lemma square_add_integral (μ : Law) [IsProbabilityMeasure μ]
    {f g : Name → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ z, (f z + g z) ^ 2 ∂μ) =
      (∫ z, (f z) ^ 2 ∂μ) + 2 * (∫ z, f z * g z ∂μ) +
        (∫ z, (g z) ^ 2 ∂μ) := by
  have he (z : Name) :
      (f z + g z) ^ 2 = (f z) ^ 2 + 2 * (f z * g z) + (g z) ^ 2 := by ring
  simp_rw [he]
  have h₁ : Integrable (fun z => (f z) ^ 2) μ := int_cont μ (hf.pow 2)
  have h₂ : Integrable (fun z => 2 * (f z * g z)) μ :=
    (int_cont μ (hf.mul hg)).const_mul 2
  have h₃ : Integrable (fun z => (g z) ^ 2) μ := int_cont μ (hg.pow 2)
  have h₁₂ : Integrable (fun z => (f z) ^ 2 + 2 * (f z * g z)) μ :=
    h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul]

private def paired (μ ν : Law) (p q F G : Name → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (∫ z, F z * atTime p n z ∂μ) =
    ∫ z, G z * atTime q n z ∂ν

private lemma paired_add {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p q F G F' G' : Name → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hF : Continuous F) (hG : Continuous G)
    (hF' : Continuous F') (hG' : Continuous G')
    (h₁ : paired μ ν p q F G) (h₂ : paired μ ν p q F' G') :
    paired μ ν p q (fun z => F z + F' z) (fun z => G z + G' z) := by
  unfold paired at *
  filter_upwards [h₁, h₂] with n hn hn'
  simp only [add_mul]
  have h₃ : Integrable (fun z => F z * atTime p n z) μ :=
    int_cont μ (hF.mul (continuous_time hp n))
  have h₄ : Integrable (fun z => F' z * atTime p n z) μ :=
    int_cont μ (hF'.mul (continuous_time hp n))
  have h₅ : Integrable (fun z => G z * atTime q n z) ν :=
    int_cont ν (hG.mul (continuous_time hq n))
  have h₆ : Integrable (fun z => G' z * atTime q n z) ν :=
    int_cont ν (hG'.mul (continuous_time hq n))
  rw [integral_add h₃ h₄, integral_add h₅ h₆, hn, hn']

private lemma build_sums {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving shift μ μ) (hν : Ergodic shift ν)
    {p q : Name → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hq₀ : (∫ z, q z ∂ν) = 0)
    (ht : ∀ j, paired μ ν p q (atTime p j) (atTime q j))
    {E : Set Name} (hE : MeasurableSet E) (hi : shift ⁻¹' E =ᵐ[μ] E)
    (m : ℕ) :
    ∃ F G : Name → ℝ, Continuous F ∧ Continuous G ∧ paired μ ν p q F G ∧
      moment μ E F = (m : ℝ) * moment μ E p ∧
      (∫ z, (F z) ^ 2 ∂μ) ≤ (m : ℝ) * ((∫ z, (p z) ^ 2 ∂μ) + 2) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const, ?_, ?_, ?_⟩
    · unfold paired
      simp
    · simp [moment]
    · simp
  | succ m ih =>
    obtain ⟨F, G, hF, hG, hpair, hm, hb⟩ := ih
    obtain ⟨k, hk⟩ := eventually_atTop.1 hpair
    obtain ⟨n, hn, hs⟩ := small_correlation hν hG hq hq₀ k
    have hcross : (∫ z, F z * atTime p n z ∂μ) ≤ 1 := by
      rw [hk n hn]
      exact hs
    have hpn := continuous_time hp n
    have hqn := continuous_time hq n
    refine ⟨fun z => F z + atTime p n z, fun z => G z + atTime q n z,
      hF.add hpn, hG.add hqn, paired_add hp hq hF hG hpn hqn hpair (ht n), ?_, ?_⟩
    · rw [moment_add μ hE hF hpn, hm, moment_time hμ hE hi hp]
      push_cast
      ring
    · rw [square_add_integral μ hF hpn]
      have he : (∫ z, (atTime p n z) ^ 2 ∂μ) = ∫ z, (p z) ^ 2 ∂μ :=
        integral_time hμ (hp.pow 2).measurable n
      rw [he]
      push_cast
      linarith

private lemma moment_zero_of_paired {μ ν : Law}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving shift μ μ) (hν : Ergodic shift ν)
    {p q : Name → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hq₀ : (∫ z, q z ∂ν) = 0)
    (ht : ∀ j, paired μ ν p q (atTime p j) (atTime q j))
    {E : Set Name} (hE : MeasurableSet E) (hi : shift ⁻¹' E =ᵐ[μ] E) :
    moment μ E p = 0 := by
  by_contra hc
  have hc' : 0 < (moment μ E p) ^ 2 := sq_pos_of_ne_zero hc
  let D := (∫ z, (p z) ^ 2 ∂μ) + 2
  obtain ⟨m, hm⟩ := exists_nat_gt (D / (moment μ E p) ^ 2)
  have hm' : D < ((m + 1 : ℕ) : ℝ) * (moment μ E p) ^ 2 := by
    apply (div_lt_iff₀ hc').mp
    push_cast
    linarith
  obtain ⟨F, G, hF, _, _, he, hb⟩ :=
    build_sums hμ hν hp hq hq₀ ht hE hi (m + 1)
  have hle := (moment_sq_le μ hE hF).trans hb
  rw [he, mul_pow] at hle
  have hpos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlt := mul_lt_mul_of_pos_left hm' hpos
  change ((m + 1 : ℕ) : ℝ) ^ 2 * (moment μ E p) ^ 2 ≤
    ((m + 1 : ℕ) : ℝ) * D at hle
  nlinarith only [hlt, hle]

private lemma moment_of_correlations {μ ν : Law}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving shift μ μ) (hν : Ergodic shift ν)
    {f g : Name → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : (∫ z, f z ∂μ) = ∫ z, g z ∂ν)
    (hc : ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      (∫ z, atTime f j z * atTime f n z ∂μ) =
        ∫ z, atTime g j z * atTime g n z ∂ν)
    {E : Set Name} (hE : MeasurableSet E) (hi : shift ⁻¹' E =ᵐ[μ] E) :
    moment μ E f = μ.real E * (∫ z, f z ∂μ) := by
  let c := ∫ z, f z ∂μ
  let p := fun z => f z - c
  let q := fun z => g z - c
  have hp : Continuous p := hf.sub continuous_const
  have hq : Continuous q := hg.sub continuous_const
  have hq₀ : (∫ z, q z ∂ν) = 0 := by
    unfold q
    rw [integral_sub (int_cont ν hg) (integrable_const _)]
    simp [c, he]
  have ht (j : ℕ) : paired μ ν p q (atTime p j) (atTime q j) := by
    unfold paired
    filter_upwards [hc j] with n hn
    change (∫ z, (atTime f j z - c) * (atTime f n z - c) ∂μ) =
      ∫ z, (atTime g j z - c) * (atTime g n z - c) ∂ν
    rw [integral_centered_mul μ (continuous_time hf j) (continuous_time hf n),
        integral_centered_mul ν (continuous_time hg j) (continuous_time hg n),
        hn, integral_time hμ hf.measurable, integral_time hμ hf.measurable,
        integral_time hν.toMeasurePreserving hg.measurable,
        integral_time hν.toMeasurePreserving hg.measurable, he]
  have hz := moment_zero_of_paired hμ hν hp hq hq₀ ht hE hi
  have he' : E.indicator p =
      fun z => E.indicator f z - E.indicator (fun _ => c) z := by
    funext z
    by_cases hz' : z ∈ E <;> simp [hz', p]
  have hconst : (∫ z, E.indicator (fun _ => c) z ∂μ) = μ.real E * c := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul]
  unfold moment at hz ⊢
  rw [he', integral_sub ((int_cont μ hf).indicator hE)
    ((integrable_const c).indicator hE), hconst] at hz
  exact sub_eq_zero.mp hz

private def cylinder (s : Finset ℤ) (U : ℤ → Set Bool) : Set Name :=
  {z | ∀ i ∈ s, z i ∈ U i}

private def cylinders : Set (Set Name) :=
  {A | ∃ (s : Finset ℤ) (U : ℤ → Set Bool), cylinder s U = A}

private lemma measurable_cylinder (s : Finset ℤ) (U : ℤ → Set Bool) :
    MeasurableSet (cylinder s U) := by
  have he : cylinder s U = ⋂ i ∈ s, {z : Name | z i ∈ U i} := by
    ext z
    simp [cylinder]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  exact (measurable_pi_apply i) (Set.to_countable (U i)).measurableSet

private lemma cylinders_generate :
    (inferInstance : MeasurableSpace Name) = MeasurableSpace.generateFrom cylinders := by
  apply le_antisymm
  · change (⨆ i : ℤ, MeasurableSpace.comap (fun z : Name => z i)
      (inferInstance : MeasurableSpace Bool)) ≤ _
    apply iSup_le
    intro i
    intro A hA
    obtain ⟨V, _, rfl⟩ := hA
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{i}, fun _ => V, ?_⟩
    ext z
    simp [cylinder]
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨s, U, rfl⟩
    exact measurable_cylinder s U

private lemma cylinders_pi : IsPiSystem cylinders := by
  classical
  rintro A ⟨s, U, rfl⟩ B ⟨t, V, rfl⟩ _
  let W : ℤ → Set Bool := fun i =>
    (if i ∈ s then U i else Set.univ) ∩ (if i ∈ t then V i else Set.univ)
  refine ⟨s ∪ t, W, ?_⟩
  ext z
  change (∀ i ∈ s ∪ t, z i ∈ W i) ↔
    (∀ i ∈ s, z i ∈ U i) ∧ (∀ i ∈ t, z i ∈ V i)
  constructor
  · intro H
    constructor
    · intro i hi
      have h := (H i (Finset.mem_union_left _ hi)).1
      simpa [hi] using h
    · intro i hi
      have h := (H i (Finset.mem_union_right _ hi)).2
      simpa [hi] using h
  · rintro ⟨hU, hV⟩ i _
    constructor
    · by_cases hi : i ∈ s
      · simpa [hi] using hU i hi
      · simp [hi]
    · by_cases hi : i ∈ t
      · simpa [hi] using hV i hi
      · simp [hi]

private def cylinderLetters (U : ℤ → Set Bool) (i : ℤ) (b : Bool) : ℝ :=
  (U i).indicator (fun _ => 1) b

private lemma tensor_cylinder (s : Finset ℤ) (U : ℤ → Set Bool) :
    tensor s (cylinderLetters U) = (cylinder s U).indicator (fun _ => 1) := by
  classical
  funext z
  by_cases hz : z ∈ cylinder s U
  · rw [Set.indicator_of_mem hz]
    unfold tensor
    apply Finset.prod_eq_one
    intro i hi
    exact Set.indicator_of_mem (hz i hi) _
  · rw [Set.indicator_of_notMem hz]
    change ¬ (∀ i ∈ s, z i ∈ U i) at hz
    push_neg at hz
    obtain ⟨i, hi, hzi⟩ := hz
    unfold tensor
    apply Finset.prod_eq_zero hi
    exact Set.indicator_of_notMem hzi _

private lemma cylinder_independence {μ ν : Law}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving shift μ μ) (hν : Ergodic shift ν)
    (K : (Bool → ℝ) → Bool → ℝ)
    (ht : ∀ (s : Finset ℤ) (a : ℤ → Bool → ℝ),
      (∫ z, tensor s a z ∂μ) = ∫ z, tensor s (fun i => K (a i)) z ∂ν)
    {E : Set Name} (hE : MeasurableSet E) (hi : shift ⁻¹' E =ᵐ[μ] E)
    {A : Set Name} (hA : A ∈ cylinders) :
    μ (A ∩ E) = μ E * μ A := by
  obtain ⟨s, U, rfl⟩ := hA
  let a := cylinderLetters U
  have H := moment_of_correlations hμ hν
    (continuous_tensor s a) (continuous_tensor s (fun i => K (a i)))
    (ht s a) (integral_tensor_times K ht s a) hE hi
  have hA := measurable_cylinder s U
  have he : tensor s a = (cylinder s U).indicator (fun _ => 1) :=
    tensor_cylinder s U
  have he' : E.indicator ((cylinder s U).indicator (fun _ => (1 : ℝ))) =
      (cylinder s U ∩ E).indicator (fun _ => 1) := by
    funext z
    by_cases hc : z ∈ cylinder s U ∩ E
    · rw [Set.indicator_of_mem hc.2, Set.indicator_of_mem hc.1,
        Set.indicator_of_mem hc]
    · rw [Set.indicator_of_notMem hc]
      by_cases hz : z ∈ E
      · have ha : z ∉ cylinder s U := fun h => hc ⟨h, hz⟩
        rw [Set.indicator_of_mem hz, Set.indicator_of_notMem ha]
      · rw [Set.indicator_of_notMem hz]
  unfold moment at H
  rw [he, he', integral_indicator (hA.inter hE), integral_indicator hA,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at H
  change (μ (cylinder s U ∩ E)).toReal =
    (μ E).toReal * (μ (cylinder s U)).toReal at H
  rw [← ENNReal.toReal_mul] at H
  have H' := congrArg ENNReal.ofReal H
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at H'
  exact H'

private lemma invariant_zero_one {μ : Law} [IsProbabilityMeasure μ]
    {E : Set Name} (hE : MeasurableSet E)
    (hind : ∀ A ∈ cylinders, μ (A ∩ E) = μ E * μ A) :
    μ E = 0 ∨ μ Eᶜ = 0 := by
  haveI : IsFiniteMeasure (μ E • μ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact measure_lt_top _ _
  have hu : μ.restrict E Set.univ = (μ E • μ) Set.univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have he : μ.restrict E = μ E • μ := by
    apply Measure.ext
    intro A hm
    induction A, hm using MeasurableSpace.induction_on_inter
        cylinders_generate cylinders_pi with
    | empty => simp
    | basic A hA =>
      have hm : MeasurableSet A := by
        obtain ⟨s, U, rfl⟩ := hA
        exact measurable_cylinder s U
      rw [Measure.restrict_apply hm, Measure.smul_apply, smul_eq_mul, hind A hA]
    | compl A hA ih =>
      rw [measure_compl hA (measure_ne_top _ _),
          measure_compl hA (measure_ne_top _ _), hu, ih]
    | iUnion f hd hf ih =>
      first
      | rw [measure_iUnion hd hf, measure_iUnion hd hf]
        exact tsum_congr ih
      | rw [measure_iUnion hf hd, measure_iUnion hf hd]
        exact tsum_congr ih
  have hz := congrArg (fun m : Law => m Eᶜ) he
  change μ.restrict E Eᶜ = (μ E • μ) Eᶜ at hz
  rw [Measure.restrict_apply hE.compl, Set.compl_inter_self, measure_empty,
      Measure.smul_apply, smul_eq_mul] at hz
  exact mul_eq_zero.mp hz.symm

theorem proveNoiseErgodicity : targetNoiseErgodicity := by
  intro ν σ hprob hν hp h hh
  letI : IsProbabilityMeasure ν := hprob
  have hs := (hp h hh).1
  letI : IsProbabilityMeasure (σ h) := hs.1
  refine ⟨hs.1, Ergodic.of_preimage_eq hs.2 ?_⟩
  intro E hE hi
  have ht : ∀ (s : Finset ℤ) (a : ℤ → Bool → ℝ),
      (∫ z, tensor s a z ∂σ h) =
        ∫ z, tensor s (fun i => letterKernel (rho h) (a i)) z ∂ν :=
    integral_tensor hν.toMeasurePreserving hp hh
  have hi₀ : shift ⁻¹' E =ᵐ[σ h] E := by
    simp [hi]
  have hz : (σ h) E = 0 ∨ (σ h) Eᶜ = 0 := by
    apply invariant_zero_one hE
    intro A hA
    exact cylinder_independence hs.2 hν (letterKernel (rho h)) ht hE hi₀ hA
  apply eventuallyEmptyOrUniv_iff.2
  rcases hz with hz | hz
  · right
    rw [ae_iff]
    simpa using hz
  · left
    exact ae_iff.mpr hz

end StationaryWords.Walks.DistanceProof
