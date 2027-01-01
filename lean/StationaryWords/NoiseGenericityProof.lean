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

private def ngBox {ι : Type} (k : ι → ℕ) (B : ι → Set unitInterval) : Set Draw :=
  {s | ∀ i, s (k i) ∈ B i}

private lemma ngBox_measurable {ι : Type} [Fintype ι] (k : ι → ℕ)
    (B : ι → Set unitInterval) (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet (ngBox k B) := by
  have he : ngBox k B = ⋂ i, (fun s : Draw => s (k i)) ⁻¹' B i := by
    ext s
    simp [ngBox]
  rw [he]
  exact MeasurableSet.iInter fun i => measurable_pi_apply (k i) (hB i)

open ProbabilityTheory in
private lemma ngUniforms_map {ι : Type} [Fintype ι] (k : ι → ℕ)
    (hk : Function.Injective k) :
    uniforms.map (fun s : Draw => fun i => s (k i)) =
      Measure.pi (fun _ : ι => (volume : Measure unitInterval)) := by
  classical
  let X : ℕ → Draw → unitInterval := fun n s => s n
  have hX (n : ℕ) : Measurable (X n) := measurable_pi_apply n
  have hmap (n : ℕ) : uniforms.map (X n) = (volume : Measure unitInterval) := by
    unfold uniforms
    apply Measure.infinitePi_map_eval
  have hI : iIndepFun X uniforms := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map hX).mpr ?_
    change uniforms.map (id : Draw → Draw) =
      Measure.infinitePi (fun n : ℕ => uniforms.map (X n))
    rw [Measure.map_id]
    exact congrArg (fun μ : ℕ → Measure unitInterval => Measure.infinitePi μ)
      (funext hmap).symm
  have hJ : iIndepFun (fun i => X (k i)) uniforms := by
    first
    | exact hI.precomp hk
    | exact hI.precomp k hk
    | exact hI.comp_injective hk
    | exact hI.comp_injective k hk
  have hm (i : ι) : Measurable (X (k i)) := hX (k i)
  first
  | simpa only [hmap] using hJ.map_fun_eq_pi_map hm
  | simpa only [hmap] using (iIndepFun_iff_map_fun_eq_pi_map hm).mp hJ
  | simpa only [hmap, Measure.infinitePi_eq_pi] using
      hJ.map_fun_eq_infinitePi_map hm

private lemma ngBox_prob {ι : Type} [Fintype ι] (k : ι → ℕ)
    (hk : Function.Injective k) (B : ι → Set unitInterval)
    (hB : ∀ i, MeasurableSet (B i)) :
    uniforms.real (ngBox k B) = ∏ i, (volume : Measure unitInterval).real (B i) := by
  classical
  let p : Draw → (ι → unitInterval) := fun s i => s (k i)
  have hp : Measurable p := Measurable.of_eval fun i => measurable_pi_apply (k i)
  have hmeas : MeasurableSet (Set.univ.pi B) := by
    have he : Set.univ.pi B =
        ⋂ i, (fun x : ι → unitInterval => x i) ⁻¹' B i := by
      ext x
      simp [Set.mem_pi]
    rw [he]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i (hB i)
  have he : ngBox k B = p ⁻¹' (Set.univ.pi B) := by
    ext s
    simp [ngBox, p, Set.mem_pi]
  have hmap : uniforms.map p =
      Measure.pi (fun _ : ι => (volume : Measure unitInterval)) :=
    ngUniforms_map k hk
  rw [he]
  unfold Measure.real
  rw [← Measure.map_apply hp hmeas, hmap, Measure.pi_pi, ENNReal.toReal_prod]

private lemma ngBox_pair {ι : Type} [Fintype ι] (k r : ι → ℕ)
    (hk : Function.Injective k) (hr : Function.Injective r)
    (hkr : ∀ i j, k i ≠ r j) (B D : ι → Set unitInterval)
    (hB : ∀ i, MeasurableSet (B i)) (hD : ∀ i, MeasurableSet (D i)) :
    uniforms.real (ngBox k B ∩ ngBox r D) =
      uniforms.real (ngBox k B) * uniforms.real (ngBox r D) := by
  classical
  let K : ι ⊕ ι → ℕ := Sum.elim k r
  let F : ι ⊕ ι → Set unitInterval := Sum.elim B D
  have hK : Function.Injective K := by
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (hk hij)
    · exact (hkr i j hij).elim
    · exact (hkr j i hij.symm).elim
    · exact congrArg Sum.inr (hr hij)
  have hF : ∀ i, MeasurableSet (F i) := by
    rintro (i | i)
    · exact hB i
    · exact hD i
  have he : ngBox k B ∩ ngBox r D = ngBox K F := by
    ext s
    constructor
    · rintro ⟨hs, ht⟩ (i | i)
      · exact hs i
      · exact ht i
    · intro hs
      exact ⟨fun i => hs (Sum.inl i), fun i => hs (Sum.inr i)⟩
  rw [he, ngBox_prob K hK F hF, ngBox_prob k hk B hB, ngBox_prob r hr D hD,
    Fintype.prod_sum_type]
  <;> rfl

private def ngCut (h : ℝ) (hh : h ∈ entropyRange) : unitInterval :=
  ⟨(1 + rho h) / 2, by
    obtain ⟨ha, hb⟩ := rho_mem hh
    exact ⟨by linarith, by linarith⟩⟩

private def ngGate (h : ℝ) (hh : h ∈ entropyRange) (a b : Bool) :
    Set unitInterval :=
  if a = b then Set.Iic (ngCut h hh) else (Set.Iic (ngCut h hh))ᶜ

private lemma ngGate_measurable (h : ℝ) (hh : h ∈ entropyRange) (a b : Bool) :
    MeasurableSet (ngGate h hh a b) := by
  unfold ngGate
  split
  · exact measurableSet_Iic
  · exact measurableSet_Iic.compl

private lemma ngVolume_Iic (t : unitInterval) :
    (volume : Measure unitInterval).real (Set.Iic t) = (t : ℝ) := by
  simp [Measure.real, ENNReal.toReal_ofReal t.2.1]

private lemma ngGate_prob (h : ℝ) (hh : h ∈ entropyRange) (a b : Bool) :
    (volume : Measure unitInterval).real (ngGate h hh a b) =
      if a = b then (1 + rho h) / 2 else (1 - rho h) / 2 := by
  have ht : (volume : Measure unitInterval).real (Set.Iic (ngCut h hh)) =
      (1 + rho h) / 2 := ngVolume_Iic (ngCut h hh)
  by_cases hab : a = b
  · simpa only [ngGate, if_pos hab] using ht
  · simp only [ngGate, if_neg hab]
    have hc :
        (volume : Measure unitInterval).real (Set.Iic (ngCut h hh)) +
        (volume : Measure unitInterval).real (Set.Iic (ngCut h hh))ᶜ = 1 := by
      unfold Measure.real
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl measurableSet_Iic, measure_univ, ENNReal.toReal_one]
    linarith

private def ngKernel (h : ℝ) {l : ℕ} (u v : Fin l → Bool) : ℝ :=
  ∏ i : Fin l, if v i = u i then (1 + rho h) / 2 else (1 - rho h) / 2

private def ngEvent (w : Word) (h : ℝ) (hh : h ∈ entropyRange)
    {l : ℕ} (u : Fin l → Bool) (n : ℕ) : Set Draw :=
  ngBox (fun i : Fin l => n + i.val)
    (fun i => ngGate h hh (block w n l i) (u i))

private lemma ngEvent_measurable (w : Word) (h : ℝ) (hh : h ∈ entropyRange)
    {l : ℕ} (u : Fin l → Bool) (n : ℕ) :
    MeasurableSet (ngEvent w h hh u n) := by
  exact ngBox_measurable _ _ (fun i => ngGate_measurable h hh _ _)

private lemma ngEvent_iff (w : Word) (h : ℝ) (hh : h ∈ entropyRange)
    {l : ℕ} (u : Fin l → Bool) (n : ℕ) (s : Draw) :
    s ∈ ngEvent w h hh u n ↔ block (noisy w h s) n l = u := by
  rw [funext_iff]
  change (∀ i : Fin l, s (n + i.val) ∈ ngGate h hh (w (n + i.val)) (u i)) ↔
    ∀ i : Fin l, (if w (n + i.val) then bit h s (n + i.val)
      else !(bit h s (n + i.val))) = u i
  apply forall_congr'
  intro i
  have ht : s (n + i.val) ≤ ngCut h hh ↔
      (s (n + i.val) : ℝ) ≤ (1 + rho h) / 2 := Iff.rfl
  cases w (n + i.val) <;> cases u i <;>
    by_cases he : (s (n + i.val) : ℝ) ≤ (1 + rho h) / 2 <;>
    simp [ngGate, bit, ht, he] <;>
    exact lt_of_not_ge (fun hle => he (ht.mp hle))

private lemma ngEvent_prob (w : Word) (h : ℝ) (hh : h ∈ entropyRange)
    {l : ℕ} (u : Fin l → Bool) (n : ℕ) :
    uniforms.real (ngEvent w h hh u n) = ngKernel h u (block w n l) := by
  have hk : Function.Injective (fun i : Fin l => n + i.val) := by
    intro i j hij
    exact Fin.ext (Nat.add_left_cancel hij)
  unfold ngEvent ngKernel
  rw [ngBox_prob _ hk _ (fun i => ngGate_measurable h hh _ _)]
  exact Finset.prod_congr rfl fun i _ => ngGate_prob h hh _ _

private lemma ngEvent_pair (w : Word) (h : ℝ) (hh : h ∈ entropyRange)
    {l : ℕ} (u : Fin l → Bool) (n m : ℕ)
    (hsep : n + l ≤ m ∨ m + l ≤ n) :
    uniforms.real (ngEvent w h hh u n ∩ ngEvent w h hh u m) =
      uniforms.real (ngEvent w h hh u n) * uniforms.real (ngEvent w h hh u m) := by
  have hk (a : ℕ) : Function.Injective (fun i : Fin l => a + i.val) := by
    intro i j hij
    exact Fin.ext (Nat.add_left_cancel hij)
  apply ngBox_pair _ _ (hk n) (hk m)
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    omega
  · exact fun i => ngGate_measurable h hh _ _
  · exact fun i => ngGate_measurable h hh _ _

private def ngHit (A : Set Draw) : Draw → ℝ :=
  A.indicator (fun _ => (1 : ℝ))

private def ngDev (A : Set Draw) (s : Draw) : ℝ :=
  ngHit A s - uniforms.real A

private lemma ngHit_integrable {A : Set Draw} (hA : MeasurableSet A) :
    Integrable (ngHit A) uniforms := by
  exact (integrable_const (1 : ℝ)).indicator hA

private lemma ngHit_integral {A : Set Draw} (hA : MeasurableSet A) :
    (∫ s, ngHit A s ∂uniforms) = uniforms.real A := by
  unfold ngHit
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

private lemma ngDev_measurable {A : Set Draw} (hA : MeasurableSet A) :
    Measurable (ngDev A) := by
  exact (measurable_const.indicator hA).sub measurable_const

private lemma ngDev_integrable {A : Set Draw} (hA : MeasurableSet A) :
    Integrable (ngDev A) uniforms := by
  exact (ngHit_integrable hA).sub (integrable_const _)

private lemma ngDev_integral {A : Set Draw} (hA : MeasurableSet A) :
    (∫ s, ngDev A s ∂uniforms) = 0 := by
  unfold ngDev
  rw [integral_sub (ngHit_integrable hA) (integrable_const _), ngHit_integral hA]
  simp

private lemma ngDev_abs (A : Set Draw) (s : Draw) : |ngDev A s| ≤ 1 := by
  have hp : 0 ≤ uniforms.real A := ENNReal.toReal_nonneg
  have hq : uniforms.real A ≤ 1 := by
    have hm := ENNReal.toReal_mono (measure_ne_top uniforms Set.univ)
      (measure_mono (Set.subset_univ A))
    simpa [Measure.real] using hm
  have ha : ngHit A s = 0 ∨ ngHit A s = 1 := by
    by_cases hs : s ∈ A <;> simp [ngHit, hs]
  unfold ngDev
  apply abs_le.mpr
  constructor
  · rcases ha with ha | ha <;> linarith
  · rcases ha with ha | ha <;> linarith

private lemma ngDev_orthogonal {A B : Set Draw} (hA : MeasurableSet A)
    (hB : MeasurableSet B)
    (hind : uniforms.real (A ∩ B) = uniforms.real A * uniforms.real B) :
    (∫ s, ngDev A s * ngDev B s ∂uniforms) = 0 := by
  classical
  have he : (fun s => ngDev A s * ngDev B s) =
      (fun s => (ngHit (A ∩ B) s - uniforms.real B * ngHit A s) -
        uniforms.real A * ngDev B s) := by
    funext s
    have hm : ngHit (A ∩ B) s = ngHit A s * ngHit B s := by
      by_cases ha : s ∈ A <;> by_cases hb : s ∈ B <;> simp [ngHit, ha, hb]
    rw [hm]
    unfold ngDev
    ring
  have hi₁ : Integrable (fun s => uniforms.real B * ngHit A s) uniforms :=
    (ngHit_integrable hA).const_mul (uniforms.real B)
  have hi₂ : Integrable (fun s => uniforms.real A * ngDev B s) uniforms :=
    (ngDev_integrable hB).const_mul (uniforms.real A)
  have hi₃ : Integrable
      (fun s => ngHit (A ∩ B) s - uniforms.real B * ngHit A s) uniforms :=
    (ngHit_integrable (hA.inter hB)).sub hi₁
  rw [he, integral_sub hi₃ hi₂,
    integral_sub (ngHit_integrable (hA.inter hB)) hi₁,
    integral_const_mul, integral_const_mul, ngHit_integral (hA.inter hB),
    ngHit_integral hA, ngDev_integral hB, hind]
  ring

private lemma ngSum_integral {ι : Type} (I : Finset ι) (f : ι → Draw → ℝ)
    (hf : ∀ i, Integrable (f i) uniforms) :
    Integrable (fun s => ∑ i ∈ I, f i s) uniforms ∧
      (∫ s, ∑ i ∈ I, f i s ∂uniforms) = ∑ i ∈ I, ∫ s, f i s ∂uniforms := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hf i).add ih.1, ?_⟩
    rw [integral_add (hf i) ih.1, ih.2]

private lemma ngSecondMoment (A : ℕ → Set Draw) (hA : ∀ n, MeasurableSet (A n))
    (l : ℕ) (hind : ∀ n m, n + l ≤ m ∨ m + l ≤ n →
      uniforms.real (A n ∩ A m) = uniforms.real (A n) * uniforms.real (A m))
    (N : ℕ) :
    Integrable (fun s => (mean (fun n => ngDev (A n) s) N) ^ 2) uniforms ∧
      (∫ s, (mean (fun n => ngDev (A n) s) N) ^ 2 ∂uniforms) ≤
        ((2 * l + 1 : ℕ) : ℝ) / N := by
  classical
  let I := Finset.Icc 1 N
  let g : ℕ → ℕ → Draw → ℝ := fun n m s => ngDev (A n) s * ngDev (A m) s
  have hg (n m : ℕ) (s : Draw) : |g n m s| ≤ 1 := by
    dsimp only [g]
    rw [abs_mul]
    exact (mul_le_mul (ngDev_abs (A n) s) (ngDev_abs (A m) s)
      (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hi (n m : ℕ) : Integrable (g n m) uniforms := by
    refine (integrable_const (μ := uniforms) (1 : ℝ)).mono'
      ((ngDev_measurable (hA n)).mul (ngDev_measurable (hA m))).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact hg n m s
  have hub (n m : ℕ) : (∫ s, g n m s ∂uniforms) ≤ 1 := by
    have hle := integral_mono (hi n m) (integrable_const (μ := uniforms) (1 : ℝ))
      (fun s => (le_abs_self (g n m s)).trans (hg n m s))
    simpa using hle
  have hrow (n : ℕ) :
      (∑ m ∈ I, ∫ s, g n m s ∂uniforms) ≤ ((2 * l + 1 : ℕ) : ℝ) := by
    let J := I ∩ Finset.Icc (n - l) (n + l)
    have hJI : J ⊆ I := fun _ hm => (Finset.mem_inter.mp hm).1
    have hJT : J ⊆ Finset.Icc (n - l) (n + l) :=
      fun _ hm => (Finset.mem_inter.mp hm).2
    have hc : J.card ≤ 2 * l + 1 := by
      refine (Finset.card_le_card hJT).trans ?_
      rw [Nat.card_Icc]
      omega
    calc
      _ = ∑ m ∈ J, ∫ s, g n m s ∂uniforms := by
        symm
        apply Finset.sum_subset hJI
        intro m hm hnm
        have hout : m ∉ Finset.Icc (n - l) (n + l) :=
          fun h => hnm (Finset.mem_inter.mpr ⟨hm, h⟩)
        rw [Finset.mem_Icc] at hout
        have hsep : n + l ≤ m ∨ m + l ≤ n := by omega
        exact ngDev_orthogonal (hA n) (hA m) (hind n m hsep)
      _ ≤ ∑ _m ∈ J, (1 : ℝ) := Finset.sum_le_sum fun m _ => hub n m
      _ = (J.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hc
  have hsum := ngSum_integral I (fun n s => ∑ m ∈ I, g n m s)
    (fun n => (ngSum_integral I (g n) (hi n)).1)
  have he : (fun s => (mean (fun n => ngDev (A n) s) N) ^ 2) =
      (fun s => ((N : ℝ) ^ 2)⁻¹ * ∑ n ∈ I, ∑ m ∈ I, g n m s) := by
    funext s
    change ((∑ n ∈ I, ngDev (A n) s) / (N : ℝ)) ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ n ∈ I, ∑ m ∈ I, g n m s
    rw [div_pow, div_eq_inv_mul]
    apply congrArg (fun x : ℝ => ((N : ℝ) ^ 2)⁻¹ * x)
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum, g]
  rw [he]
  refine ⟨hsum.1.const_mul _, ?_⟩
  rw [integral_const_mul, hsum.2]
  calc
    _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _n ∈ I, ((2 * l + 1 : ℕ) : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
      intro n _
      rw [(ngSum_integral I (g n) (hi n)).2]
      exact hrow n
    _ = ((2 * l + 1 : ℕ) : ℝ) / N := by
      have hc : I.card = N := by simp [I, Nat.card_Icc]
      rw [Finset.sum_const, nsmul_eq_mul, hc]
      by_cases hN : N = 0
      · simp [hN]
      · have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
        field_simp

private lemma ngSquare_convergence (f : ℕ → Draw → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k, Measurable (fun s => (f k s) ^ 2))
    (hi : ∀ k, Integrable (fun s => (f k s) ^ 2) uniforms)
    (hb : ∀ k, (∫ s, (f k s) ^ 2 ∂uniforms) ≤ C / (k : ℝ) ^ 2) :
    ∀ᵐ s ∂uniforms, Tendsto (fun k => f k s) atTop (𝓝 0) := by
  have hsum : Summable (fun k : ℕ => C / (k : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left C
  have hmeas (k : ℕ) : Measurable (fun s => ENNReal.ofReal ((f k s) ^ 2)) :=
    (hm k).ennreal_ofReal
  have hle (k : ℕ) :
      (∫⁻ s, ENNReal.ofReal ((f k s) ^ 2) ∂uniforms) ≤
        ENNReal.ofReal (C / (k : ℝ) ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi k)
      (Eventually.of_forall fun s => sq_nonneg (f k s))]
    exact ENNReal.ofReal_le_ofReal (hb k)
  have hfin :
      (∫⁻ s, ∑' k, ENNReal.ofReal ((f k s) ^ 2) ∂uniforms) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hmeas k).aemeasurable)]
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k : ℕ => div_nonneg hC (sq_nonneg (k : ℝ))) hsum]
    exact ENNReal.ofReal_lt_top
  have hmt : Measurable (fun s => ∑' k, ENNReal.ofReal ((f k s) ^ 2)) := by
    have hsm (t : Finset ℕ) :
        Measurable (fun s => ∑ k ∈ t, ENNReal.ofReal ((f k s) ^ 2)) := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert k t hk ih =>
        simp only [Finset.sum_insert hk]
        exact (hmeas k).add ih
    simp only [ENNReal.tsum_eq_iSup_sum]
    exact Measurable.iSup hsm
  filter_upwards [ae_lt_top hmt hfin] with s hs
  have hsummable : Summable (fun k => (f k s) ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal hs.ne
  have hlim := hsummable.tendsto_atTop_zero
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hlim (ε ^ 2) (by positivity)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk
  rw [Real.dist_eq, sub_zero]
  nlinarith [sq_abs (f k s), abs_nonneg (f k s)]

private lemma ngPartial (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    {m N : ℕ} (hm : m ≤ N) :
    |∑ i ∈ Finset.Icc 1 N, f i| ≤
      |∑ i ∈ Finset.Icc 1 m, f i| + ((N : ℝ) - m) := by
  let I := Finset.Icc 1 m
  let J := Finset.Icc 1 N
  have hIJ : I ⊆ J := by
    intro i hi
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨ha, hb.trans hm⟩
  have hc : (J \ I).card = N - m := by
    rw [Finset.card_sdiff_of_subset hIJ]
    simp [I, J, Nat.card_Icc]
  have hd : |∑ i ∈ J \ I, f i| ≤ (N : ℝ) - m := by
    calc
      _ ≤ ∑ i ∈ J \ I, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ J \ I, (1 : ℝ) := Finset.sum_le_sum fun i _ => hf i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_sub hm, mul_one]
  change |∑ i ∈ J, f i| ≤ |∑ i ∈ I, f i| + ((N : ℝ) - m)
  calc
    _ = |(∑ i ∈ J \ I, f i) + ∑ i ∈ I, f i| := by
      rw [Finset.sum_sdiff hIJ]
    _ ≤ |∑ i ∈ J \ I, f i| + |∑ i ∈ I, f i| := abs_add_le _ _
    _ ≤ _ := by linarith

private lemma ngInterpolate (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (hs : Tendsto (fun k : ℕ => mean f (k ^ 2)) atTop (𝓝 0)) :
    Tendsto (mean f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hs ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hs (ε / 2) (by positivity))
  obtain ⟨K, hK⟩ := exists_nat_gt (6 / ε)
  filter_upwards [eventually_ge_atTop ((max M (K + 1)) ^ 2)] with N hN
  have hex : ∃ k : ℕ, N < (k + 1) ^ 2 := ⟨N, by nlinarith⟩
  let k := Nat.find hex
  have hupper : N < (k + 1) ^ 2 := Nat.find_spec hex
  have hlower : k ^ 2 ≤ N := by
    by_contra! h
    have hk0 : 0 < k := by
      by_contra! h0
      have : k = 0 := by omega
      simp [this] at h
    have h' : N < (k - 1 + 1) ^ 2 := by
      rw [Nat.sub_add_cancel hk0]
      exact h
    have : k ≤ k - 1 := Nat.find_min' hex h'
    omega
  have hk : max M (K + 1) ≤ k := by
    by_contra! h
    have h' : k + 1 ≤ max M (K + 1) := by omega
    nlinarith [Nat.mul_le_mul h' h']
  have hkM : M ≤ k := (le_max_left _ _).trans hk
  have hkK : K + 1 ≤ k := (le_max_right _ _).trans hk
  have hk1 : 1 ≤ k := by omega
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hNpos : 0 < (N : ℝ) := by
    have hNp : 0 < N := lt_of_lt_of_le (by positivity) hlower
    exact_mod_cast hNp
  have hKr : (K : ℝ) < k := by exact_mod_cast (show K < k by omega)
  have hlarge : 6 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (hK.trans hKr)
  have hgap : (2 : ℝ) * k + 1 ≤ ε / 2 * (k : ℝ) ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right hlarge hkpos]
  have hNr : (k : ℝ) ^ 2 ≤ N := by exact_mod_cast hlower
  have hdiff : (N : ℝ) ≤ (k : ℝ) ^ 2 + 2 * k + 1 := by
    have hnat : N ≤ k ^ 2 + 2 * k + 1 := by nlinarith
    exact_mod_cast hnat
  have hsmall := hM k hkM
  rw [Real.dist_eq, sub_zero, mean, abs_div, Nat.cast_pow,
    abs_of_nonneg (sq_nonneg (k : ℝ))] at hsmall
  have hsmall' := (div_lt_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).mp hsmall
  have hpartial := ngPartial f hf hlower
  rw [Nat.cast_pow] at hpartial
  rw [Real.dist_eq, sub_zero, mean, abs_div, abs_of_pos hNpos]
  apply (div_lt_iff₀ hNpos).mpr
  linarith [mul_le_mul_of_nonneg_left hNr hε.le]

private lemma ngMean_dev (A : ℕ → Set Draw) (hA : ∀ n, MeasurableSet (A n))
    (l : ℕ) (hind : ∀ n m, n + l ≤ m ∨ m + l ≤ n →
      uniforms.real (A n ∩ A m) = uniforms.real (A n) * uniforms.real (A m)) :
    ∀ᵐ s ∂uniforms, Tendsto (mean fun n => ngDev (A n) s) atTop (𝓝 0) := by
  have hs : ∀ᵐ s ∂uniforms,
      Tendsto (fun k : ℕ => mean (fun n => ngDev (A n) s) (k ^ 2))
        atTop (𝓝 0) := by
    refine ngSquare_convergence
      (fun k s => mean (fun n => ngDev (A n) s) (k ^ 2))
      ((2 * l + 1 : ℕ) : ℝ) (by positivity) ?_ ?_ ?_
    · intro k
      have hm (n : ℕ) : Measurable (ngDev (A n)) := ngDev_measurable (hA n)
      unfold mean
      fun_prop
    · intro k
      exact (ngSecondMoment A hA l hind (k ^ 2)).1
    · intro k
      have hpow : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
        rw [Nat.cast_pow]
      rw [← hpow]
      exact (ngSecondMoment A hA l hind (k ^ 2)).2
  filter_upwards [hs] with s hs'
  exact ngInterpolate _ (fun n => ngDev_abs (A n) s) hs'

private lemma ngExpected {ν : Law} {w : Word} (hw : Generic w ν)
    (h : ℝ) {l : ℕ} (u : Fin l → Bool) :
    Tendsto (mean fun n => ngKernel h u (block w n l)) atTop
      (𝓝 (∑ v : Fin l → Bool, patternProb ν v * ngKernel h u v)) := by
  classical
  have ht (S : Finset (Fin l → Bool)) :
      Tendsto (fun N => ∑ v ∈ S,
        mean (fun n => if block w n l = v then 1 else 0) N * ngKernel h u v)
        atTop (𝓝 (∑ v ∈ S, patternProb ν v * ngKernel h u v)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      simp only [Finset.sum_insert hv]
      exact ((hw l v).mul_const (ngKernel h u v)).add ih
  refine (ht Finset.univ).congr' (Eventually.of_forall fun N => ?_)
  simp only [mean, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private lemma ngFixed {ν : Law} {w : Word} {σ : ℝ → Law}
    (hw : Generic w ν) (hσ : NoisyPatterns ν σ)
    (h : ℝ) (hh : h ∈ entropyRange) (l : ℕ) (u : Fin l → Bool) :
    ∀ᵐ s ∂uniforms,
      Tendsto (mean fun n => if block (noisy w h s) n l = u then 1 else 0)
        atTop (𝓝 (patternProb (σ h) u)) := by
  classical
  have ha := ngMean_dev (ngEvent w h hh u)
    (ngEvent_measurable w h hh u) l (ngEvent_pair w h hh u)
  filter_upwards [ha] with s hs
  have hlim := hs.add (ngExpected hw h u)
  rw [zero_add] at hlim
  rw [(hσ h hh).2 l u]
  refine hlim.congr' (Eventually.of_forall fun N => ?_)
  simp only [mean, ← add_div, ← Finset.sum_add_distrib]
  apply congrArg (fun x : ℝ => x / (N : ℝ))
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [ngDev, ngEvent_prob w h hh u n, sub_add_cancel]
  by_cases he : block (noisy w h s) n l = u
  · rw [if_pos he]
    exact Set.indicator_of_mem ((ngEvent_iff w h hh u n s).mpr he) _
  · rw [if_neg he]
    exact Set.indicator_of_notMem
      (fun hm => he ((ngEvent_iff w h hh u n s).mp hm)) _

theorem proveNoiseGenericity : targetNoiseGenericity := by
  intro ν w σ _ hw hσ h hh
  change ∀ᵐ s ∂uniforms, ∀ l : ℕ, ∀ u : Fin l → Bool,
    Tendsto (mean fun n => if block (noisy w h s) n l = u then 1 else 0)
      atTop (𝓝 (patternProb (σ h) u))
  exact ae_all_iff.mpr fun l => ae_all_iff.mpr fun u => ngFixed hw hσ h hh l u

end StationaryWords.Walks.DistanceProof
