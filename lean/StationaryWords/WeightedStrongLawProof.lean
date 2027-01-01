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

private def acceptance (h : ℝ) : Set unitInterval :=
  {u | (u : ℝ) ≤ (1 + rho h) / 2}

private def trial (h : ℝ) (u : unitInterval) : ℝ :=
  sign (if (u : ℝ) ≤ (1 + rho h) / 2 then true else false) - rho h

private lemma measurableSet_acceptance (h : ℝ) :
    MeasurableSet (acceptance h) := by
  exact measurableSet_le measurable_subtype_coe measurable_const

private lemma trial_eq (h : ℝ) :
    trial h = fun u =>
      (acceptance h).indicator (fun _ => (2 : ℝ)) u - (1 + rho h) := by
  funext u
  by_cases hu : (u : ℝ) ≤ (1 + rho h) / 2
  · simp [trial, acceptance, Set.indicator, hu, sign] <;> ring
  · simp [trial, acceptance, Set.indicator, hu, sign] <;> ring

private lemma measurable_trial (h : ℝ) : Measurable (trial h) := by
  rw [trial_eq]
  exact (measurable_const.indicator (measurableSet_acceptance h)).sub measurable_const

private lemma integrable_trial (h : ℝ) :
    Integrable (trial h) (volume : Measure unitInterval) := by
  rw [trial_eq]
  exact ((integrable_const _).indicator (measurableSet_acceptance h)).sub
    (integrable_const _)

private lemma acceptance_real {h : ℝ} (hh : h ∈ entropyRange) :
    (volume : Measure unitInterval).real (acceptance h) = (1 + rho h) / 2 := by
  let t : ℝ := (1 + rho h) / 2
  have ht₀ : 0 ≤ t := by
    dsimp [t]
    linarith [(rho_mem hh).1]
  have ht₁ : t ≤ 1 := by
    dsimp [t]
    linarith [(rho_mem hh).2]
  have hv : (volume : Measure unitInterval) (acceptance h) =
      ENNReal.ofReal t := by
    let a : unitInterval := ⟨t, ht₀, ht₁⟩
    first
    | exact unitInterval.volume_Iic a
    | change (volume : Measure unitInterval) (Set.Iic a) =
        ENNReal.ofReal (a : ℝ)
      solve | simp
    | have himage : (Subtype.val : unitInterval → ℝ) '' acceptance h =
          Set.Icc (0 : ℝ) t := by
        ext x
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u.property.1, hu⟩
        · intro hx
          exact ⟨⟨x, hx.1, hx.2.trans ht₁⟩, hx.2, rfl⟩
      have he : (volume : Measure unitInterval) (acceptance h) =
          (volume : Measure ℝ) ((Subtype.val : unitInterval → ℝ) '' acceptance h) := by
        exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply
          (volume : Measure ℝ) _
      rw [he, himage, Real.volume_Icc, sub_zero]
  rw [Measure.real, hv, ENNReal.toReal_ofReal ht₀]

private lemma integral_trial {h : ℝ} (hh : h ∈ entropyRange) :
    (∫ u : unitInterval, trial h u ∂volume) = 0 := by
  have hs := measurableSet_acceptance h
  have hi : Integrable ((acceptance h).indicator (fun _ => (2 : ℝ)))
      (volume : Measure unitInterval) :=
    (integrable_const _).indicator hs
  rw [trial_eq, integral_sub hi (integrable_const _), integral_indicator hs,
    setIntegral_const, acceptance_real hh, integral_const]
  simp [smul_eq_mul, Measure.real] <;> ring

private lemma draw_marginal (i : ℕ) :
    uniforms.map (fun s : Draw => s i) = (volume : Measure unitInterval) := by
  let μ : ℕ → Measure unitInterval := fun _ => volume
  change (Measure.infinitePi μ).map (fun s : Draw => s i) = μ i
  first
  | exact (measurePreserving_eval_infinitePi μ i).map_eq
  | exact (measurePreserving_eval_infinitePi (μ := μ) i).map_eq
  | exact (Measure.measurePreserving_eval_infinitePi μ i).map_eq
  | exact Measure.infinitePi_map_eval μ i
  | exact Measure.infinitePi_map_eval (μ := μ) i
  | simp

private lemma draw_indep :
    iIndepFun (fun (i : ℕ) (s : Draw) => s i) uniforms := by
  let μ : ℕ → Measure unitInterval := fun _ => volume
  let F : ℕ → Draw → unitInterval := fun i s => s i
  have hm : ∀ i, Measurable (F i) := fun i => measurable_pi_apply i
  first
  | exact iIndepFun_infinitePi μ
  | exact iIndepFun_infinitePi (μ := μ)
  | exact iIndepFun_infinitePi
  | have he : uniforms.map (fun s i => F i s) =
        Measure.infinitePi (fun i => uniforms.map (F i)) := by
      have he' : (fun i => uniforms.map (F i)) = μ := funext draw_marginal
      rw [he']
      change uniforms.map id = uniforms
      simp
    first
    | exact (iIndepFun_iff_map_fun_eq_infinitePi_map
        (fun i => (hm i).aemeasurable)).mpr he
    | exact (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr he

private lemma trial_subsequence {h : ℝ} (hh : h ∈ entropyRange)
    (e : ℕ → ℕ) (he : Function.Injective e) :
    ∀ᵐ s ∂uniforms, Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, trial h (s (e i))) / (N : ℝ))
      atTop (𝓝 0) := by
  let X : ℕ → Draw → ℝ := fun i s => trial h (s (e i))
  have hm := measurable_trial h
  have hd (i : ℕ) :
      IdentDistrib (X i) (trial h) uniforms (volume : Measure unitInterval) := by
    have hc : Measurable (fun s : Draw => s (e i)) := measurable_pi_apply _
    refine ⟨(hm.comp hc).aemeasurable, hm.aemeasurable, ?_⟩
    change uniforms.map (trial h ∘ (fun s : Draw => s (e i))) =
      (volume : Measure unitInterval).map (trial h)
    rw [← Measure.map_map hm hc, draw_marginal]
  have hint : Integrable (X 0) uniforms :=
    (hd 0).integrable_iff.mpr (integrable_trial h)
  have hind : Pairwise (fun i j => IndepFun (X i) (X j) uniforms) := by
    intro i j hij
    exact (draw_indep.indepFun (he.ne hij)).comp hm hm
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) uniforms uniforms :=
    (hd i).trans (hd 0).symm
  have hzero : (∫ s, X 0 s ∂uniforms) = 0 :=
    (hd 0).integral_eq.trans (integral_trial hh)
  change ∀ᵐ s ∂uniforms, Tendsto
    (fun N : ℕ => (∑ i ∈ Finset.range N, X i s) / (N : ℝ))
    atTop (𝓝 0)
  first
  | simpa only [hzero, smul_eq_mul, div_eq_inv_mul, Finset.sum_apply] using
      (strong_law_ae (X := X) hint hind hid)
  | simpa only [hzero, smul_eq_mul, div_eq_inv_mul, Finset.sum_apply] using
      (strong_law_ae_real (X := X) hint hind hid)

private def tally (p : Word) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tally p n + if p (n + 1) then 1 else 0

private lemma tally_mono (p : Word) : Monotone (tally p) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tally]
  exact Nat.le_add_right _ _

private lemma tally_bound (p : Word) (n : ℕ) : tally p n ≤ n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    cases hp : p (n + 1) <;> simp [tally, hp] <;> omega

private lemma tally_strict (p : Word) (i j : ℕ)
    (hi : p (i + 1) = true) (hij : i < j) :
    tally p i < tally p j := by
  have h := tally_mono p (show i + 1 ≤ j from hij)
  simp [tally, hi] at h
  omega

private lemma tally_enumeration (p : Word)
    (hu : ∀ k : ℕ, ∃ n, k < tally p n) :
    ∃ e : ℕ → ℕ, Function.Injective e ∧
      ∀ n, p (n + 1) = true → e (tally p n) = n + 1 := by
  have hh : ∀ k : ℕ, ∃ n, tally p n = k ∧ p (n + 1) = true := by
    intro k
    obtain ⟨n, hn⟩ := hu k
    induction n with
    | zero => simp [tally] at hn
    | succ n ih =>
      by_cases hlt : k < tally p n
      · exact ih hlt
      · refine ⟨n, ?_⟩
        cases hp : p (n + 1) <;> simp [tally, hp] at hn ⊢ <;> omega
  choose a ha using hh
  refine ⟨fun k => a k + 1, ?_, ?_⟩
  · intro i j hij
    have he : a i = a j := Nat.succ.inj hij
    exact (ha i).1.symm.trans ((congrArg (tally p) he).trans (ha j).1)
  · intro n hn
    let i := a (tally p n)
    have he : tally p i = tally p n := (ha (tally p n)).1
    have hi : p (i + 1) = true := (ha (tally p n)).2
    have h : i = n := by
      rcases lt_trichotomy i n with hlt | heq | hgt
      · exact ((tally_strict p i n hi hlt).ne he).elim
      · exact heq
      · exact ((tally_strict p n i hn hgt).ne he.symm).elim
    exact congrArg Nat.succ h

private lemma tally_stops (p : Word) (K : ℕ)
    (hK : ∀ n, tally p n ≤ K) :
    ∃ N, ∀ n ≥ N, p (n + 1) = false := by
  have hm : ∃ N, ∀ n, tally p n ≤ tally p N := by
    induction K with
    | zero =>
      exact ⟨0, fun n => (hK n).trans (Nat.zero_le _)⟩
    | succ k ih =>
      by_cases he : ∃ i, tally p i = k + 1
      · obtain ⟨i, hi⟩ := he
        exact ⟨i, fun n => (hK n).trans hi.ge⟩
      · apply ih
        intro n
        have hle := hK n
        have hne : tally p n ≠ k + 1 := fun h => he ⟨n, h⟩
        omega
  obtain ⟨N, hN⟩ := hm
  refine ⟨N, ?_⟩
  intro n hn
  have h₁ := hN (n + 1)
  have h₂ := tally_mono p hn
  cases hp : p (n + 1) with
  | false => rfl
  | true =>
    simp [tally, hp] at h₁
    omega

private lemma sum_Icc_next (v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n + 1), v i) =
      (∑ i ∈ Finset.Icc 1 n, v i) + v (n + 1) := by
  have he : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp)]
  exact add_comm _ _

private lemma selected_sum (p : Word) (e : ℕ → ℕ)
    (he : ∀ n, p (n + 1) = true → e (tally p n) = n + 1)
    (v : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, if p i then v i else 0) =
      ∑ i ∈ Finset.range (tally p N), v (e i) := by
  induction N with
  | zero =>
    simp [tally, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]
  | succ n ih =>
    rw [sum_Icc_next (fun i => if p i then v i else 0), ih]
    cases hp : p (n + 1) with
    | false => simp [tally, hp]
    | true =>
      rw [show tally p (n + 1) = tally p n + 1 by simp [tally, hp],
        Finset.sum_range_succ, he n hp]
      simp [hp]

private lemma finite_selected_limit (p : Word) (v : ℕ → ℝ)
    (N : ℕ) (hN : ∀ n ≥ N, p (n + 1) = false) :
    Tendsto (mean fun i => if p i then v i else 0) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun i => if p i then v i else 0
  have hc : ∀ n ≥ N, (∑ i ∈ Finset.Icc 1 n, u i) =
      ∑ i ∈ Finset.Icc 1 N, u i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [sum_Icc_next, ih]
      simp [u, hN n hn]
  have ht : Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.Icc 1 N, u i) / (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  change _ = (∑ i ∈ Finset.Icc 1 n, u i) / (n : ℝ)
  rw [hc n hn]

private lemma infinite_selected_limit (p : Word) (e : ℕ → ℕ)
    (he : ∀ n, p (n + 1) = true → e (tally p n) = n + 1)
    (htop : Tendsto (tally p) atTop atTop)
    (v : ℕ → ℝ)
    (hv : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, v (e i)) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (mean fun i => if p i then v i else 0) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hv.comp htop) ε hε,
    htop.eventually (eventually_gt_atTop 0)] with n hεn hn
  change 0 < tally p n at hn
  have hpos : 0 < (tally p n : ℝ) := Nat.cast_pos.mpr hn
  have hle : (tally p n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (tally_bound p n)
  change dist ((∑ i ∈ Finset.range (tally p n), v (e i)) /
    (tally p n : ℝ)) 0 < ε at hεn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hpos.le] at hεn
  rw [Real.dist_eq, sub_zero, mean, selected_sum p e he v n, abs_div,
    abs_of_nonneg (hpos.le.trans hle)]
  exact lt_of_le_of_lt
    (div_le_div_of_nonneg_left (abs_nonneg _) hpos hle) hεn

private lemma selected_trial_limit {h : ℝ} (hh : h ∈ entropyRange)
    (p : Word) :
    ∀ᵐ s ∂uniforms, Tendsto
      (mean fun i => if p i then trial h (s i) else 0) atTop (𝓝 0) := by
  by_cases hu : ∀ k : ℕ, ∃ n, k < tally p n
  · have htop : Tendsto (tally p) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      obtain ⟨n, hn⟩ := hu k
      filter_upwards [eventually_ge_atTop n] with m hm
      exact hn.le.trans (tally_mono p hm)
    obtain ⟨e, he, hi⟩ := tally_enumeration p hu
    filter_upwards [trial_subsequence hh e he] with s hs
    exact infinite_selected_limit p e hi htop (fun i => trial h (s i)) hs
  · obtain ⟨K, hK⟩ := not_forall.mp hu
    have hb : ∀ n, tally p n ≤ K := by
      intro n
      exact le_of_not_gt (fun hn => hK ⟨n, hn⟩)
    obtain ⟨N, hN⟩ := tally_stops p K hb
    exact Filter.Eventually.of_forall fun s =>
      finite_selected_limit p (fun i => trial h (s i)) N hN

private lemma centered_mean_eq (w : Word) (h : ℝ) (s : Draw) :
    mean (centered w h s) = fun N =>
      mean (fun i => if w i then trial h (s i) else 0) N -
      mean (fun i => if !(w i) then trial h (s i) else 0) N := by
  funext N
  simp only [mean, ← sub_div, ← Finset.sum_sub_distrib]
  apply congrArg (fun x : ℝ => x / (N : ℝ))
  apply Finset.sum_congr rfl
  intro i _
  change sign (w i) * trial h (s i) =
    (if w i then trial h (s i) else 0) -
    (if !(w i) then trial h (s i) else 0)
  cases hw : w i <;> simp [sign]

theorem proveWeightedStrongLaw : NoiseLawOfLargeNumbers := by
  intro h hh w
  filter_upwards [selected_trial_limit hh w,
    selected_trial_limit hh (fun i => !(w i))] with s hs₁ hs₂
  rw [centered_mean_eq]
  simpa only [sub_zero] using hs₁.sub hs₂

end StationaryWords.Walks.DistanceProof
