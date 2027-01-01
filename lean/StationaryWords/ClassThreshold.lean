-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Returns
public import StationaryWords.ClassVisit
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma v_iter {Z : Type} (T : Z → Z) (v : Z → Label)
    (hs : ∀ x, v (T x) = slide (v x)) :
    ∀ (n : ℕ) (x : Z) (i : ℤ), v (T^[n] x) i = v x (i + n) := by
  intro n
  induction n with
  | zero =>
    intro x i
    simp
  | succ n ih =>
    intro x i
    rw [Function.iterate_succ_apply', hs, slide, ih]
    congr 1
    omega

private lemma measurableSet_v_eq_true {Z : Type} [MeasurableSpace Z]
    (v : Z → Label) (hv : Measurable v) (i : ℤ) :
    MeasurableSet {x | v x i = true} := by
  have hi : Measurable (fun x => v x i) := (measurable_pi_apply i).comp hv
  exact hi (MeasurableSingletonClass.measurableSet_singleton true)

private lemma freq_nonneg (z : Label) (N : ℕ) : 0 ≤ freq z N := by
  unfold freq proportion
  positivity

private lemma isBoundedUnder_freq_ge (z : Label) :
    IsBoundedUnder (· ≥ ·) atTop (freq z) := by
  refine isBoundedUnder_of ⟨0, fun N => freq_nonneg z N⟩

private lemma ofReal_liminf_freq (z : Label) :
    ENNReal.ofReal (liminf (freq z) atTop) ≤
      liminf (fun N => ENNReal.ofReal (freq z N)) atTop := by
  by_cases hpos : 0 < liminf (freq z) atTop
  · refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε _
    have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    have hε2 : (0 : ℝ) < min ((ε : ℝ) / 2) (liminf (freq z) atTop) :=
      lt_min (by linarith) hpos
    set δ : ℝ := min ((ε : ℝ) / 2) (liminf (freq z) atTop)
    have hlt : liminf (freq z) atTop - δ < liminf (freq z) atTop := by linarith
    have hev : ∀ᶠ N in atTop, liminf (freq z) atTop - δ < freq z N :=
      eventually_lt_of_lt_liminf hlt (isBoundedUnder_freq_ge z)
    have hev' : ∀ᶠ N in atTop,
        ENNReal.ofReal (liminf (freq z) atTop - δ) ≤ ENNReal.ofReal (freq z N) :=
      hev.mono (fun N hN => ENNReal.ofReal_le_ofReal hN.le)
    have hlim : ENNReal.ofReal (liminf (freq z) atTop - δ) ≤
        liminf (fun N => ENNReal.ofReal (freq z N)) atTop :=
      le_liminf_of_le (by isBoundedDefault) hev'
    have hδ_le : δ ≤ liminf (freq z) atTop := min_le_right _ _
    have hsub : ENNReal.ofReal (liminf (freq z) atTop) ≤
        ENNReal.ofReal (liminf (freq z) atTop - δ) + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by linarith) hε2.le]
      simp
    have hδ_enn : ENNReal.ofReal δ ≤ ↑ε := by
      have h1 : δ ≤ (ε : ℝ) / 2 := min_le_left _ _
      have h2 : ENNReal.ofReal δ ≤ ENNReal.ofReal ((ε : ℝ) / 2) := ENNReal.ofReal_le_ofReal h1
      have h3 : ENNReal.ofReal ((ε : ℝ) / 2) ≤ ENNReal.ofReal (ε : ℝ) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      rw [ENNReal.ofReal_coe_nnreal] at h3
      exact h2.trans h3
    calc ENNReal.ofReal (liminf (freq z) atTop)
        ≤ ENNReal.ofReal (liminf (freq z) atTop - δ) + ENNReal.ofReal δ := hsub
      _ ≤ liminf (fun N => ENNReal.ofReal (freq z N)) atTop + ↑ε := add_le_add hlim hδ_enn
  · push_neg at hpos
    rw [ENNReal.ofReal_of_nonpos hpos]
    exact bot_le

private lemma ofReal_freq_eq {Z : Type} (T : Z → Z) (v : Z → Label)
    (hs : ∀ x, v (T x) = slide (v x)) (x : Z) (N : ℕ) (hN : 0 < N) :
    ENNReal.ofReal (freq (v x) N) =
      (∑ n ∈ Finset.Icc 1 N, ({y | v y 0 = true}.indicator (1 : Z → ℝ≥0∞)) (T^[n] x)) /
        (N : ℝ≥0∞) := by
  rw [freq_sum,ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> simp)]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [indicator, mem_setOf_eq, Pi.one_apply, v_iter T v hs, zero_add]
  split <;> simp

private lemma lintegral_sum_finset {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    {ι : Type} (s : Finset ι) (f : ι → Z → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    have hfa : Measurable (f a) := hf a (Finset.mem_cons_self a s)
    rw [lintegral_add_left hfa, ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]

private lemma lintegral_ofReal_freq_eq {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (T : Z → Z) (ht : MeasurePreserving T μ μ)
    (v : Z → Label) (hv : Measurable v) (hs : ∀ x, v (T x) = slide (v x))
    (N : ℕ) (hN : 0 < N) :
    ∫⁻ x, ENNReal.ofReal (freq (v x) N) ∂μ = μ {x | v x 0 = true} := by
  have hmeas0 : MeasurableSet {x | v x 0 = true} := measurableSet_v_eq_true v hv 0
  simp_rw [ofReal_freq_eq T v hs _ N hN, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul]
  · have hmeas_term : ∀ n ∈ Finset.Icc 1 N,
        Measurable (fun x => ({y | v y 0 = true}.indicator (1 : Z → ℝ≥0∞)) (T^[n] x)) := by
      intro n _
      exact (measurable_one.indicator hmeas0).comp (ht.iterate n).measurable
    rw [lintegral_sum_finset μ (Finset.Icc 1 N) _ hmeas_term]
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (∫⁻ x, ({y | v y 0 = true}.indicator (1 : Z → ℝ≥0∞)) (T^[n] x) ∂μ) =
          μ {x | v x 0 = true} := by
      intro n _
      have hmp := ht.iterate n
      rw [hmp.lintegral_comp (measurable_one.indicator hmeas0)]
      exact lintegral_indicator_one hmeas0
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hcard : (Finset.Icc 1 N).card = N := by simp
    rw [hcard, nsmul_eq_mul, ← mul_assoc]
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    rw [ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
  · apply Finset.measurable_sum
    intro n _
    exact (measurable_one.indicator hmeas0).comp (ht.iterate n).measurable

private lemma card_filter_eq_sum {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ((s.filter p).card : ℝ) = ∑ n ∈ s, if p n then (1 : ℝ) else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.filter_cons, Finset.sum_cons]
    split_ifs with h
    · rw [Finset.card_cons, Nat.cast_add, Nat.cast_one, ih, add_comm]
    · rw [ih, zero_add]

private lemma measurable_ofReal_freq {Z : Type} [MeasurableSpace Z]
    (v : Z → Label) (hv : Measurable v) (N : ℕ) :
    Measurable (fun x => ENNReal.ofReal (freq (v x) N)) := by
  exact ((measurable_freq N).comp hv).ennreal_ofReal

private lemma measurable_liminf_ennreal {Z : Type} [MeasurableSpace Z]
    (g : ℕ → Z → ℝ≥0∞) (hg : ∀ N, Measurable (g N)) :
    Measurable (fun x => liminf (fun N => g N x) atTop) :=
  Measurable.liminf hg

theorem good_finite {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ]
    (T : Z → Z) (ht : MeasurePreserving T μ μ)
    (v : Z → Label) (hv : Measurable v) (hs : ∀ x, v (T x) = slide (v x))
    (hf : μ {x | v x 0 = true} < ⊤) (m : ℕ) :
    μ (v ⁻¹' good m) < ⊤ := by
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / ((m : ℝ) + 1))
  have hc_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hfatou : ∫⁻ x, liminf (fun N => ENNReal.ofReal (freq (v x) N)) atTop ∂μ ≤
      liminf (fun N => ∫⁻ x, ENNReal.ofReal (freq (v x) N) ∂μ) atTop :=
    lintegral_liminf_le (fun N => measurable_ofReal_freq v hv N)
  have hlim_eq : liminf (fun N => ∫⁻ x, ENNReal.ofReal (freq (v x) N) ∂μ) atTop =
      μ {x | v x 0 = true} := by
    have hev : (fun N => ∫⁻ x, ENNReal.ofReal (freq (v x) N) ∂μ) =ᶠ[atTop]
        fun _ => μ {x | v x 0 = true} := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact lintegral_ofReal_freq_eq T ht v hv hs N hN
    rw [liminf_congr hev, liminf_const]
  have hle_point : ∀ x ∈ v ⁻¹' good m,
      c ≤ liminf (fun N => ENNReal.ofReal (freq (v x) N)) atTop := by
    intro x hx
    have hx' : 1 / ((m : ℝ) + 1) ≤ liminf (freq (v x)) atTop := hx
    exact (ENNReal.ofReal_le_ofReal hx').trans (ofReal_liminf_freq (v x))
  have hmeas_liminf :
      Measurable (fun x => liminf (fun N => ENNReal.ofReal (freq (v x) N)) atTop) :=
    measurable_liminf_ennreal _ (fun N => measurable_ofReal_freq v hv N)
  set S : Set Z := {x | c ≤ liminf (fun N => ENNReal.ofReal (freq (v x) N)) atTop}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hmeas_liminf
  have hsub : v ⁻¹' good m ⊆ S := fun x hx => hle_point x hx
  have hmul : c * μ S ≤ μ {x | v x 0 = true} := by
    calc c * μ S
        = ∫⁻ x in S, c ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S, liminf (fun N => ENNReal.ofReal (freq (v x) N)) atTop ∂μ :=
          setLIntegral_mono' hS_meas (fun x hx => hx)
      _ ≤ ∫⁻ x, liminf (fun N => ENNReal.ofReal (freq (v x) N)) atTop ∂μ :=
          setLIntegral_le_lintegral _ _
      _ ≤ liminf (fun N => ∫⁻ x, ENNReal.ofReal (freq (v x) N) ∂μ) atTop := hfatou
      _ = μ {x | v x 0 = true} := hlim_eq
  have hS_fin : μ S < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc0] at hmul
    exact hf.not_ge hmul
  exact (measure_mono hsub).trans_lt hS_fin

end StationaryWords.Returns.Classes
