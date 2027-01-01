-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceLimit
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped Classical unitInterval ENNReal

/-! ## Generic orbit averages with normalized time

On a short interval the continuous test may be frozen at the left
endpoint, uniformly in the spatial variable. We use equal subdivisions
and keep the original absolute orbit indices on every piece. -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem stamp_uniform (f : C(I × X,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I, dist s t < δ → ∀ x : X, |f (s,x) - f (t,x)| ≤ ε := by
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.curry.continuous) ε hε
  refine ⟨δ, hδ, fun s t h x => ?_⟩
  rw [← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist (f := f.curry s) (g := f.curry t) x).trans
    (he h).le

variable {d i N : ℕ}

theorem stamp_val (hi : i ≤ d) : (stamp i d : ℝ) = (i:ℝ)/d := by
  simp [stamp, min_eq_left hi]

theorem stamp_step (hi : i < d) :
    (stamp (i+1) d : ℝ) - (stamp i d : ℝ) = 1/(d:ℝ) := by
  rw [stamp_val hi, stamp_val hi.le, Nat.cast_succ]
  ring

theorem stamp_le_next (hi : i < d) : stamp i d ≤ stamp (i+1) d := by
  change (stamp i d : ℝ) ≤ (stamp (i+1) d : ℝ)
  rw [← sub_nonneg, stamp_step hi]
  positivity

theorem stamp_volume (hi : i < d) :
    (volume : Measure I).real (Ioc (stamp i d) (stamp (i+1) d)) = 1/(d:ℝ) := by
  rw [Measure.real, unitInterval.volume_Ioc, stamp_step hi, ENNReal.toReal_ofReal (by positivity)]

theorem stamp_in_piece (hd : 0 < d) (hN : 0 < N) (hi : i < d)
    {n : ℕ} (hn : n ∈ Finset.Ioc (i*N/d) ((i+1)*N/d)) :
    stamp n N ∈ Ioc (stamp i d) (stamp (i+1) d) := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  rw [Nat.div_lt_iff_lt_mul hd] at hl
  rw [Nat.le_div_iff_mul_le hd] at hu
  have h : n ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [mul_comm N]
    exact hu.trans (Nat.mul_le_mul_right N hi)
  change (stamp i d : ℝ) < (stamp n N : ℝ) ∧ (stamp n N : ℝ) ≤ (stamp (i+1) d : ℝ)
  rw [stamp_val hi.le, stamp_val h, stamp_val hi, div_lt_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast And.intro hl hu

theorem stamp_dist (hi : i < d) {t : I}
    (ht : t ∈ Ioc (stamp i d) (stamp (i+1) d)) :
    dist t (stamp i d) ≤ 1/(d:ℝ) := by
  have hl : (stamp i d : ℝ) ≤ (t : ℝ) := ht.1.le
  have hu : (t : ℝ) ≤ (stamp (i+1) d : ℝ) := ht.2
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl), ← stamp_step hi]
  exact sub_le_sub hu le_rfl

private theorem cell_card (hd : 0 < d) (hn : d ≤ N) (i : ℕ) :
    (((Finset.Ioc (i*N/d) ((i+1)*N/d)).card : ℝ) / N) ≤ 2/(d:ℝ) := by
  have h₁ := (Nat.div_mul_le_self ((i+1)*N) d).trans_eq (Nat.succ_mul i N)
  have h₂ := Nat.mod_add_div (i*N) d
  rw [Nat.mul_comm d] at h₂
  have h₃ : ((i+1)*N/d-i*N/d)*d ≤ 2*N := by
    rw [Nat.sub_mul]
    have := Nat.mod_lt (i*N) hd
    omega
  rw [Nat.card_Ioc, div_le_div_iff₀ (by exact_mod_cast hd.trans_le hn) (by positivity)]
  exact_mod_cast h₃

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private theorem orbit_prefix_test {T : X → X} {x : X} {ν : ProbabilityMeasure X}
    (hx : Tendsto (orbit T x) atTop (𝓝 ν)) (g : C(X,ℝ)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (T^[n] x))
      atTop (𝓝 (∫ p, g p ∂(ν : Measure X))) := by
  have ht : Tendsto (fun N : ℕ => N-1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n+1)] with N hn
    omega
  have h := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace g.continuous hx
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  change (∫ p, g p ∂empiricalMeasure T (T x) (N-1)) = _
  rw [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring NNReal ℝ,
    Nat.sub_add_cancel hN, birkhoffAverage, smul_eq_mul, birkhoffSum,
    show Finset.Icc 1 N = Finset.Ico 1 (N+1) by ext; simp, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Function.iterate_succ_apply, Nat.add_comm 1 n]

private theorem cell_sum (f : ℕ → ℝ) (i d N : ℕ) :
    (∑ n ∈ Finset.Icc 1 ((i+1)*N/d), f n) =
      (∑ n ∈ Finset.Icc 1 (i*N/d), f n) +
      ∑ n ∈ Finset.Ioc (i*N/d) ((i+1)*N/d), f n := by
  have h : i*N/d ≤ (i+1)*N/d := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have he : Finset.Icc 1 ((i+1)*N/d) =
      Finset.Icc 1 (i*N/d) ∪ Finset.Ioc (i*N/d) ((i+1)*N/d) := by
    ext
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    have : 0 ≤ i*N/d := Nat.zero_le _
    omega
  rw [he, Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_Ioc.mp h₂).1.not_ge (Finset.mem_Icc.mp h₁).2

private theorem frozen_limit {T : X → X} {x : X} {ν : ProbabilityMeasure X}
    (hx : Tendsto (orbit T x) atTop (𝓝 ν)) (g : C(X,ℝ)) (i : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.Ioc (i*N/d) ((i+1)*N/d), g (T^[n] x))
      atTop (𝓝 (1/(d:ℝ) * ∫ p, g p ∂(ν : Measure X))) := by
  have hp := orbit_prefix_test hx g
  have h := (piece_prefix _ _ hp (i+1) d hd).sub (piece_prefix _ _ hp i d hd)
  rw [← sub_mul, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [cell_sum (fun n => g (T^[n] x)) i d N, mul_add, add_sub_cancel_left]

private theorem cell_integrable (ν : ProbabilityMeasure X) (f : C(I × X,ℝ)) :
    Integrable (fun t : I => ∫ p, f (t,p) ∂(ν : Measure X)) volume :=
  (f.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure I).prod (ν : Measure X))
    (HasCompactSupport.of_compactSpace _)).integral_prod_left

private theorem freeze_integral (ν : ProbabilityMeasure X) (f : C(I × X,ℝ))
    (hi : i < d) {ε : ℝ}
    (he : ∀ t ∈ Ioc (stamp i d) (stamp (i+1) d), ∀ p, |f (t,p) - f (stamp i d,p)| ≤ ε) :
    |(∫ t in Ioc (stamp i d) (stamp (i+1) d), ∫ p, f (t,p) ∂(ν : Measure X)) -
      1/(d:ℝ) * ∫ p, f (stamp i d,p) ∂(ν : Measure X)| ≤ ε * (1/(d:ℝ)) := by
  have hint (s : I) : Integrable (fun p => f (s,p)) (ν : Measure X) :=
    (f.curry s).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← stamp_volume hi, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (cell_integrable ν f).integrableOn (integrable_const _), ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun t ht => ?_
  rw [← integral_sub (hint t) (hint _)]
  simpa using norm_integral_le_of_norm_le_const (μ := (ν : Measure X))
    (f := fun p => f (t,p) - f (stamp i d,p)) (C := ε)
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact he t ht p)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] in
private theorem freeze_sum (u : ℕ → X) (f : C(I × X,ℝ)) (hi : i < d)
    (hd : 0 < d) (hn : d ≤ N) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ t ∈ Ioc (stamp i d) (stamp (i+1) d), ∀ p, |f (t,p) - f (stamp i d,p)| ≤ ε) :
    |(N:ℝ)⁻¹ * (∑ n ∈ Finset.Ioc (i*N/d) ((i+1)*N/d), f (stamp n N,u n)) -
      (N:ℝ)⁻¹ * ∑ n ∈ Finset.Ioc (i*N/d) ((i+1)*N/d), f (stamp i d,u n)| ≤
      2/(d:ℝ) * ε := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n h => he _ (stamp_in_piece hd (hd.trans_le hn) hi h) (u n)))
    (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (cell_card hd hn i) hε

private theorem cell_bound {T : X → X} {x : X} {ν : ProbabilityMeasure X}
    (hx : Tendsto (orbit T x) atTop (𝓝 ν)) (f : C(I × X,ℝ))
    (hd : 0 < d) (hi : i < d) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ s t : I, dist s t ≤ 1/(d:ℝ) → ∀ p, |f (s,p) - f (t,p)| ≤ ε) :
    ∀ᶠ N : ℕ in atTop,
      |(N:ℝ)⁻¹ * (∑ n ∈ Finset.Ioc (i*N/d) ((i+1)*N/d), f (stamp n N,T^[n] x)) -
        ∫ t in Ioc (stamp i d) (stamp (i+1) d), ∫ p, f (t,p) ∂(ν : Measure X)| ≤
      4*ε/d := by
  have h := frozen_limit hx (f.curry (stamp i d)) i hd
  have hm := Metric.tendsto_nhds.mp h (ε/d) (by positivity)
  have hδ := fun t ht => he t _ (stamp_dist hi ht)
  filter_upwards [hm, eventually_ge_atTop d] with N hn hn'
  rw [Real.dist_eq] at hn
  change |(N:ℝ)⁻¹ * (∑ n ∈ Finset.Ioc (i*N/d) ((i+1)*N/d), f (stamp i d,T^[n] x)) -
      1/(d:ℝ) * ∫ p, f (stamp i d,p) ∂(ν : Measure X)| < ε/d at hn
  have h₁ := freeze_sum (fun n => T^[n] x) f hi hd hn' hε.le hδ
  have h₂ := freeze_integral ν f hi hδ
  rw [abs_le] at h₁ h₂ ⊢
  rw [abs_lt] at hn
  simp only [div_eq_mul_inv] at hn h₁ h₂ ⊢
  constructor <;> linarith only [hn, h₁, h₂]

theorem stamp_zero (d : ℕ) : stamp 0 d = 0 := by
  ext
  simp [stamp]

theorem stamp_last (hd : 0 < d) : stamp d d = 1 := by
  ext
  simp [stamp, hd.ne']

private theorem mesh_bound {T : X → X} {x : X} {ν : ProbabilityMeasure X}
    (hx : Tendsto (orbit T x) atTop (𝓝 ν)) (f : C(I × X,ℝ))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ s t : I, dist s t ≤ 1/(d:ℝ) → ∀ p, |f (s,p) - f (t,p)| ≤ ε)
    (i : ℕ) (hi : i ≤ d) :
    ∀ᶠ N : ℕ in atTop,
      |(N:ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 (i*N/d), f (stamp n N,T^[n] x)) -
        ∫ t in Ioc (0 : I) (stamp i d), ∫ p, f (t,p) ∂(ν : Measure X)| ≤
      i*(4*ε/d) := by
  induction i with
  | zero => simp [stamp_zero]
  | succ i ih =>
    filter_upwards [ih (by omega), cell_bound hx f hd hi hε he] with N hp hc
    have h₁ : (0 : I) ≤ stamp i d := (stamp i d).property.1
    have h₂ : stamp i d ≤ stamp (i+1) d := stamp_le_next hi
    have hj : Disjoint (Ioc (0:I) (stamp i d)) (Ioc (stamp i d) (stamp (i+1) d)) :=
      Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    have hf := cell_integrable ν f
    rw [cell_sum (fun n => f (stamp n N,T^[n] x)) i d N, mul_add,
      ← Ioc_union_Ioc_eq_Ioc h₁ h₂, setIntegral_union hj measurableSet_Ioc hf.integrableOn
        hf.integrableOn, Nat.cast_succ]
    rw [abs_le] at hp hc ⊢
    constructor <;> linarith only [hp, hc]

/-- On any rational prefix the joint time and spatial empirical test
converges to its product integral over that prefix. -/
theorem stamp_orbit_prefix {T : X → X} {x : X} {ν : ProbabilityMeasure X}
    (hx : Tendsto (orbit T x) atTop (𝓝 ν)) (f : C(I × X,ℝ))
    {d : ℕ} (hd : 0 < d) {i : ℕ} (hi : i ≤ d) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (i*N/d),
      f (stamp n N, T^[n] x)) atTop
      (𝓝 (∫ t in Ioc (0 : I) (stamp i d), ∫ p, f (t,p) ∂(ν : Measure X))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/5 := by positivity
  obtain ⟨δ, hδ, hc⟩ := stamp_uniform f he
  obtain ⟨m, hm⟩ := exists_nat_gt (1/δ)
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m from lt_trans (by positivity) hm)
  have hd' := Nat.mul_pos hd hm'
  have hδ' : 1/((d*m : ℕ):ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity), mul_comm δ]
    exact (div_lt_iff₀ hδ).mp (hm.trans_le (by
      exact_mod_cast Nat.le_mul_of_pos_left m hd))
  have hi' := Nat.mul_le_mul_right m hi
  have ht := mesh_bound hx f hd' he
    (fun s t h => hc s t (lt_of_le_of_lt h hδ')) _ hi'
  have hs : stamp (i*m) (d*m) = stamp i d := by
    apply Subtype.ext
    rw [stamp_val hi', stamp_val hi, Nat.cast_mul, Nat.cast_mul]
    field_simp
  filter_upwards [ht] with N hn
  rw [mul_right_comm i m N, Nat.mul_div_mul_right _ _ hm', hs] at hn
  rw [Real.dist_eq]
  refine hn.trans_lt ?_
  have h := mul_le_mul_of_nonneg_right (show ((i*m : ℕ):ℝ) ≤ (d*m : ℕ) by exact_mod_cast hi')
    (show (0:ℝ) ≤ 4*(ε/5)/((d*m : ℕ):ℝ) by positivity)
  refine h.trans_lt ?_
  rw [mul_div_cancel₀ _ (by positivity : ((d*m : ℕ):ℝ) ≠ 0)]
  linarith

/-- A single equal piece, retaining the original alignment and the factor 1/N. -/
theorem stamp_orbit_piece {T : X → X} {x : X} {ν : ProbabilityMeasure X}
    (hx : Tendsto (orbit T x) atTop (𝓝 ν)) (f : C(I × X,ℝ))
    {d : ℕ} (hd : 0 < d) (i : Fin d) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.Ioc (i.val*N/d) ((i.val+1)*N/d),
      f (stamp n N, T^[n] x)) atTop
      (𝓝 (∫ t in Ioc (stamp i.val d) (stamp (i.val+1) d), ∫ p, f (t,p) ∂(ν : Measure X))) := by
  have hp := (stamp_orbit_prefix hx f hd (show i.val+1 ≤ d from i.isLt)).sub
    (stamp_orbit_prefix hx f hd i.isLt.le)
  have h₁ : (0 : I) ≤ stamp i.val d := (stamp i.val d).property.1
  have hj : Disjoint (Ioc (0:I) (stamp i.val d)) (Ioc (stamp i.val d) (stamp (i.val+1) d)) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  have hf := cell_integrable ν f
  rw [← Ioc_union_Ioc_eq_Ioc h₁ (stamp_le_next i.isLt),
    setIntegral_union hj measurableSet_Ioc hf.integrableOn hf.integrableOn,
    add_sub_cancel_left] at hp
  refine hp.congr' (Eventually.of_forall fun N => ?_)
  rw [cell_sum (fun n => f (stamp n N,T^[n] x)) i.val d N, mul_add, add_sub_cancel_left]

/-- The full empirical sequence with time added has product limit. -/
theorem stamp_orbit {T : X → X} {x : X} {ν : ProbabilityMeasure X}
    (hx : Tendsto (orbit T x) atTop (𝓝 ν)) (f : C(I × X,ℝ)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (stamp n N, T^[n] x))
      atTop (𝓝 (∫ p, f p ∂(volume.prod (ν : Measure X)))) := by
  have ht := stamp_orbit_prefix hx f (d := 1) (by omega) le_rfl
  have h : Ioc (0:I) 1 =ᵐ[volume] (univ : Set I) := by
    have h' : Icc (0:I) 1 = univ := eq_univ_of_forall fun t => t.property
    rw [← h']
    exact Ioc_ae_eq_Icc
  rw [integral_prod _ (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  rw [stamp_last (by norm_num : 0 < 1), setIntegral_congr_set h, setIntegral_univ] at ht
  simpa only [one_mul, Nat.div_one] using ht

end StationaryWords.Shift
