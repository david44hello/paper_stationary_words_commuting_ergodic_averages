-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TimePieces
public import StationaryWords.ListDensity
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Lists
open Set MeasureTheory Filter Topology
open scoped Classical unitInterval ENNReal

/-! ## Theorem 5.6, approximating a path of joinings by equal time steps

Project to the finitely many tests in a neighborhood. On each coarse
time cell the average of the frozen coordinates belongs to the compact
convex projection of the joining set. Approximate by uniform lists and
repeat them to a common length, keeping the time order of the cells. -/

open ProbabilityTheory

variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Law} {μ : ProbabilityMeasure Y} {R : Y → Y}
    {d m : ℕ} {ε : ℝ} {θ : I → ProbabilityMeasure (Word × Y)}

private def cell (i : Fin d) := Ioc (stamp i.val d) (stamp (i.val+1) d)

private theorem path_integrable (hm : Measurable θ) (f : C(I × Word × Y,ℝ)) :
    Integrable (fun t => ∫ p, f (t,p) ∂(θ t : Measure (Word × Y))) volume := by
  let κ : Kernel I (Word × Y) := ⟨fun t => θ t, hm.subtypeVal⟩
  let _ : IsMarkovKernel κ := ⟨fun t => (θ t).property⟩
  have h : StronglyMeasurable (fun t => ∫ p, f (t,p) ∂κ t) :=
    StronglyMeasurable.integral_kernel_prod_right (f := fun t p => f (t,p))
      f.continuous.stronglyMeasurable
  refine Integrable.of_bound h.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun t => ?_)
  simpa using norm_integral_le_of_norm_le_const (μ := (θ t : Measure (Word × Y)))
    (f := fun p => f (t,p)) (C := ‖f‖) (Eventually.of_forall fun p => f.norm_coe_le_norm _)

private theorem coord_integrable (hm : Measurable θ) (f : C(Word × Y,ℝ)) :
    Integrable (fun t => values (θ t) f) volume :=
  path_integrable hm (f.comp ⟨Prod.snd, continuous_snd⟩)

private theorem cell_average {J : Type} [Fintype J]
    (hR : Continuous R) (hm : Measurable θ) (hj : ∀ t, Joining ν R μ (θ t))
    (i : Fin d) (g : J → C(Word × Y,ℝ)) :
    ∃ ξ ∈ joinings ν R μ, ∀ k : J,
      (∫ t in cell i, values (θ t) (g k)) = (1/(d:ℝ)) * values ξ (g k) := by
  let P : (C(Word × Y,ℝ) → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun v k => v (g k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP : Continuous P := continuous_pi fun k => continuous_apply (g k)
  let K := values '' joinings ν R μ
  have hclosed : IsClosed (P '' K) := ((compact_joinings hR μ).image hP).isClosed
  have hconv : Convex ℝ (P '' K) := (convex_joinings hR μ).linear_image P
  let u : I → J → ℝ := fun t => P (values (θ t))
  have hu : IntegrableOn u (cell i) volume :=
    (integrable_pi_iff.mpr (fun k => coord_integrable hm (g k))).integrableOn
  have hu' : ∀ t, u t ∈ P '' K := fun t => ⟨_, ⟨θ t, hj t, rfl⟩, rfl⟩
  have hd : 0 < d := i.pos
  have hpos : (volume : Measure I).real (cell i) ≠ 0 := by
    rw [cell, stamp_volume i.isLt]
    positivity
  have hne : volume (cell i) ≠ 0 := by
    intro he
    exact hpos (by simp [Measure.real, he])
  obtain ⟨_, ⟨ξ, hξ, rfl⟩, he⟩ := hconv.set_average_mem hclosed hne
    (measure_ne_top _ _) (Eventually.of_forall hu') hu
  refine ⟨ξ, hξ, fun k => ?_⟩
  let e : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have he' := congrArg e he
  rw [setAverage_eq, map_smul, ← e.integral_comp_comm hu, smul_eq_mul] at he'
  change values ξ (g k) = (volume.real (cell i))⁻¹ * ∫ t in cell i, values (θ t) (g k) at he'
  have hv : volume.real (cell i) = 1/(d:ℝ) := stamp_volume i.isLt
  rw [he', ← hv, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

private theorem approximate_joining {J : Type} [Fintype J] (hR : Continuous R)
    (he : Ergodic R (μ : Measure Y)) (hs : Ergodic S (ν : Measure Word))
    {ξ : ProbabilityMeasure (Word × Y)} (hξ : ξ ∈ joinings ν R μ)
    (g : J → C(Word × Y,ℝ)) (hε : 0 < ε) :
    ∃ η ∈ uniformAverages (ergodicJoinings ν R μ),
      ∀ k : J, |values ξ (g k) - values η (g k)| < ε := by
  let P : ProbabilityMeasure (Word × Y) → J → ℝ := fun ζ k => values ζ (g k)
  have hP : Continuous P := continuous_pi fun k =>
    (continuous_apply (g k)).comp embedded_values.continuous
  have h : P ξ ∈ closure (P '' uniformAverages (ergodicJoinings ν R μ)) :=
    image_closure_subset_closure_image hP (mem_image_of_mem _ (lists_dense hR he hs hξ))
  obtain ⟨_, ⟨η, hη, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp h ε hε
  refine ⟨η, hη, fun k => ?_⟩
  rw [← Real.dist_eq]
  exact (dist_pi_lt_iff hε).mp hd k

/-! ### Repetition and refinement -/

private theorem repeat_list {X : Type} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : n ∣ m) (u : Fin n → X) (E : Set X) (hu : ∀ i, u i ∈ E) :
    ∃ v : Fin m → X, (∀ j, v j ∈ E) ∧ ∀ g : X → ℝ,
      (n:ℝ)⁻¹ * ∑ i, g (u i) = (m:ℝ)⁻¹ * ∑ j, g (v j) := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_mul_pos_left hm
  let e : Fin n × Fin k ≃ Fin (n*k) := finProdFinEquiv
  let v (j : Fin (n*k)) := u (e.symm j).1
  refine ⟨v, fun j => hu _, fun g => ?_⟩
  have he : (∑ j, g (v j)) = (k:ℝ) * ∑ i, g (u i) := by
    rw [← e.sum_comp (fun j => g (v j)), Fintype.sum_prod_type, Finset.mul_sum]
    simp [v]
  rw [he, Nat.cast_mul]
  field_simp

omit [CompactSpace Y] [BorelSpace Y] in
private theorem common_lists {E : Set (ProbabilityMeasure (Word × Y))}
    (η : Fin d → ProbabilityMeasure (Word × Y)) (hη : ∀ i, η i ∈ uniformAverages E) :
    ∃ (m : ℕ) (_ : 0 < m) (u : Fin d → Fin m → ProbabilityMeasure (Word × Y)),
      (∀ i k, u i k ∈ E) ∧ ∀ i (g : C(Word × Y,ℝ)),
        values (η i) g = (m:ℝ)⁻¹ * ∑ k, values (u i k) g := by
  have ha (i : Fin d) : ∃ n : ℕ, 0 < n ∧ ∃ v : Fin n → ProbabilityMeasure (Word × Y),
      (∀ j, v j ∈ E) ∧ ∀ g : C(Word × Y,ℝ),
        values (η i) g = (n:ℝ)⁻¹ * ∑ j, values (v j) g := by
    obtain ⟨n, hn, v, hv, he⟩ := hη i
    exact ⟨n, hn, v, hv, he⟩
  choose n hn v hv he using ha
  let m := ∏ i, n i
  have hm : 0 < m := Finset.prod_pos fun i _ => hn i
  choose u hu hs using fun i => repeat_list (hn i) hm (Finset.dvd_prod_of_mem n
    (Finset.mem_univ i)) (v i) E (hv i)
  exact ⟨m, hm, u, hu, fun i g => (he i g).trans (hs i (fun ξ => values ξ g))⟩

private theorem subcell (i : Fin d) (k : Fin m) :
    cell (finProdFinEquiv (i,k)) ⊆ cell i := by
  have hd := i.pos
  have hm := k.pos
  have hk : k.val + m*i.val + 1 ≤ m*(i.val+1) := by rw [Nat.mul_succ]; omega
  have hv : (finProdFinEquiv (i,k)).val = k.val + m*i.val := finProdFinEquiv_apply_val _
  apply Ioc_subset_Ioc
  · change (stamp i.val d : ℝ) ≤ (stamp (finProdFinEquiv (i,k)).val (d*m) : ℝ)
    rw [stamp_val i.isLt.le, stamp_val (finProdFinEquiv (i,k)).isLt.le, hv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show i.val * (d*m) ≤ (k.val+m*i.val)*d by
      rw [show i.val*(d*m) = m*i.val*d by ring]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · change (stamp ((finProdFinEquiv (i,k)).val+1) (d*m) : ℝ) ≤ (stamp (i.val+1) d : ℝ)
    rw [stamp_val (show (finProdFinEquiv (i,k)).val+1 ≤ d*m from
      (finProdFinEquiv (i,k)).isLt), stamp_val (show i.val+1 ≤ d from i.isLt), hv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (k.val+m*i.val+1)*d ≤ (i.val+1)*(d*m) by
      exact (Nat.mul_le_mul_right d hk).trans_eq (by ring))

/-! ### Uniform errors for the original and refined partitions -/

private theorem sum_cells (hd : 0 < d) {g : I → ℝ} (hg : Integrable g volume) :
    (∫ t, g t) = ∑ i : Fin d, ∫ t in cell i, g t := by
  let G (n : ℕ) := ∫ t in Ioc (0:I) (stamp n d), g t
  have he (i : Fin d) : (∫ t in cell i, g t) = G (i.val+1) - G i.val := by
    have h₁ : (0 : I) ≤ stamp i.val d := (stamp i.val d).property.1
    have hj : Disjoint (Ioc (0:I) (stamp i.val d)) (cell i) :=
      Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    unfold G
    unfold cell at hj ⊢
    rw [← Ioc_union_Ioc_eq_Ioc h₁ (stamp_le_next i.isLt),
      setIntegral_union hj measurableSet_Ioc hg.integrableOn hg.integrableOn,
      add_sub_cancel_left]
  have ha : Ioc (0:I) 1 =ᵐ[volume] (univ : Set I) := by
    have h' : Icc (0:I) 1 = univ := eq_univ_of_forall fun t => t.property
    rw [← h']
    exact Ioc_ae_eq_Icc
  rw [Finset.sum_congr rfl (fun i _ => he i), Fin.sum_univ_eq_sum_range
    (fun n => G (n+1) - G n), Finset.sum_range_sub]
  unfold G
  rw [stamp_last hd, stamp_zero, setIntegral_congr_set ha]
  simp

private theorem freeze (hm : Measurable θ) (f : C(I × Word × Y,ℝ)) (s : I)
    (S : Set I) (hf : ∀ t ∈ S, ∀ p, |f (t,p) - f (s,p)| ≤ ε) :
    |(∫ t in S, ∫ p, f (t,p) ∂(θ t : Measure (Word × Y))) -
      ∫ t in S, values (θ t) (f.curry s)| ≤ ε * volume.real S := by
  rw [← integral_sub (path_integrable hm f).integrableOn
    (coord_integrable hm (f.curry s)).integrableOn, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun t ht => ?_
  have hint (r : I) : Integrable (fun p => f (r,p)) (θ t : Measure (Word × Y)) :=
    (f.curry r).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ‖(∫ p, f (t,p) ∂(θ t : Measure (Word × Y))) - ∫ p, f (s,p) ∂(θ t : Measure (Word × Y))‖ ≤ ε
  rw [← integral_sub (hint t) (hint s)]
  simpa using norm_integral_le_of_norm_le_const (μ := (θ t : Measure (Word × Y)))
    (f := fun p => f (t,p)-f (s,p)) (C := ε)
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hf t ht p)

private theorem sum_bound (hd : 0 < d) (f g : Fin d → ℝ)
    (h : ∀ i, |f i - g i| ≤ ε*(1/(d:ℝ))) :
    |(∑ i, f i) - ∑ i, g i| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private def flat (u : Fin d → Fin m → ProbabilityMeasure (Word × Y)) (j : Fin (d*m)) :=
  u (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

private def FineFor (d : ℕ) (ε : ℝ) (f : C(I × Word × Y,ℝ)) : Prop :=
  ∀ i : Fin d, ∀ t ∈ cell i, ∀ p, |f (t,p) - f (stamp i.val d,p)| ≤ ε

private theorem freeze_steps (hd : 0 < d) (hm : 0 < m)
    {η : Fin d → ProbabilityMeasure (Word × Y)}
    {u : Fin d → Fin m → ProbabilityMeasure (Word × Y)}
    (hu : ∀ i (g : C(Word × Y,ℝ)), values (η i) g = (m:ℝ)⁻¹ * ∑ k, values (u i k) g)
    {f : C(I × Word × Y,ℝ)} (hf : FineFor d ε f) :
    |stepped (flat u) f -
      ∑ i : Fin d, 1/(d:ℝ) * values (η i) (f.curry (stamp i.val d))| ≤ ε := by
  let b (j : Fin (d*m)) := (finProdFinEquiv.symm j).1
  let v (j : Fin (d*m)) := 1/((d*m : ℕ):ℝ) * values (flat u j) (f.curry (stamp (b j).val d))
  have hs : (∑ j, v j) = ∑ i : Fin d, 1/(d:ℝ) * values (η i) (f.curry (stamp i.val d)) := by
    rw [← finProdFinEquiv.sum_comp v, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, b, flat, Equiv.symm_apply_apply, hu, ← Finset.mul_sum, Nat.cast_mul]
    field_simp
  rw [← hs]
  unfold stepped
  apply sum_bound (Nat.mul_pos hd hm)
  intro j
  have hsub : cell j ⊆ cell (b j) := by
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    simpa only [b, Equiv.symm_apply_apply] using subcell i k
  have h := freeze (θ := fun _ => flat u j) measurable_const f (stamp (b j).val d)
    (cell j) (fun t ht => hf _ t (hsub ht))
  rw [setIntegral_const, smul_eq_mul, show volume.real (cell j) = 1/((d*m : ℕ):ℝ) from
    stamp_volume j.isLt] at h
  exact h

/-! ### Simultaneous approximation of finitely many coordinates -/

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem fine_eventually (f : C(I × Word × Y,ℝ)) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, FineFor d ε f := by
  obtain ⟨δ, hδ, he⟩ := stamp_uniform f hε
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually (gt_mem_nhds hδ)]
    with d hd
  exact fun i t ht => he t _ ((stamp_dist i.isLt ht).trans_lt hd)

private theorem approximate_cell {J : Type} [Fintype J]
    (hR : Continuous R) (he : Ergodic R (μ : Measure Y)) (hs : Ergodic S (ν : Measure Word))
    (hm : Measurable θ) (hj : ∀ t, Joining ν R μ (θ t)) (hε : 0 < ε)
    (f : J → C(I × Word × Y,ℝ)) (hf : ∀ k, FineFor d ε (f k)) (i : Fin d) :
    ∃ η ∈ uniformAverages (ergodicJoinings ν R μ), ∀ k,
      |(∫ t in cell i, ∫ p, f k (t,p) ∂(θ t : Measure (Word × Y))) -
        1/(d:ℝ) * values η ((f k).curry (stamp i.val d))| ≤ 2*ε*(1/(d:ℝ)) := by
  let g (k : J) := (f k).curry (stamp i.val d)
  obtain ⟨ξ, hξ, hξ'⟩ := cell_average hR hm hj i g
  obtain ⟨η, hη, hη'⟩ := approximate_joining hR he hs hξ g hε
  refine ⟨η, hη, fun k => ?_⟩
  have h₁ := freeze hm (f k) (stamp i.val d) (cell i) (hf k i)
  have h₂ := hξ' k
  unfold g at h₂
  rw [h₂, show volume.real (cell i) = 1/(d:ℝ) from stamp_volume i.isLt] at h₁
  have h₃ : |1/(d:ℝ)*values ξ (g k) - 1/(d:ℝ)*values η (g k)| ≤ 1/(d:ℝ)*ε := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(d:ℝ))]
    exact mul_le_mul_of_nonneg_left (hη' k).le (by positivity)
  refine (abs_sub_le _ (1/(d:ℝ) * values ξ (g k)) _).trans ?_
  exact (add_le_add h₁ h₃).trans_eq (by ring)

/-- Any finite family of tests can be approximated at one common step size. -/
theorem stepped_approx {J : Type} [Fintype J] (hR : Continuous R)
    (he : Ergodic R (μ : Measure Y)) (hs : Ergodic S (ν : Measure Word))
    {ρ : ProbabilityMeasure (I × Word × Y)} (hp : JoiningPath ν R μ ρ)
    (f : J → C(I × Word × Y,ℝ)) (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (v : Fin n → ProbabilityMeasure (Word × Y)),
      (∀ i, v i ∈ ergodicJoinings ν R μ) ∧
      ∀ k, |values ρ (f k) - stepped v (f k)| < ε := by
  obtain ⟨θ, hm, hj, hρ⟩ := hp
  have hsmall : 0 < ε/4 := by positivity
  have hall : ∀ᶠ d : ℕ in atTop, ∀ k, FineFor d (ε/4) (f k) :=
    eventually_all.mpr fun k => fine_eventually _ hsmall
  obtain ⟨d, hd, hf⟩ := ((eventually_gt_atTop 0).and hall).exists
  choose η hη hη' using approximate_cell hR he hs hm hj hsmall f hf
  obtain ⟨m, hm', u, hu, hu'⟩ := common_lists η hη
  refine ⟨d*m, Nat.mul_pos hd hm', flat u, fun _ => hu _ _, fun k => ?_⟩
  have hpath : values ρ (f k) = ∑ i : Fin d,
      ∫ t in cell i, ∫ p, f k (t,p) ∂(θ t : Measure (Word × Y)) :=
    (hρ (f k)).trans (sum_cells hd (path_integrable hm (f k)))
  have hb := sum_bound hd _ _ (fun i => hη' i k)
  have hr := freeze_steps hd hm' hu' (hf k)
  rw [hpath]
  rw [abs_le] at hb hr
  rw [abs_lt]
  constructor <;> linarith only [hb, hr, hε]

/-- A basic product neighborhood constrains only finitely many tests. -/
theorem stepped_dense {Y : Type} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {R : Y → Y} (hR : Continuous R)
    {ν : Law} {μ : ProbabilityMeasure Y}
    (he : Ergodic R (μ : Measure Y)) (hs : Ergodic S (ν : Measure Word))
    {ρ : ProbabilityMeasure (I × Word × Y)} (hp : JoiningPath ν R μ ρ) :
    values ρ ∈ closure {v | ∃ (d : ℕ) (_ : 0 < d)
      (θ : Fin d → ProbabilityMeasure (Word × Y)),
      (∀ i, θ i ∈ ergodicJoinings ν R μ) ∧ v = stepped θ} := by
  apply mem_closure_iff.mpr
  intro U hU hρ
  obtain ⟨F, V, hV, hsub⟩ := isOpen_pi_iff.mp hU _ hρ
  have hball (k : F) : ∃ r : ℝ, 0 < r ∧ Metric.ball (values ρ k.val) r ⊆ V k.val :=
    Metric.isOpen_iff.mp (hV k.val k.property).1 _ (hV k.val k.property).2
  choose r hr hV' using hball
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ k : F, ε ≤ r k := by
    by_cases h : Nonempty F
    · obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
      exact ⟨r k, hr k, fun j => hk j (Finset.mem_univ _)⟩
    exact ⟨1, one_pos, fun k => (h ⟨k⟩).elim⟩
  obtain ⟨ε, hpos, hlow⟩ := hε
  obtain ⟨d, hd, v, hv, hv'⟩ := stepped_approx hR he hs hp (fun k : F => k.val) hpos
  refine ⟨stepped v, hsub ?_, d, hd, v, hv, rfl⟩
  intro f hf
  let k : F := ⟨f, hf⟩
  apply hV' k
  rw [Metric.mem_ball, dist_comm, Real.dist_eq]
  exact (hv' k).trans_le (hlow k)

end StationaryWords.Shift.Lists
