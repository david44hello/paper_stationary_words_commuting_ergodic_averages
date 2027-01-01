-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MonomialData
public import StationaryWords.FaceData
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma letter_star (v : ℤ × Bool) (z : Seq) :
    star (letter v z) = letter (v.1, !v.2) z := by
  cases h : v.2 <;> simp [letter, h]

private lemma monoValue_nil (z : Seq) : monoValue [] z = 1 := by
  simp [monoValue]

private lemma monoValue_append (l₁ l₂ : Monomial) (z : Seq) :
    monoValue (l₁ ++ l₂) z = monoValue l₁ z * monoValue l₂ z := by
  simp [monoValue, List.map_append, List.prod_append]

private lemma monoValue_star (l : Monomial) (z : Seq) :
    star (monoValue l z) = monoValue (l.map (fun v => (v.1, !v.2))) z := by
  induction l with
  | nil => simp [monoValue]
  | cons v tl ih =>
    simp only [monoValue, List.map_cons, List.prod_cons, star_mul, List.map_map] at ih ⊢
    rw [letter_star, mul_comm]
    have : star ((List.map (fun v => letter v z) tl).prod) =
        (List.map ((fun v => letter v z) ∘ fun v : ℤ × Bool => (v.1, !v.2)) tl).prod := ih
    rw [this]

private lemma monoTest_nil (R : ℝ) : monoTest R [] = 1 := by
  ext z
  simp [monoTest, monoValue]

private lemma monoTest_append (R : ℝ) (l₁ l₂ : Monomial) :
    monoTest R (l₁ ++ l₂) = monoTest R l₁ * monoTest R l₂ := by
  ext z
  exact monoValue_append l₁ l₂ (raw z)

private lemma monoTest_star (R : ℝ) (l : Monomial) :
    star (monoTest R l) = monoTest R (l.map (fun v => (v.1, !v.2))) := by
  ext z
  exact monoValue_star l (raw z)

private def monoSpan (R : ℝ) : Submodule ℂ C(Word R, ℂ) :=
  Submodule.span ℂ (Set.range (monoTest R))

private lemma one_mem_monoSpan (R : ℝ) : (1 : C(Word R, ℂ)) ∈ monoSpan R := by
  rw [← monoTest_nil R]
  exact Submodule.subset_span (Set.mem_range_self [])

private lemma mul_mem_monoSpan {R : ℝ} {f g : C(Word R, ℂ)}
    (hf : f ∈ monoSpan R) (hg : g ∈ monoSpan R) : f * g ∈ monoSpan R := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨l₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨l₂, rfl⟩
      rw [← monoTest_append R l₁ l₂]
      exact Submodule.subset_span (Set.mem_range_self _)
    · simp only [mul_zero]; exact Submodule.zero_mem _
    · intro g₁ g₂ _ _ hg₁ hg₂
      rw [mul_add]; exact Submodule.add_mem _ hg₁ hg₂
    · intro a g₁ _ hg₁
      rw [mul_smul_comm]; exact Submodule.smul_mem _ a hg₁
  · simp only [zero_mul]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ hf₁ hf₂
    rw [add_mul]; exact Submodule.add_mem _ hf₁ hf₂
  · intro a f₁ _ hf₁
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hf₁

private lemma star_mem_monoSpan {R : ℝ} {f : C(Word R, ℂ)} (hf : f ∈ monoSpan R) :
    star f ∈ monoSpan R := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨l, rfl⟩
    rw [monoTest_star]
    exact Submodule.subset_span (Set.mem_range_self _)
  · simp only [star_zero]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ hf₁ hf₂
    rw [star_add]; exact Submodule.add_mem _ hf₁ hf₂
  · intro a f₁ _ hf₁
    rw [star_smul]; exact Submodule.smul_mem _ (star a) hf₁

private def monoSubalgebra (R : ℝ) : StarSubalgebra ℂ C(Word R, ℂ) where
  carrier := monoSpan R
  mul_mem' := mul_mem_monoSpan
  one_mem' := one_mem_monoSpan R
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_monoSpan R)
  star_mem' := star_mem_monoSpan

private lemma monoSubalgebra_separatesPoints (R : ℝ) :
    (monoSubalgebra R).SeparatesPoints := by
  intro z₁ z₂ hz
  have hne : ∃ n : ℤ, z₁ n ≠ z₂ n := Function.ne_iff.mp hz
  rcases hne with ⟨n, hn⟩
  refine ⟨monoTest R [(n, false)], ?_, ?_⟩
  · exact ⟨monoTest R [(n, false)], Submodule.subset_span (Set.mem_range_self _), rfl⟩
  · simp only [monoTest, ContinuousMap.coe_mk, monoValue, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, letter, raw]
    exact Subtype.coe_ne_coe.mpr hn

private lemma converges_const (c : ℂ) : Converges (fun _ => c) := by
  refine ⟨c, ?_⟩
  have h_ev : ∀ᶠ N : ℕ in atTop, avg (fun _ => c) N = c := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [avg, Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, hN0]
  exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)

private lemma converges_add {x y : Seq} (hx : Converges x) (hy : Converges y) :
    Converges (fun n => x n + y n) := by
  rcases hx with ⟨cx, hcx⟩
  rcases hy with ⟨cy, hcy⟩
  refine ⟨cx + cy, ?_⟩
  have h_eq : avg (fun n => x n + y n) = fun N => avg x N + avg y N := by
    ext N
    simp [avg, Finset.sum_add_distrib, add_div]
  rw [h_eq]
  exact hcx.add hcy

private lemma converges_smul (a : ℂ) {x : Seq} (hx : Converges x) :
    Converges (fun n => a * x n) := by
  rcases hx with ⟨cx, hcx⟩
  refine ⟨a * cx, ?_⟩
  have h_eq : avg (fun n => a * x n) = fun N => a * avg x N := by
    ext N
    simp [avg, ← Finset.mul_sum, mul_div_assoc]
  rw [h_eq]
  exact hcx.const_mul a

private lemma norm_avg_le {x : Seq} {C : ℝ} (hC : 0 ≤ C) (hx : ∀ n : ℤ, ‖x n‖ ≤ C) (N : ℕ) :
    ‖avg x N‖ ≤ C := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [avg, hC]
  · unfold avg
    rw [norm_div, Complex.norm_natCast]
    have hsum : ‖∑ n ∈ Finset.Icc (1 : ℕ) N, x n‖ ≤ N * C := by
      calc ‖∑ n ∈ Finset.Icc (1 : ℕ) N, x n‖
          ≤ ∑ n ∈ Finset.Icc (1 : ℕ) N, ‖x n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) N, C := Finset.sum_le_sum fun n _ => hx n
        _ = (Finset.Icc 1 N).card * C := by simp
        _ = N * C := by simp [Nat.card_Icc, show N + 1 - 1 = N by omega]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by linarith)

private lemma converges_of_uniform_approx {R : ℝ} (z : Word R) (f : C(Word R, ℂ))
    (happrox : ∀ ε > 0, ∃ g : C(Word R, ℂ), (∀ w, ‖f w - g w‖ ≤ ε) ∧ Converges (testSeq g z)) :
    Converges (testSeq f z) := by
  have hcauchy : CauchySeq (avg (testSeq f z)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases happrox (ε / 4) (by linarith) with ⟨g, hfg, cg, hcg⟩
    have hcg_cauchy : CauchySeq (avg (testSeq g z)) := hcg.cauchySeq
    rw [Metric.cauchySeq_iff] at hcg_cauchy
    rcases hcg_cauchy (ε / 4) (by linarith) with ⟨M, hM⟩
    refine ⟨max M 1, fun m hm n hn => ?_⟩
    have hdiff : ∀ K : ℕ, ‖avg (testSeq f z) K - avg (testSeq g z) K‖ ≤ ε / 4 := by
      intro K
      have heq : avg (testSeq f z) K - avg (testSeq g z) K =
          avg (fun k => testSeq f z k - testSeq g z k) K := by
        simp [avg, Finset.sum_sub_distrib, sub_div]
      rw [heq]
      refine norm_avg_le (by linarith) (fun k => hfg (shift k z)) K
    rw [dist_eq_norm]
    have hgm_gn : ‖avg (testSeq g z) m - avg (testSeq g z) n‖ < ε / 4 := by
      simpa [dist_eq_norm] using hM m (le_trans (le_max_left M 1) hm) n (le_trans (le_max_left M 1) hn)
    have htri : ‖(avg (testSeq f z) m - avg (testSeq g z) m) +
        (avg (testSeq g z) m - avg (testSeq g z) n) +
        (avg (testSeq g z) n - avg (testSeq f z) n)‖ ≤
        ‖avg (testSeq f z) m - avg (testSeq g z) m‖ +
        ‖avg (testSeq g z) m - avg (testSeq g z) n‖ +
        ‖avg (testSeq g z) n - avg (testSeq f z) n‖ := norm_add₃_le
    have hsum_eq : (avg (testSeq f z) m - avg (testSeq g z) m) +
        (avg (testSeq g z) m - avg (testSeq g z) n) +
        (avg (testSeq g z) n - avg (testSeq f z) n) =
        avg (testSeq f z) m - avg (testSeq f z) n := by ring
    rw [hsum_eq] at htri
    have h1 := hdiff m
    have h3 : ‖avg (testSeq g z) n - avg (testSeq f z) n‖ ≤ ε / 4 := by
      rw [norm_sub_rev]; exact hdiff n
    linarith
  exact cauchySeq_tendsto_of_complete hcauchy

private lemma monoSubalgebra_converges {R : ℝ} (z : Word R)
    (h : ∀ l : Monomial, Converges (testSeq (monoTest R l) z)) :
    ∀ g ∈ monoSubalgebra R, Converges (testSeq g z) := by
  intro g hg
  change g ∈ monoSpan R at hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨l, rfl⟩
    exact h l
  · have h0 : testSeq (0 : C(Word R, ℂ)) z = fun _ => 0 := rfl
    rw [h0]
    exact converges_const 0
  · intro f₁ f₂ _ _ hf₁ hf₂
    exact converges_add hf₁ hf₂
  · intro a f₁ _ hf₁
    exact converges_smul a hf₁

private instance instCompactSpaceDisk (R : ℝ) : CompactSpace (Disk R) :=
  isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall (0 : ℂ) R)

private lemma all_tests_converge {R : ℝ} (z : Word R)
    (h : ∀ l : Monomial, Converges (testSeq (monoTest R l) z)) :
    ∀ f : C(Word R, ℂ), Converges (testSeq f z) := by
  intro f
  refine converges_of_uniform_approx z f fun ε hε => ?_
  have hdense : (monoSubalgebra R).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (monoSubalgebra R) (monoSubalgebra_separatesPoints R)
  have hf_mem : f ∈ closure (monoSubalgebra R : Set C(Word R, ℂ)) := by
    have : f ∈ (monoSubalgebra R).topologicalClosure := by
      rw [hdense]; trivial
    exact this
  rcases Metric.mem_closure_iff.mp hf_mem ε hε with ⟨g, hg, hdist⟩
  refine ⟨g, ?_, monoSubalgebra_converges z h g hg⟩
  intro w
  exact le_of_lt ((ContinuousMap.norm_coe_le_norm (f - g) w).trans_lt (by simpa [dist_eq_norm] using hdist))

private lemma shift_iterate_shift_one {A : Type*} (n : ℕ) (z : ℤ → A) :
    (shift 1)^[n] (shift 1 z) = shift ((n : ℤ) + 1) z := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext m
    simp only [shift]
    congr 1
    push_cast
    ring

private lemma birkhoffAverage_eq_avg {R : ℝ} (f : C(Word R, ℂ)) (z : Word R) (n : ℕ) :
    birkhoffAverage NNReal (shift 1) f (n + 1) (shift 1 z) = avg (testSeq f z) (n + 1) := by
  simp only [birkhoffAverage, birkhoffSum]
  have hsum : ∑ k ∈ Finset.range (n + 1), f ((shift 1)^[k] (shift 1 z)) =
      ∑ m ∈ Finset.Icc 1 (n + 1), testSeq f z m := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ h; omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨m - 1, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro k _
      rw [shift_iterate_shift_one]
      simp [testSeq]
  rw [hsum, avg, NNReal.smul_def, Algebra.smul_def]
  simp only [NNReal.coe_inv, NNReal.coe_natCast]
  push_cast
  rw [div_eq_inv_mul]

private lemma integral_empirical_eq_avg {R : ℝ} (f : C(Word R, ℂ)) (z : Word R) (n : ℕ) :
    ∫ w, f w ∂(empiricalMeasure (shift 1) (shift 1 z) n) = avg (testSeq f z) (n + 1) := by
  rw [integral_empiricalMeasure_eq_birkhoffaverage]
  exact birkhoffAverage_eq_avg f z n

theorem empirical_of_monomials {R : ℝ} (z : Word R)
    (h : ∀ l : Monomial, Converges (testSeq (monoTest R l) z)) : HasEmpiricalLimit z := by
  haveI : Nonempty (Word R) := ⟨z⟩
  let u : ℕ → ProbabilityMeasure (Word R) :=
    fun n => ⟨empiricalMeasure (shift 1) (shift 1 z) n, inferInstance⟩
  obtain ⟨ν, _, hν⟩ := isCompact_univ.exists_mapClusterPt (u := u) (f := atTop) (by simp)
  rcases mapClusterPt_iff_ultrafilter.mp hν with ⟨U, hU_le, hUν⟩
  refine ⟨(ν : Measure (Word R)), ν.prop, fun f => ?_⟩
  rcases all_tests_converge z h f with ⟨c, hc⟩
  have hc1 : Tendsto (fun n => avg (testSeq f z) (n + 1)) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mpr hc
  have hU_c : Tendsto (fun n => ∫ w, f w ∂(u n : Measure (Word R))) U (𝓝 c) := by
    have heq : (fun n => ∫ w, f w ∂(u n : Measure (Word R))) =
        fun n => avg (testSeq f z) (n + 1) := by
      ext n
      exact integral_empirical_eq_avg f z n
    rw [heq]
    exact hc1.mono_left hU_le
  let f_bcf : Word R →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact f
  have hU_int : Tendsto (fun n => ∫ w, f w ∂(u n : Measure (Word R))) U
      (𝓝 (∫ w, f w ∂(ν : Measure (Word R)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hUν f_bcf
  have hceq : c = ∫ w, f w ∂(ν : Measure (Word R)) := tendsto_nhds_unique hU_c hU_int
  rwa [← hceq]

end StationaryWords.Words.Grids
