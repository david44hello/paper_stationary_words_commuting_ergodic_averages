-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpSample

@[expose] public section
noncomputable section
namespace StationaryWords.Walks.Jumps

open MeasureTheory ProbabilityTheory Filter
open scoped Classical NNReal

/-! Group repeated visits before using independence. Both the variance and
the sub-Gaussian parameter of a sum over sites are its coefficient energy. -/

section Sites
variable {G : Type*}

private lemma fair_center (i : G) :
    (∫ D, sign (D i) ∂fair G) = 0 := by
  have hs : Measurable sign := measurable_of_finite _
  rw [← integral_map (measurable_pi_apply i).aemeasurable hs.aestronglyMeasurable,
    fair_marginal, integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Measure.real, uniformOn_univ]
  simp [sign]

private lemma fair_mgf (i : G) :
    HasSubgaussianMGF (fun D => sign (D i)) 1 (fair G) := by
  have hm : Measurable (fun D : G → Bool => sign (D i)) :=
    (measurable_of_finite sign).comp (measurable_pi_apply i)
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (a := -1) (b := 1) hm.aemeasurable
    (ae_of_all _ fun D => abs_le.mp (abs_sign (D i)).le) (fair_center i)
  convert h using 1
  ext
  norm_num

private lemma site_indep (a : G → ℝ) :
    iIndepFun (fun i D => a i * sign (D i)) (fair G) :=
  iIndepFun_infinitePi (X := fun i b => a i * sign b) (fun _ => measurable_of_finite _)

private lemma site_second_moment (s : Finset G) (a : G → ℝ) :
    (∫ D, (∑ i ∈ s, a i * sign (D i)) ^ 2 ∂fair G) = ∑ i ∈ s, a i ^ 2 := by
  let X (i : G) (D : G → Bool) := a i * sign (D i)
  have hlp (i : G) : MemLp (X i) 2 (fair G) := by
    simpa using ((fair_mgf i).const_mul (a i)).memLp 2
  have hz : (∫ D, (∑ i ∈ s, X i) D ∂fair G) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum s (f := X) (fun i _ => (hlp i).integrable (by norm_num))]
    simp [X, integral_const_mul, fair_center]
  have hsum := IndepFun.variance_sum (s := s) (X := X) (μ := fair G)
    (fun i _ => hlp i) (fun _ _ _ _ hij => (site_indep a).indepFun hij)
  rw [variance_of_integral_eq_zero
    (memLp_finsetSum' s (f := X) (fun i _ => hlp i)).aemeasurable hz] at hsum
  simp only [Finset.sum_apply] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [variance_of_integral_eq_zero (hlp i).aemeasurable
    (by simp [X, integral_const_mul, fair_center])]
  have hsq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
  simp [X, mul_pow, hsq]

private lemma site_tail (s : Finset G) (a : G → ℝ) {C ε : ℝ} (hC : 0 < C)
    (ha : ∑ i ∈ s, a i ^ 2 ≤ C) (he : 0 < ε) :
    (fair G).real {D | ε ≤ |∑ i ∈ s, a i * sign (D i)|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * C)) := by
  let c (i : G) : ℝ≥0 := ⟨a i ^ 2, sq_nonneg _⟩
  have h := HasSubgaussianMGF.sum_of_iIndepFun (site_indep a) (s := s) (c := c)
    (fun i _ => by
      convert (fair_mgf i).const_mul (a i) using 1
      apply NNReal.eq
      change a i ^ 2 = a i ^ 2 * 1
      rw [mul_one])
  have hle : ((∑ i ∈ s, c i : ℝ≥0) : ℝ) ≤ C := by
    rw [NNReal.coe_sum]
    exact ha
  have h' : HasSubgaussianMGF (fun D => ∑ i ∈ s, a i * sign (D i))
      ⟨C, hC.le⟩ (fair G) := by
    refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans ?_⟩
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg t)) (by norm_num)
  rw [two_mul]
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (h'.measure_ge_le he.le)
      (h'.neg.measure_ge_le he.le)))
  intro D hD
  simpa only [Set.mem_union, Set.mem_ofPred_eq, Pi.neg_apply, abs_eq_max_neg, le_max_iff] using hD

end Sites

/-- Each visit in S still has the original denominator N. -/
private def coeff {G : Type*} (p : ℕ → G) (w : ℕ → ℝ) (N : ℕ) (S : Finset ℕ) (i : G) : ℝ :=
  (∑ k ∈ S.filter (fun k => p k = i), w k) / N

private lemma group_sites {G : Type*} (p : ℕ → G) (w : ℕ → ℝ) (N : ℕ)
    (S : Finset ℕ) (s : Finset G) (h : ∀ k ∈ S, p k ∈ s) (D : G → Bool) :
    (∑ k ∈ S, signed p w D k) / N = ∑ i ∈ s, coeff p w N S i * sign (D i) := by
  rw [← Finset.sum_fiberwise_of_maps_to h, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [signed, (Finset.mem_filter.mp hk).2, mul_comm]

/-- A second moment bound gives the two-sided estimate at any two lengths. -/
theorem tail_difference {G : Type*} (p : ℕ → G) (w : ℕ → ℝ) (n m : ℕ)
    {C ε : ℝ} (hC : 0 < C) (he : 0 < ε)
    (h : (∫ D, (sample p w D n - sample p w D m)^2 ∂fair G) ≤ C) :
    (fair G).real {D | ε ≤ |sample p w D n - sample p w D m|} ≤
      2 * Real.exp (-ε^2 / (2*C)) := by
  let S (N : ℕ) := Finset.Icc 1 N
  let s := (S n).image p ∪ (S m).image p
  let a (i : G) := coeff p w n (S n) i - coeff p w m (S m) i
  have eq (D : G → Bool) : sample p w D n - sample p w D m =
      ∑ i ∈ s, a i * sign (D i) := by
    unfold sample mean
    rw [group_sites p w n (S n) s (fun _ hk =>
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)),
        group_sites p w m (S m) s (fun _ hk =>
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))]
    simp only [a, sub_mul, Finset.sum_sub_distrib]
  simp_rw [eq] at h ⊢
  rw [site_second_moment] at h
  exact site_tail s a hC h he

private lemma part_bound {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    {f : ℕ → ℝ} (hf : ∀ k, 1 ≤ k → |f k| ≤ 1) :
    |(∑ k ∈ S, f k) / N| ≤ (S.card : ℝ) / N := by
  rw [abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ k ∈ S, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ S, (1 : ℝ) := Finset.sum_le_sum fun k hk =>
      hf k (Finset.mem_Icc.mp (hS hk)).1
    _ = _ := by simp

/-- The visit fractions sum to at most one, so their common upper bound
also bounds the sum of squares of the retained coefficients. -/
private lemma coeff_energy {G : Type*} {p : ℕ → G} {w : ℕ → ℝ}
    (hw : ∀ k, 1 ≤ k → |w k| ≤ 1) {N : ℕ} (hN : 0 < N)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) {L η : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hvis : ∀ i, ((S.filter fun k => p k = i).card : ℝ) / N * L ≤ η) :
    (∑ i ∈ S.image p, coeff p w N S i ^ 2) ≤ η / L := by
  let r (i : G) := ((S.filter fun k => p k = i).card : ℝ) / N
  have htotal : ∑ i ∈ S.image p, r i ≤ 1 := by
    have hc : S.card ≤ N := by simpa using Finset.card_le_card hS
    unfold r
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image,
        div_le_iff₀ (by positivity : (0 : ℝ) < N), one_mul]
    exact_mod_cast hc
  have hb (i : G) : r i ≤ η / L := (le_div_iff₀ hL).mpr (hvis i)
  calc
    _ ≤ ∑ i ∈ S.image p, r i * (η / L) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : |coeff p w N S i| ≤ r i :=
        part_bound ((Finset.filter_subset _ _).trans hS) hw
      rw [← sq_abs, sq]
      exact mul_le_mul h (h.trans (hb i)) (abs_nonneg _) ((abs_nonneg _).trans h)
    _ = (∑ i ∈ S.image p, r i) * (η / L) := (Finset.sum_mul ..).symm
    _ ≤ η / L := by simpa only [one_mul] using mul_le_mul_of_nonneg_right htotal (div_pos hη hL).le

private lemma retain_large {G : Type*} {p : ℕ → G} {w : ℕ → ℝ}
    (hw : ∀ k, 1 ≤ k → |w k| ≤ 1) {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) {ε : ℝ}
    (hdrop : (((Finset.Icc 1 N) \ S).card : ℝ) / N ≤ ε / 2) (D : G → Bool)
    (hD : ε ≤ |sample p w D N|) :
    ε / 2 ≤ |∑ i ∈ S.image p, coeff p w N S i * sign (D i)| := by
  rw [← group_sites p w N S (S.image p) (fun _ hk => Finset.mem_image_of_mem _ hk)]
  let R := Finset.Icc 1 N \ S
  have hR : |(∑ k ∈ R, signed p w D k) / N| ≤ ε / 2 := by
    refine (part_bound Finset.sdiff_subset ?_).trans hdrop
    intro k hk
    simpa only [signed, abs_mul, abs_sign, one_mul] using hw k hk
  have hsplit : sample p w D N =
      (∑ k ∈ R, signed p w D k) / N + (∑ k ∈ S, signed p w D k) / N := by
    rw [← add_div, Finset.sum_sdiff hS]
    rfl
  rw [hsplit] at hD
  linarith [hD.trans (abs_add_le _ _)]

/-- Light visits give any prescribed exponential rate in the triple logarithm. -/
theorem tail_single {G : Type*} {p : ℕ → G} (hp : Light p) {w : ℕ → ℝ}
    (hw : ∀ n, 1 ≤ n → |w n| ≤ 1) {ε : ℝ} (he : 0 < ε) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, (fair G).real {D | ε ≤ |sample p w D n|} ≤
      2 * Real.exp (-(A:ℝ) * Real.log (Real.log (Real.log (n:ℝ)))) := by
  let η := ε^2 / (8 * ((A : ℝ) + 1))
  have hη : 0 < η := by unfold η; positivity
  let L (n : ℕ) := Real.log (Real.log (Real.log (n : ℝ)))
  have ht : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hp _ (half_pos he) η hη, eventually_gt_atTop (0 : ℕ),
    ht.eventually (eventually_gt_atTop 0)] with n hn hn₀ hL
  obtain ⟨S, hS, hdrop, hvis⟩ := hn
  have hE := coeff_energy (p := p) hw hn₀ hS hL hη hvis
  refine (measureReal_mono ?_).trans
    ((site_tail (S.image p) (coeff p w n S) (div_pos hη hL) hE (half_pos he)).trans ?_)
  · exact fun D hD => retain_large hw hS hdrop D hD
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    calc
      -(ε / 2)^2 / (2 * (η / L n)) = -((A : ℝ) + 1) * L n := by
        unfold η
        field_simp
        ring
      _ ≤ -(A : ℝ) * L n := mul_le_mul_of_nonneg_right (by linarith) hL.le

end StationaryWords.Walks.Jumps
