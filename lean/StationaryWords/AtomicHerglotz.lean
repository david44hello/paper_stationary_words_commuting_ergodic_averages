-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.AtomicSpectrum
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset
open scoped ENNReal ComplexConjugate

private theorem atom_sep (i j : ℕ) (h : i ≠ j) :
    ∃ w : Circle, (w : ℂ)^i ≠ (w : ℂ)^j := by
  have h0 : (i : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  let a := Real.pi / ((i : ℝ) - j)
  refine ⟨Circle.exp a, ?_⟩
  intro he
  have h1 : Circle.exp (i • a) = Circle.exp (j • a) := by
    rw [Circle.exp_nsmul, Circle.exp_nsmul]
    apply Subtype.ext
    simpa only [Circle.coe_pow] using he
  have h2 : Circle.exp Real.pi = 1 := by
    rw [show Real.pi = i • a - j • a by
      rw [nsmul_eq_mul, nsmul_eq_mul, ← sub_mul]; exact (mul_div_cancel₀ _ h0).symm,
      Circle.exp_sub, h1, div_self']
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h2
  have h3 : (2:ℝ)*n = 1 := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    linarith
  have : (2:ℤ)*n = 1 := by exact_mod_cast h3
  omega

private theorem atom_orth (μ : Measure Circle) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (i j : ℕ) :
    (∫ z : Circle, (z : ℂ)^i * conj ((z : ℂ)^j) ∂μ) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    simp [-map_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
  obtain ⟨w, hw⟩ := atom_sep i j he
  let f (z : Circle) := (z : ℂ)^i * conj ((z : ℂ)^j)
  have hne : f w ≠ 1 := by
    intro hn
    have h0 : (w : ℂ)^j * conj ((w : ℂ)^j) = 1 := by
      simp [-map_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
    exact hw (mul_right_cancel₀ (right_ne_zero_of_mul (h0 ▸ one_ne_zero)) (hn.trans h0.symm))
  have hmul (z : Circle) : f (w*z) = f w * f z := by
    unfold f
    rw [Circle.coe_mul, mul_pow, mul_pow, map_mul]; ring
  have h := integral_mul_left_eq_self (μ := μ) f w
  simp only [hmul, integral_const_mul] at h
  simp only [he, ↓reduceIte]
  exact (mul_eq_zero.mp (show (f w - 1) * (∫ z, f z ∂μ) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)

private def atomCorr (ν : Law) (i j : ℤ) : ℂ :=
  ∫ x : Word, (sign (x i) : ℂ) * (sign (x j) : ℂ) ∂(ν : Measure Word)

private theorem atomCorr_shift {ν : Law} (h : Stationary ν) (n : ℕ) (j : ℤ) :
    atomCorr ν n ((n : ℤ)+j) = atomCorr ν 0 j := by
  let f (x : Word) := (sign (x 0) : ℂ) * (sign (x j) : ℂ)
  have hf : Continuous f := by
    have hs : Continuous sign := continuous_of_discreteTopology
    unfold f; fun_prop
  have he := integral_map (μ := (ν : Measure Word))
    (h.iterate n).measurable.aemeasurable hf.aestronglyMeasurable
  rw [(h.iterate n).map_eq] at he
  simpa only [f, atomic_iterate, add_zero, atomCorr] using he.symm

/-- Expected squared norm of a finite Fourier sum under the stationary law. -/
private def atomMass (ν : Law) (N : ℕ) (z : Circle) : ℝ :=
  ∫ x : Word, ‖∑ i ∈ range N, (sign (x i) : ℂ) * (z : ℂ)^i‖^2 ∂(ν : Measure Word)

private theorem atomMass_nn (ν : Law) (N : ℕ) (z : Circle) : 0 ≤ atomMass ν N z :=
  integral_nonneg (fun _ => sq_nonneg _)

private theorem atomMass_expand (ν : Law) (N : ℕ) (z : Circle) :
    (atomMass ν N z : ℂ) = ∑ i ∈ range N, ∑ j ∈ range N,
      atomCorr ν i j * ((z : ℂ)^i * conj ((z : ℂ)^j)) := by
  let f (i j : ℕ) (x : Word) := ((sign (x i) : ℂ) * (sign (x j) : ℂ)) *
    ((z : ℂ)^i * conj ((z : ℂ)^j))
  have hi (i j : ℕ) : Integrable (f i j) (ν : Measure Word) := by
    have hs : Continuous sign := continuous_of_discreteTopology
    have hc : Continuous (f i j) := by unfold f; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold atomMass
  rw [← integral_complex_ofReal]
  trans ∫ x, ∑ i ∈ range N, ∑ j ∈ range N, f i j x ∂(ν : Measure Word)
  · apply integral_congr_ae
    filter_upwards with x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [f, map_mul, Complex.conj_ofReal]
    ring
  · rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    refine sum_congr rfl fun j _ => ?_
    exact integral_mul_const _ _

private def atomHaarSet : TopologicalSpace.PositiveCompacts Circle :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

private def atomHaar : Measure Circle := Measure.haarMeasure atomHaarSet

private instance : IsProbabilityMeasure atomHaar :=
  ⟨Measure.haarMeasure_self (K₀ := atomHaarSet)⟩

private instance : atomHaar.IsMulLeftInvariant := by unfold atomHaar; infer_instance

private theorem atomMass_cont (ν : Law) (N : ℕ) : Continuous (atomMass ν N) := by
  have h : Continuous (fun z => (atomMass ν N z : ℂ)) := by
    simp only [atomMass_expand]
    fun_prop
  exact Complex.continuous_re.comp h

/-- Orthogonality leaves precisely the pairs of indices at distance d. -/
private theorem atomMass_moment (ν : Law) (hν : Stationary ν) (N d : ℕ) :
    (∫ z : Circle, (atomMass ν N z : ℂ) * (z : ℂ)^d ∂atomHaar) =
      ((N-d : ℕ) : ℂ) * atomCorr ν 0 d := by
  let f (i j : ℕ) (z : Circle) :=
    atomCorr ν i j * ((z : ℂ)^(i+d) * conj ((z : ℂ)^j))
  have hi (i j : ℕ) : Integrable (f i j) atomHaar := by
    have hc : Continuous (f i j) := by unfold f; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z : Circle) : (atomMass ν N z : ℂ) * (z : ℂ)^d =
      ∑ i ∈ range N, ∑ j ∈ range N, f i j z := by
    rw [atomMass_expand, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold f; rw [pow_add]; ring
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  have hint (i : ℕ) : (∫ z, ∑ j ∈ range N, f i j z ∂atomHaar) =
      if i+d < N then atomCorr ν 0 d else 0 := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    simp only [f, integral_const_mul, atom_orth, mul_ite, mul_one, mul_zero,
      sum_ite_eq, Finset.mem_range, Nat.cast_add, atomCorr_shift hν]
  simp only [hint]
  have hf : (range N).filter (fun i => i+d < N) = range (N-d) := by
    ext i; simp; omega
  rw [← sum_filter, hf, sum_const, card_range, nsmul_eq_mul]

private def atomSpecMeasure (ν : Law) (N : ℕ) : Measure Circle :=
  atomHaar.withDensity fun z => ENNReal.ofReal ((N : ℝ)⁻¹ * atomMass ν N z)

private theorem atomSpec_moment (ν : Law) (hν : Stationary ν) (N d : ℕ) :
    (∫ z : Circle, (z : ℂ)^d ∂atomSpecMeasure ν N) =
      (N : ℂ)⁻¹ * (((N-d : ℕ) : ℂ) * atomCorr ν 0 d) := by
  unfold atomSpecMeasure
  have hm : Measurable (fun z => ENNReal.ofReal ((N : ℝ)⁻¹ * atomMass ν N z)) :=
    (measurable_const.mul (atomMass_cont ν N).measurable).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul (μ := atomHaar) hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun z : Circle => (z : ℂ)^d)]
  have hn (z) : 0 ≤ (N : ℝ)⁻¹ * atomMass ν N z :=
    mul_nonneg (by positivity) (atomMass_nn _ _ _)
  simp only [ENNReal.toReal_ofReal (hn _), Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc, integral_const_mul,
    atomMass_moment ν hν]

private theorem atomCorr_zero (ν : Law) : atomCorr ν 0 0 = 1 := by
  have he (x : Word) : (sign (x 0) : ℂ) * (sign (x 0) : ℂ) = 1 := by
    cases hx : x 0 <;> norm_num [sign]
  simp only [atomCorr, he, integral_const, probReal_univ, one_smul]

private theorem atomSpec_prob (ν : Law) (hν : Stationary ν) (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (atomSpecMeasure ν N) := by
  have hi := atomSpec_moment ν hν N 0
  simp only [pow_zero, integral_const, Complex.real_smul, mul_one, Nat.sub_zero,
    Nat.cast_zero, atomCorr_zero, inv_mul_cancel₀ (show (N : ℂ) ≠ 0 by positivity)] at hi
  have hi' : (atomSpecMeasure ν N).real Set.univ = 1 := by
    simpa using congrArg Complex.re hi
  constructor
  change ((atomSpecMeasure ν N) Set.univ).toReal = 1 at hi'
  exact (ENNReal.toReal_eq_one_iff _).mp hi'

private theorem atomSpec_limit (ν : Law) (hν : Stationary ν) (d : ℕ) :
    Tendsto (fun N => ∫ z : Circle, (z : ℂ)^d ∂atomSpecMeasure ν N)
      atTop (𝓝 (atomCorr ν 0 d)) := by
  have hi : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_inv, Complex.norm_natCast]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => (1 - (N : ℂ)⁻¹ * d) * atomCorr ν 0 d)
      atTop (𝓝 (atomCorr ν 0 d)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub (hi.mul_const (d : ℂ))).mul_const
      (atomCorr ν 0 d)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop d] with N hN
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hN).ne'
  rw [atomSpec_moment ν hν, Nat.cast_sub hN.le, ← mul_assoc, mul_sub, inv_mul_cancel₀ hN']

private theorem atomCorr_neg (ν : Law) (hν : Stationary ν) (n : ℕ) :
    atomCorr ν 0 (-(n : ℤ)) = conj (atomCorr ν 0 n) := by
  rw [← atomCorr_shift hν n (-(n : ℤ)), add_neg_cancel]
  unfold atomCorr
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul, Complex.conj_ofReal, mul_comm]

/-- Herglotz for stationary signs via weak limits of normalized Fourier densities. -/
theorem atomic_herglotz (ν : Law) (hν : Stationary ν) :
    ∃ ρ : ProbabilityMeasure Circle, ∀ j : ℤ,
      (∫ t : Circle, (t : ℂ) ^ j ∂(ρ : Measure Circle)) =
      ∫ x : Word, (sign (x 0) : ℂ) * (sign (x j) : ℂ) ∂(ν : Measure Word) := by
  let P (n : ℕ) : ProbabilityMeasure Circle :=
    ⟨atomSpecMeasure ν (n+1), atomSpec_prob ν hν _ (Nat.succ_pos _)⟩
  obtain ⟨ρ, u, hu, ht⟩ := CompactSpace.tendsto_subseq P
  have hmono : Tendsto (fun n => u n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) hu.tendsto_atTop
  have hnat (d : ℕ) : (∫ z : Circle, (z : ℂ)^d ∂(ρ : Measure Circle)) = atomCorr ν 0 d := by
    let f : C(Circle, ℂ) := ⟨fun z => (z : ℂ)^d, by fun_prop⟩
    have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
      (BoundedContinuousFunction.mkOfCompact f)
    exact tendsto_nhds_unique hi ((atomSpec_limit ν hν d).comp hmono)
  refine ⟨ρ, fun j => ?_⟩
  change _ = atomCorr ν 0 j
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · simpa only [zpow_natCast] using hnat n
  · rw [atomCorr_neg ν hν, ← hnat n, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with z
    rw [zpow_neg, zpow_natCast, ← Circle.coe_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

end StationaryWords.Shift
