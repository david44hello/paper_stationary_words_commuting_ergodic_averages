-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PolyPhase
public import StationaryWords.PolyWindow
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Poly
open Filter MeasureTheory Finset
open scoped BigOperators ComplexConjugate

def term (f : Word → ℝ) (x : Word) (P : Polynomial ℝ) (n : ℕ) : ℂ :=
  (f (S^[n+1] x) : ℂ) * Walks.phase P (n+1)

def total (f : Word → ℝ) (x : Word) (P : Polynomial ℝ) (N : ℕ) : ℂ :=
  𝔼 n ∈ range N, term f x P n

lemma term_norm (f : Word → ℝ) (x : Word) (P : Polynomial ℝ) (n : ℕ) :
    ‖term f x P n‖ = ‖f (S^[n+1] x)‖ := by
  rw [term, norm_mul, Complex.norm_real, phase_norm, mul_one]

lemma term_pair (f : Word → ℝ) (x : Word) (P : Polynomial ℝ) (n j k : ℕ) :
    term f x P (n+j) * conj (term f x P (n+k)) =
      term (pair f j k) x (diff P j k) n := by
  simp only [term, pair, show n+j+1 = n+1+j by omega, show n+k+1 = n+1+k by omega,
    ← Function.iterate_add_apply, ← phase_diff, Complex.ofReal_mul, map_mul,
    Complex.conj_ofReal]
  rw [add_comm j (n+1), add_comm k (n+1)]
  ring

lemma total_zero_degree (f : Word → ℝ) (x : Word) {P : Polynomial ℝ} (N : ℕ)
    (hP : P.natDegree ≤ 0) : ‖total f x P N‖ = |timeAvg f x N| := by
  simp only [total, term, phase_const hP, ← expect_mul, norm_mul, phase_norm, mul_one,
    timeAvg, ← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs]

lemma total_center (f : Word → ℝ) (x : Word) (P : Polynomial ℝ) {N : ℕ} (hN : 0 < N)
    (c : ℝ) : ‖total f x P N‖ ≤ ‖total (fun y => f y - c) x P N‖ + |c| := by
  have he : total f x P N = total (fun y => f y - c) x P N +
      𝔼 n ∈ range N, (c : ℂ) * Walks.phase P (n+1) := by
    rw [total, total, ← expect_add_distrib]
    refine expect_congr rfl fun n _ => ?_
    simp only [term, Complex.ofReal_sub]
    ring
  rw [he]
  refine (norm_add_le ..).trans (add_le_add le_rfl ((avg_norm_bound _ _).trans ?_))
  apply expect_le (nonempty_range_iff.mpr hN.ne')
  intro n _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, phase_norm, mul_one]

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {x : ι → Word} {ν : Law}

lemma centered (ν : Law) {f : Word → ℝ} (hf : Cylinder f) :
    (∫ y, f y - (∫ z, f z ∂(ν : Measure Word)) ∂(ν : Measure Word)) = 0 := by
  rw [integral_sub (hf.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
  simp

lemma total_block {t : Finset ℕ} (ht : t.Nonempty) {f : Word → ℝ} {N : ℕ} (hN : 0 < N)
    {x : Word} {P : Polynomial ℝ} {δ : ℝ}
    (hb : (𝔼 j ∈ t, 𝔼 k ∈ t, |moment ν f j k|) < δ)
    (hp : ∀ j ∈ t, ∀ k ∈ t,
      ‖total (pair f j k) x (diff P j k) N‖ ≤ |moment ν f j k| + δ) :
    ‖𝔼 n ∈ range N, 𝔼 j ∈ t, term f x P (n+j)‖ ^ 2 < δ + δ := by
  have hb' := block_sq_bound (nonempty_range_iff.mpr hN.ne') t (term f x P)
  simp only [term_pair] at hb'
  refine hb'.trans_lt (lt_of_le_of_lt (b :=
    𝔼 j ∈ t, 𝔼 k ∈ t, (|moment ν f j k| + δ)) ?_ ?_)
  · exact expect_le_expect fun j hj => expect_le_expect fun k hk => hp j hj k hk
  · simp only [expect_add_distrib, expect_const ht]
    exact add_lt_add_left hb _

/-- Uniform polynomial cancellation for every centered cylinder. The interval
length, initial point, and coefficients can all vary along the same filter. -/
theorem cancellation (hs : Stationary ν) (hw : WeakMixing ν)
    (hN : Tendsto N l atTop) (hx : Patterns l N x ν)
    (d : ℕ) {f : Word → ℝ} (hf : Cylinder f) (h0 : (∫ y, f y ∂(ν : Measure Word)) = 0)
    (P : ι → Polynomial ℝ) (hP : ∀ i, (P i).natDegree ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ‖total f (x i) (P i) (N i)‖ < ε := by
  induction d generalizing f P ε with
  | zero =>
    have h := hx.cylinder hs hf
    rw [h0] at h
    filter_upwards [Metric.tendsto_nhds.mp h ε hε] with i hi
    rwa [total_zero_degree _ _ _ (hP i), ← Real.norm_eq_abs, ← dist_zero_right]
  | succ d ih =>
    let δ := (ε / 2)^2 / 2
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨t, ht, hb⟩ := small_block hw hf.cont h0 hδ
    -- Fix the block before applying the lower degree estimate to each centered pair.
    have hp : ∀ᶠ i in l, ∀ j ∈ t, ∀ k ∈ t,
        ‖total (pair f j k) (x i) (diff (P i) j k) (N i)‖ ≤ |moment ν f j k| + δ := by
      refine t.eventually_all.mpr fun j _ => t.eventually_all.mpr fun k _ => ?_
      let g := pair f j k
      let c := moment ν f j k
      have hg : Cylinder g := hf.pair j k
      have hh := ih (hg.sub c) (centered ν hg) (fun i => diff (P i) j k)
        (fun i => diff_degree (hP i) j k) δ hδ
      filter_upwards [hh, hN.eventually (eventually_gt_atTop 0)] with i hi hn
      refine (total_center g _ _ hn c).trans ?_
      rw [add_comm |moment ν f j k|]
      exact add_le_add hi.le le_rfl
    obtain ⟨C,hC⟩ := (isCompact_range hf.cont).isBounded.exists_norm_le
    let v := fun i => term f (x i) (P i)
    have hv (i : ι) (n : ℕ) : ‖v i n‖ ≤ C := by
      rw [show v i n = term f (x i) (P i) n from rfl, term_norm]
      exact hC _ ⟨_, rfl⟩
    filter_upwards [hp, block_error hN v hv ht (half_pos hε),
      hN.eventually (eventually_gt_atTop 0)] with i hi he hn
    let b := 𝔼 n ∈ range (N i), 𝔼 j ∈ t, v i (n+j)
    let a := total f (x i) (P i) (N i)
    have hb' : ‖b‖ ^ 2 < δ + δ := total_block ht hn hb hi
    have hsmall : ‖b‖ < ε / 2 := by
      unfold δ at hb'
      nlinarith
    have he' : ‖b - a‖ ≤ ε / 2 := he
    change ‖a‖ < ε
    have ha := norm_sub_le b (b-a)
    rw [sub_sub_cancel] at ha
    linarith

end StationaryWords.Shift.Poly
