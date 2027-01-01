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

private lemma measurable_limit_zero {X : Type*} [MeasurableSpace X]
    (F : X → ℕ → ℝ) (hF : ∀ n, Measurable fun x => F x n) :
    MeasurableSet {x | Tendsto (F x) atTop (𝓝 0)} := by
  have he :
      {x | Tendsto (F x) atTop (𝓝 0)} =
        ⋂ k : ℕ, ⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≤ n),
          {x | dist (F x n) 0 < 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion,
      Metric.tendsto_nhds, eventually_atTop]
    constructor
    · intro h k
      exact h _ (by positivity)
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h k
      exact ⟨m, fun n hn => lt_trans (hm n hn) hk⟩
  rw [he]
  refine MeasurableSet.iInter fun k => ?_
  refine MeasurableSet.iUnion fun m => ?_
  refine MeasurableSet.iInter fun n => ?_
  refine MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt ((hF n).dist measurable_const) measurable_const

private lemma measurable_centered_mean (v : Word) (h : ℝ) (N : ℕ) :
    Measurable fun x : Draw × Name =>
      mean (centered (multiply v (forward x.2)) h x.1) N := by
  have hterm (n : ℕ) : Measurable fun x : Draw × Name =>
      centered (multiply v (forward x.2)) h x.1 n := by
    have hz : Measurable fun x : Draw × Name => sign (x.2 (n : ℤ)) :=
      (measurable_of_countable sign).comp
        ((measurable_pi_apply (n : ℤ)).comp measurable_snd)
    simp only [centered, sign_multiply, forward]
    exact (measurable_const.mul hz).mul
      (((measurable_signedBit h n).comp measurable_fst).sub measurable_const)
  unfold mean
  refine Measurable.div ?_ measurable_const
  generalize Finset.Icc 1 N = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (hterm n).add ih

open MeasureTheory.Measure in
private lemma centered_exchange (hl : NoiseLawOfLargeNumbers)
    (ν : Law) [IsProbabilityMeasure ν] {h : ℝ} (hh : h ∈ entropyRange)
    (v : Word) :
    ∀ᵐ s ∂uniforms, ∀ᵐ z ∂ν,
      Tendsto (mean (centered (multiply v (forward z)) h s)) atTop (𝓝 0) := by
  rw [ae_ae_comm]
  · exact Eventually.of_forall fun z => hl h hh (multiply v (forward z))
  · exact measurable_limit_zero
      (fun x : Draw × Name => mean (centered (multiply v (forward x.2)) h x.1))
      (measurable_centered_mean v h)

private def flipResidue (q r : ℕ) (w : Word) : Word :=
  fun n => if n % q = r % q then !(w n) else w n

private lemma sign_neg_letter (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private lemma mean_sub_pair (v w : ℕ → ℝ) (N : ℕ) :
    mean (fun n => v n - w n) N = mean v N - mean w N := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]

private lemma mean_add_pair (v w : ℕ → ℝ) (N : ℕ) :
    mean (fun n => v n + w n) N = mean v N + mean w N := by
  simp only [mean, Finset.sum_add_distrib, add_div]

private lemma mean_half_difference (x y p t : ℕ → ℝ) (c : ℝ) (N : ℕ)
    (he : ∀ n, x n - y n = 2 * (p n - c * t n)) :
    mean p N - c * mean t N = (mean x N - mean y N) / 2 := by
  have hs :
      (∑ n ∈ Finset.Icc 1 N, (x n - y n)) =
        ∑ n ∈ Finset.Icc 1 N, 2 * (p n - c * t n) :=
    Finset.sum_congr rfl fun n _ => he n
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hs
  unfold mean
  rw [← sub_div, hs]
  ring

private lemma progression_error (w : Word) (z : Name) (h : ℝ) (s : Draw)
    (q r : ℕ)
    (h₁ : Tendsto (mean (centered (multiply w (forward z)) h s)) atTop (𝓝 0))
    (h₂ : Tendsto
      (mean (centered (multiply (flipResidue q r w) (forward z)) h s))
      atTop (𝓝 0)) :
    Tendsto (fun N => progression q r (noisy w h s) z N -
      rho h * progression q r w z N) atTop (𝓝 0) := by
  have ht := (h₁.sub h₂).div_const (2 : ℝ)
  rw [sub_zero, zero_div] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  symm
  unfold progression
  apply mean_half_difference
  intro n
  simp only [centered, noisy, sign_multiply, signedBit, forward, flipResidue]
  by_cases hn : n % q = r % q
  · simp only [if_pos hn, sign_neg_letter]
    ring
  · simp [hn]

private def residueShare (q r : ℕ) : ℕ → ℝ :=
  mean fun n => if n % q = r % q then 1 else 0

private def residueOffset (q r n : ℕ) : ℕ :=
  if n % q < r % q then n % q + q else n % q

private lemma residueOffset_step (q r : ℕ) (hq : 0 < q) (n : ℕ) :
    residueOffset q r (n + 1) + (if (n + 1) % q = r % q then q else 0) =
      residueOffset q r n + 1 := by
  have hn := Nat.mod_lt n hq
  have hr := Nat.mod_lt r hq
  have hs : (n + 1) % q = n % q + 1 ∨
      ((n + 1) % q = 0 ∧ n % q + 1 = q) := by
    rw [← Nat.mod_add_mod]
    by_cases he : n % q + 1 = q
    · right
      simp [he]
    · left
      exact Nat.mod_eq_of_lt (by omega)
  unfold residueOffset
  split_ifs <;> omega

private lemma residue_sum_identity (q r : ℕ) (hq : 0 < q) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, if n % q = r % q then (1 : ℝ) else 0) *
        (q : ℝ) + (residueOffset q r N : ℝ) =
      (residueOffset q r 0 : ℝ) + (N : ℝ) := by
  have hstep (n : ℕ) :
      (residueOffset q r (n + 1) : ℝ) +
          (if (n + 1) % q = r % q then (1 : ℝ) else 0) * (q : ℝ) =
        (residueOffset q r n : ℝ) + 1 := by
    have hs := residueOffset_step q r hq n
    split_ifs at hs ⊢ <;>
      simp only [one_mul, zero_mul, add_zero] at hs ⊢ <;>
      exact_mod_cast hs
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hi : Finset.Icc 1 (N + 1) =
        insert (N + 1) (Finset.Icc 1 N) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hi, Finset.sum_insert (by simp)]
    push_cast
    linarith only [ih, hstep N]

private lemma residueShare_tendsto (q r : ℕ) (hq : 0 < q) :
    Tendsto (residueShare q r) atTop (𝓝 (1 / (q : ℝ))) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hm.le.trans (by exact_mod_cast hn)
  have htop : Tendsto (fun N : ℕ => (2 * (q : ℝ)) / (N : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hoff : Tendsto (fun N : ℕ => (residueOffset q r N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds htop (fun n => by positivity) ?_
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hu : residueOffset q r n ≤ 2 * q := by
      have hn := Nat.mod_lt n hq
      unfold residueOffset
      split <;> omega
    exact_mod_cast hu
  have hzero : Tendsto (fun N : ℕ => (residueOffset q r 0 : ℝ) / (N : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have ht : Tendsto (fun N : ℕ =>
      (1 + (residueOffset q r 0 : ℝ) / (N : ℝ) -
        (residueOffset q r N : ℝ) / (N : ℝ)) / (q : ℝ))
      atTop (𝓝 (1 / (q : ℝ))) := by
    simpa only [add_zero, sub_zero] using
      (((hone.add hzero).sub hoff).div_const (q : ℝ))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  unfold residueShare mean
  field_simp
  linarith only [residue_sum_identity q r hq N]

private lemma residue_bounds (w : Word) (z : Name) (q r N : ℕ) (hN : 0 < N) :
    (0 ≤ residueShare q r N - progression q r w z N ∧
      residueShare q r N - progression q r w z N ≤ 1 - correlation w z N) ∧
    (0 ≤ residueShare q r N + progression q r w z N ∧
      residueShare q r N + progression q r w z N ≤ 1 + correlation w z N) := by
  let t : ℕ → ℝ := fun n => sign (w n) * sign (z n)
  let d : ℕ → ℝ := fun n => if n % q = r % q then 1 else 0
  let p : ℕ → ℝ := fun n => if n % q = r % q then t n else 0
  have hb (n : ℕ) :
      (0 ≤ d n - p n ∧ d n - p n ≤ 1 - t n) ∧
      (0 ≤ d n + p n ∧ d n + p n ≤ 1 + t n) := by
    have ht : -1 ≤ t n ∧ t n ≤ 1 :=
      abs_le.mp (by simp [t, abs_mul])
    dsimp only [d, p]
    split_ifs <;> constructor <;> constructor <;> linarith only [ht.1, ht.2]
  have hcomp (x y : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n ∧ x n ≤ y n) :
      0 ≤ mean x N ∧ mean x N ≤ mean y N := by
    constructor
    · rw [← mean_const hN 0]
      exact mean_mono (fun n _ => (hx n).1) N
    · exact mean_mono (fun n _ => (hx n).2) N
  have hsub := hcomp (fun n => d n - p n) (fun n => 1 - t n)
    (fun n => (hb n).1)
  have hadd := hcomp (fun n => d n + p n) (fun n => 1 + t n)
    (fun n => (hb n).2)
  rw [mean_sub_pair d p N, mean_sub_pair (fun _ => 1) t N,
    mean_const hN] at hsub
  rw [mean_add_pair d p N, mean_add_pair (fun _ => 1) t N,
    mean_const hN] at hadd
  exact ⟨hsub, hadd⟩

private lemma transfer_extremes {f g U L : ℕ → ℝ} {b : ℝ}
    (hf : Extremes f 1)
    (hfbd : ∀ᶠ n in atTop, |f n| ≤ 1)
    (hU : Tendsto U atTop (𝓝 b))
    (hL : Tendsto L atTop (𝓝 (-b)))
    (hb : ∀ᶠ n in atTop,
      g n ≤ U n ∧ L n ≤ g n ∧
      U n - g n ≤ 1 - f n ∧ g n - L n ≤ 1 + f n) :
    Extremes g b := by
  change sInf {x : ℝ | ∀ᶠ n in atTop, f n ≤ x} = 1 ∧
    sSup {x : ℝ | ∀ᶠ n in atTop, x ≤ f n} = -1 at hf
  have fupper (x : ℝ) (hx : ∀ᶠ n in atTop, f n ≤ x) : 1 ≤ x := by
    rw [← hf.1]
    refine csInf_le ?_ hx
    refine ⟨-1, ?_⟩
    intro y hy
    change ∀ᶠ n in atTop, f n ≤ y at hy
    obtain ⟨n, hn, hn'⟩ := (hfbd.and hy).exists
    exact (abs_le.mp hn).1.trans hn'
  have flower (x : ℝ) (hx : ∀ᶠ n in atTop, x ≤ f n) : x ≤ -1 := by
    rw [← hf.2]
    refine le_csSup ?_ hx
    refine ⟨1, ?_⟩
    intro y hy
    change ∀ᶠ n in atTop, y ≤ f n at hy
    obtain ⟨n, hn, hn'⟩ := (hfbd.and hy).exists
    exact hn'.trans (abs_le.mp hn).2
  have upper (x : ℝ) (hx : ∀ᶠ n in atTop, g n ≤ x) : b ≤ x := by
    by_contra! h
    obtain ⟨y, hxy, hyb⟩ := exists_between h
    have hle : 1 ≤ 1 + x - y := by
      apply fupper
      filter_upwards [hb, hx, (tendsto_order.1 hU).1 y hyb] with n hn hg hu
      linarith only [hn.2.2.1, hg, hu]
    linarith
  have lower (x : ℝ) (hx : ∀ᶠ n in atTop, x ≤ g n) : x ≤ -b := by
    by_contra! h
    obtain ⟨y, hby, hyx⟩ := exists_between h
    have hle : x - y - 1 ≤ -1 := by
      apply flower
      filter_upwards [hb, hx, (tendsto_order.1 hL).2 y hby] with n hn hg hl
      linarith only [hn.2.2.2, hg, hl]
    linarith
  have upper_ev (x : ℝ) (hx : b < x) : ∀ᶠ n in atTop, g n ≤ x := by
    filter_upwards [hb, (tendsto_order.1 hU).2 x hx] with n hn hu
    exact hn.1.trans hu.le
  have lower_ev (x : ℝ) (hx : x < -b) : ∀ᶠ n in atTop, x ≤ g n := by
    filter_upwards [hb, (tendsto_order.1 hL).1 x hx] with n hn hl
    exact hl.le.trans hn.2.1
  have hbb : BddBelow {x : ℝ | ∀ᶠ n in atTop, g n ≤ x} :=
    ⟨b, fun x hx => upper x hx⟩
  have hba : BddAbove {x : ℝ | ∀ᶠ n in atTop, x ≤ g n} :=
    ⟨-b, fun x hx => lower x hx⟩
  change sInf {x : ℝ | ∀ᶠ n in atTop, g n ≤ x} = b ∧
    sSup {x : ℝ | ∀ᶠ n in atTop, x ≤ g n} = -b
  constructor
  · refine le_antisymm ?_
      (le_csInf ⟨b + 1, upper_ev _ (by linarith)⟩ (fun x hx => upper x hx))
    by_contra! h
    obtain ⟨x, hx, hx'⟩ := exists_between h
    exact (not_le_of_gt hx') (csInf_le hbb (upper_ev x hx))
  · refine le_antisymm
      (csSup_le ⟨-b - 1, lower_ev _ (by linarith)⟩ (fun x hx => lower x hx)) ?_
    by_contra! h
    obtain ⟨x, hx, hx'⟩ := exists_between h
    exact (not_le_of_gt hx) (le_csSup hba (lower_ev x hx'))

private lemma noisy_progression_extremes (w : Word) (z : Name)
    {h : ℝ} (hh : h ∈ entropyRange) (s : Draw)
    (q r : ℕ) (hq : 1 ≤ q)
    (hz : Extremes (correlation w z) 1)
    (he : Tendsto (fun N => progression q r (noisy w h s) z N -
      rho h * progression q r w z N) atTop (𝓝 0)) :
    Extremes (progression q r (noisy w h s) z) (rho h / q) := by
  have hr := rho_mem hh
  have hd := residueShare_tendsto q r hq
  have hsc : Tendsto (fun N => rho h * residueShare q r N)
      atTop (𝓝 (rho h / (q : ℝ))) := by
    simpa only [← mul_div_assoc, mul_one] using hd.const_mul (rho h)
  have hU := he.add hsc
  have hL := he.sub hsc
  rw [zero_add] at hU
  rw [zero_sub] at hL
  refine transfer_extremes hz ?_ hU hL ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact correlation_bound w z hN
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    obtain ⟨⟨hd0, hd1⟩, ⟨ha0, ha1⟩⟩ := residue_bounds w z q r N hN
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith only [mul_nonneg hr.1 hd0]
    · linarith only [mul_nonneg hr.1 ha0]
    · linarith only [mul_nonneg (sub_nonneg.mpr hr.2) hd0, hd1]
    · linarith only [mul_nonneg (sub_nonneg.mpr hr.2) ha0, ha1]

theorem proveNoiseCorrelations : targetNoiseCorrelations := by
  intro hl ν w hν hw h hh
  letI : IsProbabilityMeasure ν := hν
  have hfull := centered_exchange hl ν hh w
  have hflip : ∀ᵐ s ∂uniforms, ∀ q r : ℕ, ∀ᵐ z ∂ν,
      Tendsto (mean (centered (multiply (flipResidue q r w) (forward z)) h s))
        atTop (𝓝 0) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun r => ?_
    exact centered_exchange hl ν hh (flipResidue q r w)
  filter_upwards [hfull, hflip] with s hs hs'
  have hall : ∀ᵐ z ∂ν, ∀ q r : ℕ,
      Tendsto (mean (centered (multiply (flipResidue q r w) (forward z)) h s))
        atTop (𝓝 0) := by
    exact ae_all_iff.2 fun q => ae_all_iff.2 (hs' q)
  filter_upwards [hw, hs, hall] with z hz h₁ h₂
  have hp (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
      Extremes (progression q r (noisy w h s) z) (rho h / q) := by
    exact noisy_progression_extremes w z hh s q r hq hz
      (progression_error w z h s q r h₁ (h₂ q r))
  constructor
  · have hmod (n : ℕ) : n % 1 = 0 := by
      have hn := Nat.mod_lt n (by decide : 0 < 1)
      omega
    simpa only [progression, correlation, hmod, if_true, Nat.cast_one,
      div_one] using hp 1 (by decide) 0
  · exact hp

end StationaryWords.Walks.DistanceProof
