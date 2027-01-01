-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks

@[expose] public section
noncomputable section
namespace StationaryWords.Walks.DistanceProof

open MeasureTheory Filter Topology

universe u

/-! ## Theorem 4.6. Polynomial phases and closure

We use the last sentence of Theorem 4.2 on typical scenery samples. This
also works simultaneously for the uncountable family of real polynomials.
-/

/-- The Birkhoff input needed here is genericity for the one specified law. -/
def TypicalNames (ν : Law) : Prop :=
  ∀ᵐ z ∂ν, Generic (forward z) ν

def ZeroTests (ν : Law) (b : ℕ → ℂ) : Prop :=
  ∀ᵐ z ∂ν, Tendsto (tested b z) atTop (𝓝 0)

theorem phase_norm (P : Polynomial ℝ) (n : ℕ) : ‖phase P n‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem phase_limit {z : Name} (hz : PolyCancellation (forward z)) (P : Polynomial ℝ) :
    Tendsto (tested (phase P) z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hz P.natDegree ε hε] with N hN
  rw [dist_zero_right]
  simpa only [tested, complexWord, forward, mul_comm (phase P _)] using hN P le_rfl

theorem bounded_phaseSum {b : ℕ → ℂ} (hb : PhaseSum b) : BoundedWord b := by
  obtain ⟨m, c, P, he⟩ := hb
  refine ⟨∑ i, ‖c i‖, fun n hn => ?_⟩
  rw [he n hn]
  exact (norm_sum_le _ _).trans (by simp [phase_norm])

theorem tested_sum {I : Type*} [Fintype I] (c : I → ℂ) (v : I → ℕ → ℂ) (b : ℕ → ℂ)
    (he : ∀ n, 1 ≤ n → b n = ∑ i, c i * v i n) (z : Name) (N : ℕ) :
    tested b z N = ∑ i, c i * tested (v i) z N := by
  simp only [tested, complexMean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [he n (Finset.mem_Icc.mp hn).1, Finset.sum_mul]
  simp [mul_assoc]

theorem tested_sum_zero {I : Type*} [Fintype I] {ν : Law} (c : I → ℂ) (v : I → ℕ → ℂ) (b : ℕ → ℂ)
    (he : ∀ n, 1 ≤ n → b n = ∑ i, c i * v i n) (hv : ∀ i, ZeroTests ν (v i)) :
    ZeroTests ν b := by
  filter_upwards [ae_all_iff.mpr hv] with z hz
  have ht := tendsto_finsetSum (s := Finset.univ) (fun i _ => (hz i).const_mul (c i))
  simp only [mul_zero, Finset.sum_const_zero] at ht
  exact ht.congr (fun N => (tested_sum c v b he z N).symm)

theorem phaseSum_zero {ν : Law} (ht : TypicalNames ν)
    (hc : ∀ w, Generic w ν → PolyCancellation w) {b : ℕ → ℂ} (hb : PhaseSum b) :
    ZeroTests ν b := by
  obtain ⟨m, c, P, he⟩ := hb
  apply tested_sum_zero c (fun i => phase (P i)) b he
  exact fun i => ht.mono fun z hz => phase_limit (hc _ hz) (P i)

theorem tested_gap (b c : ℕ → ℂ) (z : Name) (N : ℕ) :
    ‖tested b z N - tested c z N‖ ≤ mean (fun n => ‖b n - c n‖) N := by
  unfold tested complexMean mean
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  simp [← sub_mul]

theorem gap_bounded {b c : ℕ → ℂ} (hb : BoundedWord b) (hc : BoundedWord c) :
    atTop.IsBoundedUnder (· ≤ ·) (mean fun n => ‖b n - c n‖) := by
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  refine ⟨B+C, ?_⟩
  change ∀ᶠ N : ℕ in atTop, mean (fun n => ‖b n - c n‖) N ≤ B+C
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hle (n : ℕ) (hn : 1 ≤ n) : ‖b n - c n‖ ≤ B+C :=
    (norm_sub_le _ _).trans (add_le_add (hb n hn) (hc n hn))
  exact (mean_mono hle N).trans_eq (mean_const hN _)

theorem zeroTests_closed {ν : Law} {b : ℕ → ℂ} (hb : BoundedWord b)
    {bs : ℕ → ℕ → ℂ} (hbs : ∀ j, BoundedWord (bs j)) (hz : ∀ j, ZeroTests ν (bs j))
    (hd : Tendsto (fun j => dOne b (bs j)) atTop (𝓝 0)) : ZeroTests ν b := by
  filter_upwards [ae_all_iff.mpr hz] with z h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists
  have hdj := eventually_lt_of_limsup_lt hj (gap_bounded hb (hbs j))
  filter_upwards [hdj, Metric.tendsto_nhds.mp (h j) (ε/2) (half_pos hε)] with N hN hN'
  refine (dist_triangle _ (tested (bs j) z N) _).trans_lt ?_
  rw [dist_eq_norm]
  exact (add_lt_add ((tested_gap b (bs j) z N).trans_lt hN) hN').trans_eq (add_halves ε)

theorem good_of_zero {ν : Law} {b : ℕ → ℂ} (hb : BoundedWord b) (hz : ZeroTests ν b) :
    Good ν b :=
  ⟨hb, hz.mono fun _ h => ⟨0, h⟩⟩

theorem goodClass_of_trajectories {ν : Law} (ht : TypicalNames ν)
    (hc : ∀ w, Generic w ν → PolyCancellation w)
    (htraj : TrajectoriesSatisfy.{u} (Good ν)) : GoodClass.{u} ν := by
  refine ⟨htraj, ?_, ?_, ?_⟩
  · intro P
    apply good_of_zero ⟨1, fun n _ => (phase_norm P n).le⟩
    exact ht.mono fun _ hz => phase_limit (hc _ hz) P
  · exact fun _ hb => good_of_zero (bounded_phaseSum hb) (phaseSum_zero ht hc hb)
  · intro b hb bs hbs hd
    exact good_of_zero hb (zeroTests_closed hb (fun j => bounded_phaseSum (hbs j))
      (fun j => phaseSum_zero ht hc (hbs j)) hd)

/-! ## From the double-logarithm bound to Theorem 4.5 -/

theorem thirdLog_of_rate {c : Increments ℤ} (hc : CriticalRate c) : ThirdLog c := by
  obtain ⟨C, hC, _⟩ := EReal.exists_between_coe_real (hc.2.1.trans_lt hc.2.2)
  have he : ∀ᶠ N in atTop, scaledVisits c 0 N < C :=
    (eventually_lt_of_limsup_lt hC).mono fun _ h => EReal.coe_lt_coe_iff.mp h
  let t : ℕ → ℝ := fun N => Real.log (Real.log N)
  have ht : Tendsto t atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N => C * (Real.log (t N) / t N)) atTop (𝓝 0) := by
    simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul C)
  have ht' := ht.eventually (eventually_gt_atTop 1)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [ht'] with N hN
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hN).le) (Nat.cast_nonneg _)
  · filter_upwards [ht', he] with N hN hlt
    have hpos : 0 < t N := zero_lt_one.trans hN
    calc
      _ = scaledVisits c 0 N * (Real.log (t N) / t N) := by
        change (visits c 0 N : ℝ) * Real.log (t N) / N =
          (visits c 0 N : ℝ) * t N / N * (Real.log (t N) / t N)
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hlt.le (div_nonneg (Real.log_pos hN).le hpos.le)

theorem thirdLog_ae {μ : WalkLaw} (hp : CriticalPath 2 μ) : ∀ᵐ c ∂μ, ThirdLog c :=
  hp.2.2.1.mono fun _ h => thirdLog_of_rate h.2

section Jump

variable {X : Type u} [MeasurableSpace X] {m : Measure X} {k : ℕ}

def realTrajectory (S : Fin k → X ≃ᵐ X) (g : Fin k → X → ℝ) (x : X) (n : ℕ) : ℂ :=
  Complex.ofReal (∏ i, g i ((S i)^[n] x))

theorem tested_real_eq (S : Fin k → X ≃ᵐ X) (g : Fin k → X → ℝ)
    (x : X) (c : Increments ℤ) (D : ℤ → Bool) (N : ℕ) :
    tested (realTrajectory S g x) (readScenery (c,D)) N =
      Complex.ofReal (jumpAverage (fun _ => id) S g 1 0 c x D N) := by
  simp [tested, complexMean, realTrajectory, jumpAverage, mean, readScenery, positionZ,
    Nat.mod_one, mul_comm]

theorem measurable_zero_test (b : ℕ → ℂ) :
    MeasurableSet {z | Tendsto (tested b z) atTop (𝓝 0)} := by
  have hs : Measurable sign := measurable_of_countable _
  exact measurableSet_tendsto (𝓝 0) (f := fun N z => tested b z N) (by
    intro N
    unfold tested complexMean
    fun_prop)

/-- Exchange the order of the first two factors before applying Fubini. -/
theorem exchange_base [IsProbabilityMeasure m] {μ : WalkLaw} [IsProbabilityMeasure μ]
    {P : Increments ℤ × X × (ℤ → Bool) → Prop}
    (h : ∀ᵐ x ∂μ.prod (m.prod (fair ℤ)), P x) :
    ∀ᵐ x ∂m, ∀ᵐ y ∂μ.prod (fair ℤ), P (y.1, x, y.2) := by
  have ha := (measurePreserving_prodAssoc m μ (fair ℤ)).symm MeasurableEquiv.prodAssoc
  have hb : MeasurePreserving Prod.swap (m.prod μ) (μ.prod m) :=
    Measure.measurePreserving_swap
  have hc := (measurePreserving_prodAssoc μ m (fair ℤ)).comp
    ((hb.prod (MeasurePreserving.id (fair ℤ))).comp ha)
  exact Measure.ae_ae_of_ae_prod (hc.quasiMeasurePreserving.ae h)

theorem zero_real_of_jumps (hj : JumpGroup.{u,0}) {μ : WalkLaw}
    (hp : CriticalPath 2 μ) [IsProbabilityMeasure m] (hk : 3 ≤ k)
    {S : Fin k → X ≃ᵐ X} {g : Fin k → X → ℝ} (hS : Commuting m S) (hg : UnitInputs m g) :
    ∀ᵐ x ∂m, ZeroTests (sceneryLaw μ) (realTrajectory S g x) := by
  have : IsProbabilityMeasure μ := hp.1
  have hV : PreservingAction m (fun _ : ℤ => id) :=
    ⟨rfl, fun _ _ => rfl, fun _ => MeasurePreserving.id m⟩
  have h := hj ℤ μ hp.1 hp.2.1.toMeasurePreserving (thirdLog_ae hp)
    X m (by infer_instance) _ k hk S g hV hS (fun _ _ _ => rfl) hg 1 le_rfl 0
  filter_upwards [exchange_base h] with x hx
  unfold ZeroTests sceneryLaw
  rw [ae_map_iff measurable_readScenery.aemeasurable (measurable_zero_test _)]
  filter_upwards [hx] with y hy
  have ho := (Complex.continuous_ofReal.tendsto _).comp hy
  rw [Complex.ofReal_zero] at ho
  exact ho.congr fun N => (tested_real_eq S g x y.1 y.2 N).symm

theorem zero_real (hj : JumpGroup.{u,0}) {μ : WalkLaw} (hp : CriticalPath 2 μ)
    [IsProbabilityMeasure m] {S : Fin k → X ≃ᵐ X} {g : Fin k → X → ℝ}
    (hS : Commuting m S) (hg : UnitInputs m g) :
    ∀ᵐ x ∂m, ZeroTests (sceneryLaw μ) (realTrajectory S g x) := by
  let T : Fin (k+3) → X ≃ᵐ X := Fin.append S (fun _ => MeasurableEquiv.refl X)
  let f : Fin (k+3) → X → ℝ := Fin.append g (fun _ _ => 1)
  have hT : Commuting m T := by
    constructor
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa [T] using hS.1 j
      · intro j
        simp only [T, Fin.append_right]
        exact MeasurePreserving.id m
    · intro i j
      refine Fin.addCases ?_ ?_ i
      · intro a
        refine Fin.addCases ?_ ?_ j
        · intro b
          simpa [T] using hS.2 a b
        · intro b x
          simp [T]
      · intro a x
        simp [T]
  have hf : UnitInputs m f := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [f] using hg j
    · intro j
      simp [f, measurable_const]
  filter_upwards [zero_real_of_jumps hj hp (by omega : 3 ≤ k+3) hT hf] with x hx
  have he : realTrajectory T f x = realTrajectory S g x := by
    funext n
    simp [realTrajectory, Fin.prod_univ_add, T, f]
  exact he ▸ hx

theorem bounded_trajectory_ae {S : Fin k → X ≃ᵐ X} {f : Fin k → X → ℂ}
    (hS : Commuting m S) (hf : BoundedInputs m f) :
    ∀ᵐ x ∂m, BoundedWord (trajectory S f x) := by
  choose C hC using fun i => (hf i).2
  have he : ∀ᵐ x ∂m, ∀ i n, ‖f i ((S i)^[n] x)‖ ≤ C i :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun n =>
      ((hS.1 i).iterate n).quasiMeasurePreserving.ae (hC i)
  filter_upwards [he] with x hx
  refine ⟨∏ i, C i, fun n _ => ?_⟩
  rw [trajectory, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hx i n

/-- A single complex coordinate splits into two real unit-ball inputs.
The normalization constant is strictly positive even for the zero function. -/
theorem split_coordinate {f : X → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂m, ‖f x‖ ≤ C) :
    ∃ (c : Bool → ℂ) (g : Bool → X → ℝ),
      (∀ b, Measurable (g b) ∧ ∀ᵐ x ∂m, |g b x| ≤ 1) ∧
      ∀ x, f x = ∑ b, c b * (g b x : ℂ) := by
  obtain ⟨B, hB⟩ := hb
  let C := max 1 B
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hc' : (C : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨(fun b => if b then (C : ℂ) else (C : ℂ) * Complex.I),
    (fun b x => (if b then (f x).re else (f x).im) / C), ?_, ?_⟩
  · intro b
    constructor
    · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    · filter_upwards [hB] with x hx
      rw [abs_div, abs_of_pos hc]
      apply (div_le_one hc).mpr
      refine le_trans ?_ (hx.trans (le_max_right 1 B))
      cases b
      · exact Complex.abs_im_le_norm _
      · exact Complex.abs_re_le_norm _
  · intro x
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_div]
    field_simp
    linear_combination -(Complex.re_add_im (f x))

theorem trajectories_of_jumps (hj : JumpGroup.{u,0}) {μ : WalkLaw} (hp : CriticalPath 2 μ) :
    TrajectoriesSatisfy.{u} (Good (sceneryLaw μ)) := by
  intro Y mY p hpY l S f hS hf
  choose c g hg he using fun i => split_coordinate (hf i).1 (hf i).2
  let G := fun (s : Fin l → Bool) (i : Fin l) => g i (s i)
  have hG : ∀ s, UnitInputs p (G s) := fun s i => hg i (s i)
  have hz := ae_all_iff.mpr (fun s => zero_real hj hp hS (hG s))
  filter_upwards [bounded_trajectory_ae hS hf, hz] with x hb hx
  apply good_of_zero hb
  apply tested_sum_zero (fun s : Fin l → Bool => ∏ i, c i (s i))
    (fun s => realTrajectory S (G s) x) _ _ hx
  intro n _
  unfold trajectory
  conv_lhs =>
    arg 2
    ext i
    rw [he i]
  rw [Fintype.prod_sum]
  simp [realTrajectory, G, Finset.prod_mul_distrib]

end Jump

/-! ## Typical samples and the common coupling -/

def nameShift : Name ≃ᵐ Name where
  toFun := shift
  invFun := fun z n => z (-1+n)
  left_inv := by
    intro z
    funext n
    simp [shift, SymbolicDynamics.FullShift.shift, ← add_assoc]
  right_inv := by
    intro z
    funext n
    simp [shift, SymbolicDynamics.FullShift.shift, ← add_assoc]
  measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply (1+i)
  measurable_invFun := Measurable.of_eval fun i => measurable_pi_apply (-1+i)

theorem nameShift_iterate (z : Name) (n : ℕ) (i : ℤ) :
    (nameShift^[n] z) i = z (n+i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (nameShift^[n] z) (1+i) = _
    rw [ih]
    simp [add_assoc]

theorem typical_good {ν σ : Law} (ht : TrajectoriesSatisfy.{0} (Good ν))
    (hσ : Stationary σ) : ∀ᵐ z ∂σ, Good ν (complexWord (forward z)) := by
  let S : Fin 1 → Name ≃ᵐ Name := fun _ => nameShift
  let f : Fin 1 → Name → ℂ := fun _ z => sign (z 0)
  have hS : Commuting σ S := ⟨fun _ => hσ.2, fun _ _ _ => rfl⟩
  have hf : BoundedInputs σ f := by
    have hs : Measurable sign := measurable_of_countable _
    intro i
    exact ⟨by unfold f; fun_prop, 1, Eventually.of_forall fun z => by simp [f]⟩
  filter_upwards [ht Name σ hσ.1 1 S f hS hf] with z hz
  have he : trajectory S f z = complexWord (forward z) := by
    funext n
    simp [trajectory, S, f, nameShift_iterate, complexWord, forward]
  exact he ▸ hz

abbrev Draw := ℕ → unitInterval

def uniforms : Measure Draw :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

instance uniforms_probability : IsProbabilityMeasure uniforms := by
  unfold uniforms
  infer_instance

def bit (h : ℝ) (s : Draw) (n : ℕ) : Bool :=
  if (s n : ℝ) ≤ (1 + rho h)/2 then true else false

def signedBit (h : ℝ) (s : Draw) (n : ℕ) : ℝ := sign (bit h s n)

def multiply (v w : Word) : Word := fun n => if v n then w n else !(w n)

def noisy (w : Word) (h : ℝ) (s : Draw) : Word := multiply w (bit h s)

def centered (w : Word) (h : ℝ) (s : Draw) (n : ℕ) : ℝ :=
  sign (w n) * (signedBit h s n - rho h)

def castWord (b : ℕ → ℝ) : ℕ → ℂ := fun n => b n

/-- The stronger output of the noise argument in the proof of Theorem 4.3.
The bare existential assertion of 4.3 does not fix the coupling. -/
def NoiseTransfer (ν : Law) (w : Word) : Prop :=
  ∀ h ∈ entropyRange, ∀ᵐ s ∂uniforms, ∃ σ, ExtremeWord ν h (noisy w h s) σ

/-- A separate genericity target for fair signs, also valid after a fixed flip. -/
def FairNoise (w : Word) : Prop :=
  ∀ᵐ s ∂uniforms, Generic (noisy w (Real.log 2) s) (fair ℤ)

/-- Weighted strong law for independent bounded centered signs. The conull
set may depend on the deterministic multiplier. -/
def NoiseLawOfLargeNumbers : Prop :=
  ∀ h ∈ entropyRange, ∀ w : Word, ∀ᵐ s ∂uniforms,
    Tendsto (mean (centered w h s)) atTop (𝓝 0)

theorem sign_multiply (v w : Word) (n : ℕ) :
    sign (multiply v w n) = sign (v n) * sign (w n) := by
  unfold multiply
  cases v n <;> cases w n <;> norm_num [sign]

theorem rho_mem {h : ℝ} (hh : h ∈ entropyRange) : rho h ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨⟨h₁,h₂⟩, _⟩ := halfEntropy_spec hh
  unfold rho
  constructor <;> linarith

theorem bit_comparison {h : ℝ} (hh : h ∈ entropyRange) (s : Draw) (n : ℕ) :
    signedBit (Real.log 2) s n ≤ signedBit h s n := by
  have hr := (rho_mem hh).1
  unfold signedBit bit
  rw [rho_log_two]
  split_ifs <;> norm_num [sign]
  linarith

theorem fair_gap {h : ℝ} (hh : h ∈ entropyRange) (w : Word) (s : Draw) (n : ℕ) :
    ‖complexWord (noisy w h s) n - complexWord (noisy w (Real.log 2) s) n‖ =
      signedBit h s n - signedBit (Real.log 2) s n := by
  simp only [complexWord, noisy, sign_multiply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sign, one_mul]
  exact abs_of_nonneg (sub_nonneg.mpr (bit_comparison hh s n))

theorem constant_gap {h : ℝ} (hh : h ∈ entropyRange) (w : Word) (s : Draw) (n : ℕ) :
    ‖complexWord (noisy w h s) n - castWord (centered w h s) n‖ = rho h := by
  simp only [complexWord, noisy, sign_multiply, castWord, centered, signedBit,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, sub_sub_cancel,
    abs_mul, abs_sign, one_mul, abs_of_nonneg (rho_mem hh).1]

theorem limit_bit_mean (hl : NoiseLawOfLargeNumbers) {h : ℝ} (hh : h ∈ entropyRange) :
    ∀ᵐ s ∂uniforms, Tendsto (mean (signedBit h s)) atTop (𝓝 (rho h)) := by
  filter_upwards [hl h hh (fun _ => true)] with s hs
  have ht := hs.add_const (rho h)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  change mean (centered (fun _ => true) h s) N + rho h = _
  have hc := mean_const hN (rho h)
  simp only [centered, sign, ↓reduceIte, one_mul, mean, Finset.sum_sub_distrib, sub_div] at *
  rw [hc, sub_add_cancel]

theorem fair_dOne (hl : NoiseLawOfLargeNumbers) {h : ℝ} (hh : h ∈ entropyRange) (w : Word) :
    ∀ᵐ s ∂uniforms, dOne (complexWord (noisy w h s)) (complexWord (noisy w (Real.log 2) s)) =
      rho h := by
  have hmax : Real.log 2 ∈ entropyRange := ⟨Real.log_nonneg (by norm_num), le_rfl⟩
  filter_upwards [limit_bit_mean hl hh, limit_bit_mean hl hmax] with s hs hs'
  have ht := hs.sub hs'
  rw [rho_log_two, sub_zero] at ht
  apply Tendsto.limsup_eq
  apply ht.congr
  intro N
  simp only [fair_gap hh w s, mean, Finset.sum_sub_distrib, sub_div]

theorem centered_distances {h : ℝ} (hh : h ∈ entropyRange) (w : Word) (s : Draw) :
    dSup (complexWord (noisy w h s)) (castWord (centered w h s)) = rho h ∧
    ∀ p : ℝ, 1 ≤ p →
      dPower p (complexWord (noisy w h s)) (castWord (centered w h s)) = rho h := by
  constructor
  · simp [dSup, constant_gap hh w s]
  · intro p hp
    apply Tendsto.limsup_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [constant_gap hh w s, mean_const hN, one_div]
    exact (Real.rpow_rpow_inv (rho_mem hh).1 (by linarith : p ≠ 0)).symm

theorem tested_centered (w : Word) (h : ℝ) (s : Draw) (z : Name) (N : ℕ) :
    tested (castWord (centered w h s)) z N =
      Complex.ofReal (mean (centered (multiply w (forward z)) h s) N) := by
  simp [tested, complexMean, mean, castWord, centered, sign_multiply, forward,
    mul_assoc, mul_comm, mul_left_comm]

theorem measurable_signedBit (h : ℝ) (n : ℕ) :
    Measurable fun s => signedBit h s n := by
  apply (measurable_of_countable sign).comp
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const measurable_const

theorem centered_bounded (w : Word) (h : ℝ) (s : Draw) :
    BoundedWord (castWord (centered w h s)) := by
  refine ⟨1 + |rho h|, fun n _ => ?_⟩
  simp only [castWord, Complex.norm_real, Real.norm_eq_abs, centered, abs_mul,
    abs_sign, one_mul, signedBit]
  simpa only [abs_sign] using abs_sub (sign (bit h s n)) (rho h)

theorem centered_good (hl : NoiseLawOfLargeNumbers) (ν : Law) [IsProbabilityMeasure ν]
    {h : ℝ} (hh : h ∈ entropyRange) (w : Word) :
    ∀ᵐ s ∂uniforms, Good ν (castWord (centered w h s)) := by
  let P := fun (s : Draw) (z : Name) =>
    Tendsto (tested (castWord (centered w h s)) z) atTop (𝓝 0)
  have hm : MeasurableSet {x : Draw × Name | P x.1 x.2} := by
    apply measurableSet_tendsto (𝓝 0) (f := fun N (x : Draw × Name) =>
      tested (castWord (centered w h x.1)) x.2 N)
    intro N
    have hsign : Measurable sign := measurable_of_countable _
    have hξ (n : ℕ) : Measurable (fun s => signedBit h s n) := measurable_signedBit h n
    unfold tested complexMean castWord centered
    fun_prop
  have hz : ∀ᵐ s ∂uniforms, ∀ᵐ z ∂ν, P s z := by
    apply (Measure.ae_ae_comm (p := P) hm).mpr
    refine Eventually.of_forall fun z => ?_
    filter_upwards [hl h hh (multiply w (forward z))] with s hs
    have ht := (Complex.continuous_ofReal.tendsto _).comp hs
    rw [Complex.ofReal_zero] at ht
    exact ht.congr fun N => (tested_centered w h s z N).symm
  exact hz.mono fun s hs => good_of_zero (centered_bounded w h s) hs

theorem fair_good (hl : NoiseLawOfLargeNumbers) (ν : Law) [IsProbabilityMeasure ν]
    (w : Word) : ∀ᵐ s ∂uniforms, Good ν (complexWord (noisy w (Real.log 2) s)) := by
  have hmax : Real.log 2 ∈ entropyRange := ⟨Real.log_nonneg (by norm_num), le_rfl⟩
  filter_upwards [centered_good hl ν hmax w] with s hs
  have he : complexWord (noisy w (Real.log 2) s) = castWord (centered w (Real.log 2) s) := by
    funext n
    simp only [complexWord, noisy, sign_multiply, castWord, centered, signedBit,
      rho_log_two, sub_zero]
  rw [he]
  exact hs

/-! ## Assembly. All pending mathematical inputs are explicit parameters. -/

theorem distanceWord_exists {ν : Law} [IsProbabilityMeasure ν] {w : Word}
    (htr : TrajectoriesSatisfy.{u} (Good ν)) (hsamples : TrajectoriesSatisfy.{0} (Good ν))
    (hn : NoiseTransfer ν w) (hf : FairNoise w) (hl : NoiseLawOfLargeNumbers)
    {h : ℝ} (hh : h ∈ entropyRange) :
    ∃ a σ, DistanceWord.{u} ν h a σ := by
  obtain ⟨s, ⟨σ, ha⟩, hfg, hgood, hd, hb⟩ :=
    ((hn h hh).and (hf.and ((fair_good hl ν w).and
      ((fair_dOne hl hh w).and (centered_good hl ν hh w))))).exists
  have hsep : ∀ b, Good ν b → Separated (noisy w h s) h b :=
    fun _ hg => separated_of_extremes (ha.2.2.2.mono fun _ hz => hz.1) hg
  refine ⟨noisy w h s, σ, ha, hsep, ⟨_, hfg, hgood, hd⟩,
    ⟨centered w h s, hb, centered_distances hh w s⟩, ?_, typical_good hsamples ha.1.1⟩
  intro _ X mX m hm k S f hS hf'
  exact (htr X m hm k S f hS hf').mono fun _ hx => hsep _ hx

/-- Theorem 4.6 on one fixed walk. The two jump inputs are instances of
the same result at the system universe and the universe of sign names. -/
theorem weightDistance_of {μ : WalkLaw} {w : Word}
    (hp : CriticalPath 2 μ)
    (hc : ∀ v, Generic v (sceneryLaw μ) → PolyCancellation v)
    (ht : TypicalNames (sceneryLaw μ))
    (hj : JumpGroup.{u,0}) (hj₀ : JumpGroup.{0,0})
    (hn : NoiseTransfer (sceneryLaw μ) w)
    (hf : FairNoise w) (hl : NoiseLawOfLargeNumbers) :
    WeightDistance.{u} (sceneryLaw μ) := by
  have : IsProbabilityMeasure μ := hp.1
  have htr := trajectories_of_jumps hj hp
  exact ⟨goodClass_of_trajectories ht hc htr, fun _ hh =>
    distanceWord_exists htr (trajectories_of_jumps hj₀ hp) hn hf hl hh⟩

/-- Recover the project statement. The earlier results here are on the
very same law, including the prescribed-entropy theorem. -/
theorem assemble {μ : WalkLaw} {w : Word} (hp : CriticalPath 2 μ)
    (hw : CriticalWeight (sceneryLaw μ)) (he : GenericEntropy (sceneryLaw μ))
    (ht : TypicalNames (sceneryLaw μ))
    (hj : JumpGroup.{u,0}) (hj₀ : JumpGroup.{0,0})
    (hn : NoiseTransfer (sceneryLaw μ) w)
    (hf : FairNoise w) (hl : NoiseLawOfLargeNumbers) :
    claimWeightDistance.{u} :=
  ⟨μ, hp, hw, he, weightDistance_of hp hw.2.2.2.2 ht hj hj₀ hn hf hl⟩

/-! ## Finer interfaces for sharing the proof of Theorem 4.3

σ h is a parameter for the noise-perturbed law used in that proof. The
interface needs only its properties, so the construction is not duplicated.
Its value at log 2 supplies the generic fair minimizer. -/

def EntropyUpper (ν : Law) : Prop :=
  ∀ᵐ z ∂ν, ∀ h ∈ entropyRange, ∀ (a : Word) (τ : Law), GenericAt a τ h →
    limsup (fun N => |correlation a z N|) atTop ≤ rho h

def NoiseGenericity (w : Word) (σ : ℝ → Law) : Prop :=
  ∀ h ∈ entropyRange, ∀ᵐ s ∂uniforms, Generic (noisy w h s) (σ h)

def NoiseErgodicity (σ : ℝ → Law) : Prop :=
  ∀ h ∈ entropyRange, IsProbabilityMeasure (σ h) ∧ Ergodic shift (σ h)

def NoiseEntropy (σ : ℝ → Law) : Prop :=
  ∀ h ∈ entropyRange, HasEntropy (σ h) h

def NoiseCancellation (σ : ℝ → Law) : Prop :=
  ∀ h ∈ entropyRange, ∀ a, Generic a (σ h) → PolyCancellation a

def NoiseCorrelations (ν : Law) (w : Word) : Prop :=
  ∀ h ∈ entropyRange, ∀ᵐ s ∂uniforms, ∀ᵐ z ∂ν,
    Extremes (correlation (noisy w h s) z) (rho h) ∧
    ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ,
      Extremes (progression q r (noisy w h s) z) (rho h / q)

theorem transfer_of_components {ν : Law} {w : Word} {σ : ℝ → Law}
    (hg : NoiseGenericity w σ) (he : NoiseErgodicity σ) (hh : NoiseEntropy σ)
    (hc : NoiseCancellation σ) (hr : NoiseCorrelations ν w) : NoiseTransfer ν w := by
  intro h ht
  obtain ⟨hp, herg⟩ := he h ht
  filter_upwards [hg h ht, hr h ht] with s hs hs'
  exact ⟨σ h, ⟨⟨hp, herg.toMeasurePreserving⟩, hs, hh h ht⟩, herg, hc h ht _ hs, hs'⟩

theorem fair_of_endpoint {w : Word} {σ : ℝ → Law} (hg : NoiseGenericity w σ)
    (hf : σ (Real.log 2) = fair ℤ) : FairNoise w := by
  have hmax : Real.log 2 ∈ entropyRange := ⟨Real.log_nonneg (by norm_num), le_rfl⟩
  simpa only [FairNoise, hf] using hg _ hmax

theorem genericEntropy_of_transfer {ν : Law} {w : Word}
    (hu : EntropyUpper ν) (hn : NoiseTransfer ν w) : GenericEntropy ν := by
  refine ⟨hu, fun h hh => ?_⟩
  obtain ⟨s, σ, ha⟩ := (hn h hh).exists
  exact ⟨noisy w h s, σ, ha⟩

/-- Fine split for the free prover. In particular the existential part of
Theorem 4.3 is recovered from the same almost-everywhere construction. -/
theorem assemble_split {μ : WalkLaw} {w : Word} {σ : ℝ → Law}
    (hp : CriticalPath 2 μ) (hw : CriticalWeight (sceneryLaw μ))
    (hu : EntropyUpper (sceneryLaw μ)) (ht : TypicalNames (sceneryLaw μ))
    (hj : JumpGroup.{u,0}) (hj₀ : JumpGroup.{0,0})
    (hg : NoiseGenericity w σ) (he : NoiseErgodicity σ) (hh : NoiseEntropy σ)
    (hc : NoiseCancellation σ) (hr : NoiseCorrelations (sceneryLaw μ) w)
    (hf : σ (Real.log 2) = fair ℤ) (hl : NoiseLawOfLargeNumbers) :
    claimWeightDistance.{u} := by
  have hn := transfer_of_components hg he hh hc hr
  exact assemble hp hw (genericEntropy_of_transfer hu hn) ht hj hj₀ hn
    (fair_of_endpoint hg hf) hl

/-! ## Independent targets

These declarations specify propositions for separate proofs. They describe
the law by finite-dimensional probabilities, leaving its implementation
to the proof of the existence target.
-/

/-- The output block probabilities are the input probabilities averaged through
a product channel with match probability (1+ρ)/2. This specifies the output law. -/
def NoisyPatterns (ν : Law) (σ : ℝ → Law) : Prop :=
  ∀ h ∈ entropyRange, Stationary (σ h) ∧
    ∀ l : ℕ, ∀ u : Fin l → Bool, patternProb (σ h) u =
      ∑ v : Fin l → Bool, patternProb ν v *
        ∏ i : Fin l, if v i = u i then (1 + rho h)/2 else (1 - rho h)/2

def targetTypicalNames : Prop :=
  ∀ ν : Law, IsProbabilityMeasure ν → Ergodic shift ν → TypicalNames ν

def targetEntropyUpper : Prop :=
  ∀ ν : Law, Stationary ν → HasEntropy ν 0 → TypicalNames ν → EntropyUpper ν

def targetNoiseLaws : Prop :=
  ∀ ν : Law, Stationary ν → ∃ σ, NoisyPatterns ν σ ∧ σ (Real.log 2) = fair ℤ

def targetNoiseGenericity : Prop :=
  ∀ (ν : Law) (w : Word) (σ : ℝ → Law), Stationary ν → Generic w ν →
    NoisyPatterns ν σ → NoiseGenericity w σ

def targetNoiseErgodicity : Prop :=
  ∀ (ν : Law) (σ : ℝ → Law), IsProbabilityMeasure ν → Ergodic shift ν →
    NoisyPatterns ν σ → NoiseErgodicity σ

def targetNoiseEntropy : Prop :=
  ∀ (ν : Law) (σ : ℝ → Law), Stationary ν → HasEntropy ν 0 →
    NoisyPatterns ν σ → NoiseEntropy σ

def targetNoiseCancellation : Prop :=
  ∀ (μ : WalkLaw) (σ : ℝ → Law), CriticalPath 2 μ → CriticalWeight (sceneryLaw μ) →
    NoisyPatterns (sceneryLaw μ) σ → NoiseCancellation σ

def targetNoiseCorrelations : Prop :=
  NoiseLawOfLargeNumbers → ∀ (ν : Law) (w : Word), IsProbabilityMeasure ν →
    (∀ᵐ z ∂ν, Extremes (correlation w z) 1) → NoiseCorrelations ν w

/-- The fully parameterized deduction selects w from 4.2 and obtains the
matching laws from the single pattern-law target. All remaining proof
targets are closed propositions, independent of these witness choices. -/
theorem assemble_from_targets {μ : WalkLaw}
    (hp : CriticalPath 2 μ) (hw : CriticalWeight (sceneryLaw μ))
    (hz : HasEntropy (sceneryLaw μ) 0)
    (hj : JumpGroup.{u,0}) (hj₀ : JumpGroup.{0,0})
    (ht : targetTypicalNames) (hu : targetEntropyUpper)
    (hlaws : targetNoiseLaws) (hg : targetNoiseGenericity)
    (he : targetNoiseErgodicity) (hh : targetNoiseEntropy)
    (hc : targetNoiseCancellation) (hr : targetNoiseCorrelations)
    (hl : NoiseLawOfLargeNumbers) : claimWeightDistance.{u} := by
  have hs : Stationary (sceneryLaw μ) := ⟨hw.1, hw.2.1.toMeasurePreserving⟩
  have ht' := ht _ hw.1 hw.2.1
  obtain ⟨w, hgen, hext⟩ := hw.2.2.1
  obtain ⟨σ, hσ, hfair⟩ := hlaws _ hs
  exact assemble_split hp hw (hu _ hs hz ht') ht' hj hj₀ (hg _ w σ hs hgen hσ)
    (he _ σ hw.1 hw.2.1 hσ) (hh _ σ hs hz hσ) (hc μ σ hp hw hσ)
    (hr hl _ w hw.1 hext) hfair hl

end StationaryWords.Walks.DistanceProof
