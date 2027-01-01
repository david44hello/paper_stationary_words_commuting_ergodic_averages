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

private def sampleMass {α : Type} [DecidableEq α] (X : ℕ → α)
    (N : ℕ) (x : α) : ℝ :=
  mean (fun n => if X n = x then 1 else 0) N

private def sampleH {α : Type} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (N : ℕ) : ℝ :=
  ∑ x, Real.negMulLog (sampleMass X N x)

private lemma sampleMass_nonneg {α : Type} [DecidableEq α]
    (X : ℕ → α) (N : ℕ) (x : α) :
    0 ≤ sampleMass X N x := by
  unfold sampleMass mean
  refine div_nonneg (Finset.sum_nonneg ?_) (Nat.cast_nonneg N)
  intro n _
  split <;> norm_num

private lemma sampleMass_pos {α : Type} [DecidableEq α]
    (X : ℕ → α) (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    0 < sampleMass X N (X n) := by
  have hN : 0 < N := by
    have h := Finset.mem_Icc.mp hn
    omega
  unfold sampleMass mean
  refine div_pos (Finset.sum_pos' ?_ ?_) (by positivity)
  · intro m _
    split <;> norm_num
  · exact ⟨n, hn, by simp⟩

private lemma sampleMass_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (X : ℕ → α) (Y : ℕ → β) (N : ℕ) (x : α) (y : β)
    (h : ∀ n, X n = x → Y n = y) :
    sampleMass X N x ≤ sampleMass Y N y := by
  unfold sampleMass
  apply mean_mono
  intro n _
  by_cases hx : X n = x
  · simp [hx, h n hx]
  · by_cases hy : Y n = y <;> simp [hx, hy]

private lemma sample_expectation {α : Type} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (N : ℕ) (g : α → ℝ) :
    (∑ x, sampleMass X N x * g x) = mean (fun n => g (X n)) N := by
  unfold sampleMass mean
  simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [ite_mul]

private lemma sampleMass_total {α : Type} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) :
    (∑ x, sampleMass X N x) = 1 := by
  simpa only [mul_one, mean_const hN] using
    sample_expectation X N (fun _ => 1)

private lemma sampleH_eval {α : Type} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (N : ℕ) :
    sampleH X N = mean (fun n => -Real.log (sampleMass X N (X n))) N := by
  unfold sampleH
  rw [← sample_expectation X N (fun x => -Real.log (sampleMass X N x))]
  apply Finset.sum_congr rfl
  intro x _
  simp [Real.negMulLog] <;> ring

private lemma sampleH_factor {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {X : ℕ → α} {Y : ℕ → β} {N : ℕ}
    (h : ∀ n m, X n = X m → Y n = Y m) :
    sampleH Y N ≤ sampleH X N := by
  rw [sampleH_eval, sampleH_eval]
  unfold mean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
  intro n hn
  exact neg_le_neg (Real.log_le_log (sampleMass_pos X N n hn)
    (sampleMass_le X Y N (X n) (Y n) (fun m hm => h m n hm)))

private lemma negMulLog_cross {p x y : ℝ} (hp : 0 ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hpx : p ≤ x) (hpy : p ≤ y) :
    Real.negMulLog p ≤ p * (-Real.log x + -Real.log y) + x * y - p := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simpa [Real.negMulLog] using mul_nonneg hx hy
  have hx' : 0 < x := h.trans_le hpx
  have hy' : 0 < y := h.trans_le hpy
  have ht := Real.log_le_sub_one_of_pos (div_pos (mul_pos hx' hy') h)
  rw [Real.log_div (mul_pos hx' hy').ne' h.ne',
    Real.log_mul hx'.ne' hy'.ne'] at ht
  have ht' := (le_div_iff₀ h).mp
    (show Real.log x + Real.log y - Real.log p + 1 ≤ x * y / p by
      linarith)
  simp only [Real.negMulLog, Real.log_inv]
  linarith only [ht']

private lemma sampleH_pair {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : ℕ → α) (Y : ℕ → β)
    {N : ℕ} (hN : 0 < N) :
    sampleH (fun n => (X n, Y n)) N ≤ sampleH X N + sampleH Y N := by
  let Z : ℕ → α × β := fun n => (X n, Y n)
  let g : α × β → ℝ := fun z =>
    -Real.log (sampleMass X N z.1) + -Real.log (sampleMass Y N z.2)
  have hprod :
      (∑ z : α × β, sampleMass X N z.1 * sampleMass Y N z.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sampleMass_total Y hN, mul_one,
      sampleMass_total X hN]
  change sampleH Z N ≤ _
  calc
    sampleH Z N ≤
        ∑ z : α × β, (sampleMass Z N z * g z +
          sampleMass X N z.1 * sampleMass Y N z.2 - sampleMass Z N z) := by
      unfold sampleH
      refine Finset.sum_le_sum ?_
      intro z _
      exact negMulLog_cross (sampleMass_nonneg Z N z)
        (sampleMass_nonneg X N z.1) (sampleMass_nonneg Y N z.2)
        (sampleMass_le Z X N z z.1 (fun n hn => congrArg Prod.fst hn))
        (sampleMass_le Z Y N z z.2 (fun n hn => congrArg Prod.snd hn))
    _ = sampleH X N + sampleH Y N := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hprod, sampleMass_total Z hN, add_sub_cancel_right,
        sample_expectation Z N g, sampleH_eval X, sampleH_eval Y]
      simp only [Z, g, mean, Finset.sum_add_distrib, add_div]

private def mismatchBit (x y : Bool) : Bool :=
  if x = y then false else true

private def errorWord (a b : Word) (i n : ℕ) : Bool :=
  mismatchBit (a (n + i)) (b (n + i))

private def signedPair (a b : Word) (n : ℕ) : ℝ :=
  sign (a n) * sign (b n)

private lemma recover_bit {x y x' y' : Bool}
    (hy : y = y') (he : mismatchBit x y = mismatchBit x' y') :
    x = x' := by
  subst y'
  cases x <;> cases x' <;> cases y <;> simp_all [mismatchBit]

private def partialBlock (a b : Word) {M : ℕ} (s : Finset (Fin M))
    (n : ℕ) : Fin M → Bool :=
  fun i => if i ∈ s then block a n M i else block b n M i

private lemma sample_block_bound (a b : Word) (M : ℕ) {N : ℕ}
    (hN : 0 < N) :
    sampleH (fun n => block a n M) N ≤
      sampleH (fun n => block b n M) N +
        ∑ i : Fin M, sampleH (errorWord a b i.val) N := by
  have h0 : partialBlock a b (∅ : Finset (Fin M)) =
      (fun n => block b n M) := by
    funext n i
    simp [partialBlock]
  have h1 : partialBlock a b (Finset.univ : Finset (Fin M)) =
      (fun n => block a n M) := by
    funext n i
    simp [partialBlock]
  have hpartial (s : Finset (Fin M)) :
      sampleH (partialBlock a b s) N ≤
        sampleH (fun n => block b n M) N +
          ∑ i ∈ s, sampleH (errorWord a b i.val) N := by
    induction s using Finset.induction_on with
    | empty =>
      rw [h0, Finset.sum_empty, add_zero]
    | @insert i s hi ih =>
      have hf :
          sampleH (partialBlock a b (insert i s)) N ≤
            sampleH (fun n => (partialBlock a b s n, errorWord a b i.val n)) N := by
        apply sampleH_factor
        intro n m hnm
        have hp : partialBlock a b s n = partialBlock a b s m :=
          congrArg Prod.fst hnm
        have hd : errorWord a b i.val n = errorWord a b i.val m :=
          congrArg Prod.snd hnm
        funext j
        by_cases hj : j = i
        · subst j
          have hb : block b n M i = block b m M i := by
            simpa only [partialBlock, if_neg hi] using congrFun hp i
          simp only [partialBlock, Finset.mem_insert_self, if_true]
          apply recover_bit hb
          exact hd
        · simpa only [partialBlock, Finset.mem_insert, hj, false_or] using
            congrFun hp j
      calc
        sampleH (partialBlock a b (insert i s)) N ≤
            sampleH (partialBlock a b s) N + sampleH (errorWord a b i.val) N :=
          hf.trans (sampleH_pair (partialBlock a b s) (errorWord a b i.val) hN)
        _ ≤ (sampleH (fun n => block b n M) N +
              ∑ j ∈ s, sampleH (errorWord a b j.val) N) +
                sampleH (errorWord a b i.val) N :=
          add_le_add ih le_rfl
        _ = sampleH (fun n => block b n M) N +
              ∑ j ∈ insert i s, sampleH (errorWord a b j.val) N := by
          rw [Finset.sum_insert hi]
          ring
  rw [← h1]
  exact hpartial Finset.univ

private lemma entropy_split (x : ℝ) :
    Real.binEntropy x = Real.negMulLog x + Real.negMulLog (1 - x) := by
  first
  | exact Real.binEntropy_eq_negMulLog_add_negMulLog x
  | exact Real.binEntropy_eq_sum_negMulLog x
  | exact Real.binEntropy_eq_negMulLog x
  | rw [Real.binEntropy_eq] <;>
      simp [Real.negMulLog, Real.log_inv] <;> ring
  | rw [Real.binEntropy_def] <;>
      simp [Real.negMulLog, Real.log_inv] <;> ring
  | exact?

private lemma negMulLog_cont : Continuous Real.negMulLog := by
  first
  | exact Real.continuous_negMulLog
  | fun_prop
  | unfold Real.negMulLog
    simp only [neg_mul]
    exact Real.continuous_mul_log.neg

private lemma binEntropy_cont : Continuous Real.binEntropy := by
  have he : Real.binEntropy =
      (fun x => Real.negMulLog x + Real.negMulLog (1 - x)) :=
    funext entropy_split
  have hs : Continuous (fun x : ℝ => 1 - x) :=
    continuous_const.sub continuous_id
  rw [he]
  exact negMulLog_cont.add (negMulLog_cont.comp hs)

private lemma entropy_reflection (x : ℝ) :
    Real.binEntropy (1 - x) = Real.binEntropy x := by
  rw [entropy_split, entropy_split x, sub_sub_cancel, add_comm]

private lemma error_entropy (a b : Word) (i : ℕ) {N : ℕ} (hN : 0 < N) :
    sampleH (errorWord a b i) N =
      Real.binEntropy ((1 - mean (fun n => signedPair a b (n + i)) N) / 2) := by
  let D := errorWord a b i
  let g : Bool → ℝ := fun d => if d then -1 else 1
  have hv : (fun n => g (D n)) = (fun n => signedPair a b (n + i)) := by
    funext n
    dsimp only [g, D, errorWord, signedPair]
    cases a (n + i) <;> cases b (n + i) <;>
      norm_num [mismatchBit, sign]
  have he := sample_expectation D N g
  rw [hv, Fintype.sum_bool] at he
  have hgt : g true = -1 := rfl
  have hgf : g false = 1 := rfl
  rw [hgt, hgf] at he
  have hs := sampleMass_total D hN
  rw [Fintype.sum_bool] at hs
  have ht : sampleMass D N true =
      (1 - mean (fun n => signedPair a b (n + i)) N) / 2 := by
    linarith
  have hf : sampleMass D N false =
      1 - (1 - mean (fun n => signedPair a b (n + i)) N) / 2 := by
    linarith
  change sampleH D N = _
  rw [sampleH, Fintype.sum_bool, ht, hf, entropy_split] <;> ring

private lemma mean_step (w : ℕ → ℝ) (N : ℕ) :
    mean (fun n => w (n + 1)) N =
      mean w N + (w (N + 1) - w 1) / N := by
  have htel :
      (∑ n ∈ Finset.Icc 1 N, (w (n + 1) - w n)) = w (N + 1) - w 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hset : Finset.Icc 1 (N + 1) =
          insert (N + 1) (Finset.Icc 1 N) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hn : N + 1 ∉ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert hn, ih]
      ring
  rw [Finset.sum_sub_distrib] at htel
  unfold mean
  rw [← htel, ← add_div]
  ring

private lemma boundary_limit (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) :
    Tendsto (fun N : ℕ => (w (N + 1) - w 1) / N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ ht
  intro N
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ha := abs_le.mp (hw (N + 1))
  have hb := abs_le.mp (hw 1)
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma shifted_mean_limit (v : ℕ → ℝ) (hv : ∀ n, |v n| ≤ 1)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {u : ℝ}
    (hu : Tendsto (fun j => mean v (s j)) atTop (𝓝 u)) (i : ℕ) :
    Tendsto (fun j => mean (fun n => v (n + i)) (s j)) atTop (𝓝 u) := by
  induction i with
  | zero => simpa using hu
  | succ i ih =>
    let w : ℕ → ℝ := fun n => v (n + i)
    have hw : ∀ n, |w n| ≤ 1 := fun n => hv (n + i)
    have he := (boundary_limit w hw).comp hs
    have hw' : (fun n => v (n + (i + 1))) = (fun n => w (n + 1)) := by
      funext n
      dsimp [w]
      congr 1
      omega
    have heq :
        (fun j => mean (fun n => v (n + (i + 1))) (s j)) =
        (fun j => mean (fun n => v (n + i)) (s j) +
          (w (s j + 1) - w 1) / (s j : ℝ)) := by
      funext j
      rw [hw', mean_step]
    rw [heq]
    simpa only [Function.comp_def, add_zero] using ih.add he

private lemma error_entropy_limit (a b : Word) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) {u : ℝ}
    (hu : Tendsto (fun j => mean (signedPair a b) (s j)) atTop (𝓝 u))
    (i : ℕ) :
    Tendsto (fun j => sampleH (errorWord a b i) (s j)) atTop
      (𝓝 (Real.binEntropy ((1 - u) / 2))) := by
  have hv : ∀ n, |signedPair a b n| ≤ 1 := by
    intro n
    simp [signedPair, abs_mul]
  have hm := shifted_mean_limit (signedPair a b) hv hs hu i
  have ha : Tendsto
      (fun j => (1 - mean (fun n => signedPair a b (n + i)) (s j)) / 2)
      atTop (𝓝 ((1 - u) / 2)) :=
    (tendsto_const_nhds.sub hm).div_const 2
  have ht := (binEntropy_cont.tendsto ((1 - u) / 2)).comp ha
  apply ht.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℕ))] with j hj
  exact (error_entropy a b i hj).symm

private lemma finite_sum_limit {ι : Type} [Fintype ι]
    {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∑ i, f n i) atTop (𝓝 (∑ i, g i)) := by
  classical
  suffices ht : ∀ s : Finset ι,
      Tendsto (fun n => ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, g i)) from
    ht Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma sample_block_limit {a : Word} {σ : Law} (ha : Generic a σ)
    (M : ℕ) :
    Tendsto (fun N => sampleH (fun n => block a n M) N)
      atTop (𝓝 (blockEntropy σ M)) := by
  unfold sampleH blockEntropy
  apply finite_sum_limit
  intro x
  exact (negMulLog_cont.tendsto (patternProb σ x)).comp (ha M x)

private lemma limiting_block_bound {a b : Word} {σ ν : Law}
    (ha : Generic a σ) (hb : Generic b ν)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {u : ℝ}
    (hu : Tendsto (fun j => mean (signedPair a b) (s j)) atTop (𝓝 u))
    (M : ℕ) :
    blockEntropy σ M ≤
      blockEntropy ν M + (M : ℝ) * Real.binEntropy ((1 - u) / 2) := by
  have hA : Tendsto (fun j => sampleH (fun n => block a n M) (s j))
      atTop (𝓝 (blockEntropy σ M)) :=
    (sample_block_limit ha M).comp hs
  have hB : Tendsto (fun j => sampleH (fun n => block b n M) (s j))
      atTop (𝓝 (blockEntropy ν M)) :=
    (sample_block_limit hb M).comp hs
  have hD : Tendsto
      (fun j => ∑ i : Fin M, sampleH (errorWord a b i.val) (s j))
      atTop (𝓝 (∑ _i : Fin M, Real.binEntropy ((1 - u) / 2))) := by
    apply finite_sum_limit
    intro i
    exact error_entropy_limit a b hs hu i.val
  have hle :
      blockEntropy σ M ≤
        blockEntropy ν M + ∑ _i : Fin M, Real.binEntropy ((1 - u) / 2) := by
    refine le_of_tendsto_of_tendsto hA (hB.add hD) ?_
    filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℕ))] with j hj
    exact sample_block_bound a b M hj
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using hle

private lemma limiting_rate_bound {a b : Word} {σ ν : Law} {h : ℝ}
    (ha : Generic a σ) (hb : Generic b ν)
    (hσ : HasEntropy σ h) (hν : HasEntropy ν 0)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {u : ℝ}
    (hu : Tendsto (fun j => mean (signedPair a b) (s j)) atTop (𝓝 u)) :
    h ≤ Real.binEntropy ((1 - u) / 2) := by
  let c := Real.binEntropy ((1 - u) / 2)
  unfold HasEntropy at hσ hν
  have hR : Tendsto (fun M : ℕ => blockEntropy ν M / M + c)
      atTop (𝓝 c) := by
    simpa only [zero_add] using hν.add (tendsto_const_nhds (x := c))
  change h ≤ c
  refine le_of_tendsto_of_tendsto hσ hR ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hblock : blockEntropy σ M ≤ blockEntropy ν M + (M : ℝ) * c :=
    limiting_block_bound ha hb hs hu M
  calc
    blockEntropy σ M / M ≤ (blockEntropy ν M + (M : ℝ) * c) / M :=
      div_le_div_of_nonneg_right hblock hm.le
    _ = blockEntropy ν M / M + c := by
      rw [add_div]
      congr 1
      field_simp

private lemma correlation_of_entropy {h u : ℝ} (hh : h ∈ entropyRange)
    (hu : |u| ≤ 1) (he : h ≤ Real.binEntropy ((1 - u) / 2)) :
    |u| ≤ rho h := by
  let x := (1 - |u|) / 2
  have hx0 : 0 ≤ x := by
    dsimp [x]
    linarith
  have hx1 : x ≤ (2 : ℝ)⁻¹ := by
    dsimp [x]
    linarith [abs_nonneg u]
  have hx : h ≤ Real.binEntropy x := by
    rcases le_total 0 u with hp | hn
    · simpa only [x, abs_of_nonneg hp] using he
    · have heq : x = 1 - (1 - u) / 2 := by
        dsimp [x]
        rw [abs_of_nonpos hn]
        ring
      rw [heq, entropy_reflection]
      exact he
  have hzero : Real.binEntropy 0 = 0 := by
    rw [entropy_split]
    simp [Real.negMulLog]
  have hh0 : 0 ≤ h := hh.1
  have hrange : h ∈ Icc (Real.binEntropy 0) (Real.binEntropy x) :=
    ⟨by rwa [hzero], hx⟩
  obtain ⟨y, hy, hye⟩ :=
    intermediate_value_Icc hx0 binEntropy_cont.continuousOn hrange
  have hyr : y ∈ Icc (0 : ℝ) 2⁻¹ := ⟨hy.1, hy.2.trans hx1⟩
  have hr := rho_of_binEntropy hyr
  rw [hye] at hr
  rw [hr]
  have hyx : y ≤ (1 - |u|) / 2 := hy.2
  linarith

private lemma signed_limsup_subsequence (v : ℕ → ℝ)
    (hv : ∀ n, 0 < n → |v n| ≤ 1) :
    ∃ (s : ℕ → ℕ) (u : ℝ), Tendsto s atTop atTop ∧
      Tendsto (fun j => v (s j)) atTop (𝓝 u) ∧ |u| ≤ 1 ∧
      limsup (fun n => |v n|) atTop = |u| := by
  let S : Set ℝ := {x | ∀ᶠ n in atTop, |v n| ≤ x}
  have hS : BddBelow S := by
    refine ⟨0, ?_⟩
    intro x hx
    have he : ∀ᶠ n in atTop, |v n| ≤ x := hx
    obtain ⟨n, hn⟩ := he.exists
    exact (abs_nonneg _).trans hn
  have hone : (1 : ℝ) ∈ S := by
    change ∀ᶠ n in atTop, |v n| ≤ 1
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hv n hn
  let L := sInf S
  have hnear : ∀ k : ℕ, ∃ n : ℕ,
      k + 1 ≤ n ∧ L - 1 / ((k : ℝ) + 1) < |v n| := by
    intro k
    by_contra! hn
    have ht : L - 1 / ((k : ℝ) + 1) ∈ S := by
      change ∀ᶠ n in atTop, |v n| ≤ L - 1 / ((k : ℝ) + 1)
      exact eventually_atTop.2 ⟨k + 1, fun n hnk => hn n hnk⟩
    have hle : L ≤ L - 1 / ((k : ℝ) + 1) := csInf_le hS ht
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  choose s hindex hclose using hnear
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [eventually_ge_atTop k] with j hj
    have h := hindex j
    omega
  have hmem : ∀ k, (v ∘ s) k ∈ Icc (-1 : ℝ) 1 := by
    intro k
    have hk : 0 < s k := by
      have h := hindex k
      omega
    exact abs_le.mp (hv (s k) hk)
  obtain ⟨u, hu, p, hp, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hsp : Tendsto (s ∘ p) atTop atTop := hs.comp hp.tendsto_atTop
  have hlim' : Tendsto (fun j => v ((s ∘ p) j)) atTop (𝓝 u) := hlim
  have heps : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlow : Tendsto (fun j => L - 1 / ((p j : ℝ) + 1))
      atTop (𝓝 L) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x := L)).sub (heps.comp hp.tendsto_atTop)
  have hlo : L ≤ |u| := by
    refine le_of_tendsto_of_tendsto hlow hlim'.abs ?_
    exact Eventually.of_forall fun j => (hclose (p j)).le
  have hhi : |u| ≤ sInf S := by
    refine le_csInf ⟨1, hone⟩ ?_
    intro t ht
    have ht' : ∀ᶠ n in atTop, |v n| ≤ t := ht
    exact le_of_tendsto hlim'.abs (hsp.eventually ht')
  refine ⟨s ∘ p, u, hsp, hlim', abs_le.mpr hu, ?_⟩
  change sInf S = |u|
  exact le_antisymm hlo hhi

theorem proveEntropyUpper : targetEntropyUpper := by
  intro ν _ hν ht
  unfold EntropyUpper
  unfold TypicalNames at ht
  filter_upwards [ht] with z hz
  intro h hh a σ ha
  obtain ⟨_, hag, hae⟩ := ha
  obtain ⟨s, u, hs, hu, hu1, hlim⟩ :=
    signed_limsup_subsequence (correlation a z)
      (fun _ hn => correlation_bound a z hn)
  have hpair : Tendsto
      (fun j => mean (signedPair a (forward z)) (s j)) atTop (𝓝 u) :=
    hu
  have he : h ≤ Real.binEntropy ((1 - u) / 2) :=
    limiting_rate_bound hag hz hae hν hs hpair
  rw [hlim]
  exact correlation_of_entropy hh hu1 he

end StationaryWords.Walks.DistanceProof
