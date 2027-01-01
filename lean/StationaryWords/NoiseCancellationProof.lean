-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Walks
public import StationaryWords.WeightDistance
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.DistanceProof
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction BigOperators ComplexConjugate

private abbrev Bits (N : ℕ) := Fin N → Bool

private def UpperZero (v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, v N < ε

private lemma upperZero_of_tendsto {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 0)) : UpperZero v := by
  intro ε hε
  exact hv.eventually (gt_mem_nhds hε)

private lemma tendsto_of_upperZero {v : ℕ → ℝ}
    (hn : ∀ N, 0 ≤ v N) (hv : UpperZero v) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hv ε hε] with N hN
  simpa [Real.dist_eq, abs_of_nonneg (hn N)] using hN

private lemma eventually_finset {α : Type} (s : Finset α)
    {p : ℕ → α → Prop}
    (h : ∀ i ∈ s, ∀ᶠ N in atTop, p N i) :
    ∀ᶠ N in atTop, ∀ i ∈ s, p N i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    filter_upwards [h a (Finset.mem_insert_self _ _), hs] with N hN hNs
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hN
    · exact hNs i hi

private lemma small_quotient (C : ℝ) : UpperZero (fun N => C / (N : ℝ)) := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  have h : C / ε < (N : ℝ) := hM.trans_le (by exact_mod_cast hN)
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  rw [div_lt_iff₀ hn]
  simpa [mul_comm] using (div_lt_iff₀ hε).mp h

private def wavg {α : Type} [Fintype α] (p f : α → ℝ) : ℝ :=
  ∑ i, p i * f i

private structure Mass {α : Type} [Fintype α] (p : α → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

private lemma wavg_mono {α : Type} [Fintype α] {p f g : α → ℝ}
    (hp : Mass p) (h : ∀ i, f i ≤ g i) :
    wavg p f ≤ wavg p g := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.nonneg i)

private lemma wavg_const {α : Type} [Fintype α] {p : α → ℝ}
    (hp : Mass p) (c : ℝ) :
    wavg p (fun _ => c) = c := by
  simp [wavg, ← Finset.sum_mul, hp.total]

private lemma wavg_add {α : Type} [Fintype α] (p f g : α → ℝ) :
    wavg p (fun i => f i + g i) = wavg p f + wavg p g := by
  simp [wavg, mul_add, Finset.sum_add_distrib]

private lemma wavg_div {α : Type} [Fintype α] (p f : α → ℝ) (c : ℝ) :
    wavg p (fun i => f i / c) = wavg p f / c := by
  simp [wavg, ← mul_div_assoc, Finset.sum_div]

private lemma wavg_sum {α β : Type} [Fintype α] (p : α → ℝ)
    (s : Finset β) (f : α → β → ℝ) :
    wavg p (fun i => ∑ j ∈ s, f i j) =
      ∑ j ∈ s, wavg p (fun i => f i j) := by
  unfold wavg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma wavg_le_const {α : Type} [Fintype α] {p f : α → ℝ}
    (hp : Mass p) {c : ℝ} (h : ∀ i, f i ≤ c) :
    wavg p f ≤ c := by
  calc
    _ ≤ wavg p (fun _ => c) := wavg_mono hp h
    _ = c := wavg_const hp c

private lemma mean_add_aux (f g : ℕ → ℝ) (N : ℕ) :
    mean (fun i => f i + g i) N = mean f N + mean g N := by
  simp [mean, Finset.sum_add_distrib, add_div]

private lemma mean_div_aux (f : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    mean (fun i => f i / c) N = mean f N / c := by
  simp only [mean, ← Finset.sum_div]
  ring

private lemma mean_mul_aux (f : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    mean (fun i => f i * c) N = mean f N * c := by
  simp only [mean, ← Finset.sum_mul]
  ring

private lemma mean_sum_aux {α : Type} (s : Finset α) (f : ℕ → α → ℝ) (N : ℕ) :
    mean (fun n => ∑ i ∈ s, f n i) N =
      ∑ i ∈ s, mean (fun n => f n i) N := by
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm]

private lemma sum_reindex {A : Type} [AddCommMonoid A] (f : ℕ → A) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ j ∈ Finset.range N, f (j+1) := by
  symm
  refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro i hi j hj hij
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    refine ⟨n-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

private lemma cm_congr {f g : ℕ → ℂ} {N : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ N → f i = g i) :
    complexMean f N = complexMean g N := by
  unfold complexMean
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2

private lemma cm_const {N : ℕ} (hN : 0 < N) (c : ℂ) :
    complexMean (fun _ => c) N = c := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold complexMean
  rw [div_eq_iff hn]
  simp [nsmul_eq_mul, mul_comm]

private lemma cm_sub (f g : ℕ → ℂ) (N : ℕ) :
    complexMean (fun n => f n - g n) N = complexMean f N - complexMean g N := by
  simp [complexMean, Finset.sum_sub_distrib, sub_div]

private lemma cm_re (f : ℕ → ℂ) (N : ℕ) :
    (complexMean f N).re = mean (fun i => (f i).re) N := by
  rw [complexMean, mean, div_eq_mul_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_sum]
  ring

private lemma cm_norm (f : ℕ → ℂ) (N : ℕ) :
    ‖complexMean f N‖ ≤ mean (fun i => ‖f i‖) N := by
  simp only [complexMean, mean, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

private lemma cm_bound {f : ℕ → ℂ} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C)
    {N : ℕ} (hN : 0 < N) :
    ‖complexMean f N‖ ≤ C := by
  calc
    _ ≤ mean (fun i => ‖f i‖) N := cm_norm _ _
    _ ≤ mean (fun _ => C) N := mean_mono (fun i _ => hf i) N
    _ = C := mean_const hN C

private lemma cm_comm (f : ℕ → ℕ → ℂ) (N H : ℕ) :
    complexMean (fun i => complexMean (f i) H) N =
      complexMean (fun j => complexMean (fun i => f i j) N) H := by
  simp only [complexMean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

private lemma sum_shift_step (f : ℕ → ℂ) (N k : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f (n+(k+1))) -
      (∑ n ∈ Finset.Icc 1 N, f (n+k)) = f (N+1+k) - f (1+k) := by
  rw [sum_reindex, sum_reindex, ← Finset.sum_sub_distrib]
  simpa only [Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (Finset.sum_range_sub (fun i => f (i+1+k)) N)

private lemma sum_shift_bound (f : ℕ → ℂ) {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C)
    (N k : ℕ) :
    ‖(∑ n ∈ Finset.Icc 1 N, f n) -
      (∑ n ∈ Finset.Icc 1 N, f (n+k))‖ ≤ 2 * (k : ℝ) * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    let S := fun j : ℕ => ∑ n ∈ Finset.Icc 1 N, f (n+j)
    have hs : ‖S k - S (k+1)‖ ≤ 2 * C := by
      rw [norm_sub_rev]
      unfold S
      rw [sum_shift_step]
      calc
        _ ≤ ‖f (N+1+k)‖ + ‖f (1+k)‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hf _) (hf _)
        _ = 2 * C := by ring
    calc
      _ ≤ ‖(∑ n ∈ Finset.Icc 1 N, f n) - S k‖ + ‖S k - S (k+1)‖ := by
        simpa [S] using
          (norm_add_le ((∑ n ∈ Finset.Icc 1 N, f n) - S k) (S k - S (k+1)))
      _ ≤ 2 * (k : ℝ) * C + 2 * C := add_le_add ih hs
      _ = _ := by push_cast; ring

private lemma cm_shift_bound (f : ℕ → ℂ) {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C)
    (N k : ℕ) :
    ‖complexMean f N - complexMean (fun n => f (n+k)) N‖ ≤
      2 * (k : ℝ) * C / N := by
  unfold complexMean
  rw [← sub_div, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (sum_shift_bound f hf N k) (by positivity)

private lemma sliding_bound (f : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, ‖f i‖ ≤ C) (τ : ℕ → ℕ) (hτ : ∀ j, τ j ≤ j)
    (N H : ℕ) (hH : 0 < H) :
    ‖complexMean f N‖ ≤ 2 * (H : ℝ) * C / N +
      mean (fun i => ‖complexMean (fun j => f (i+τ j)) H‖) N := by
  let g := fun i j => f (i+τ j)
  let B := complexMean (fun i => complexMean (g i) H) N
  have he : complexMean f N - B =
      complexMean (fun j =>
        complexMean f N - complexMean (fun i => g i j) N) H := by
    unfold B
    rw [cm_comm, cm_sub, cm_const hH]
  have hb : ‖complexMean f N - B‖ ≤ 2 * (H : ℝ) * C / N := by
    rw [he]
    calc
      _ ≤ mean (fun j =>
          ‖complexMean f N - complexMean (fun i => g i j) N‖) H := cm_norm _ _
      _ ≤ mean (fun _ => 2 * (H : ℝ) * C / N) H := by
        unfold mean
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum
        intro j hj
        have hj' := (hτ j).trans (Finset.mem_Icc.mp hj).2
        exact (cm_shift_bound f hf N (τ j)).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hj') (by norm_num)) hC)
            (by positivity))
      _ = _ := mean_const hH _
  calc
    _ ≤ ‖complexMean f N - B‖ + ‖B‖ := by
      simpa using norm_add_le (complexMean f N - B) B
    _ ≤ _ := add_le_add hb (cm_norm _ _)

private def wave (x : ℕ → ℂ) (P : Polynomial ℝ) (n : ℕ) : ℂ :=
  x n * phase P n

private lemma wave_norm (x : ℕ → ℂ) (P : Polynomial ℝ) (n : ℕ) :
    ‖wave x P n‖ = ‖x n‖ := by
  simp [wave, norm_mul, phase_norm]

private def shiftPoly (P : Polynomial ℝ) (j : ℕ) : Polynomial ℝ :=
  P.comp (Polynomial.X + Polynomial.C (j : ℝ))

private def diffPoly (P : Polynomial ℝ) (j k : ℕ) : Polynomial ℝ :=
  shiftPoly P j - shiftPoly P k

private lemma shiftPoly_eval (P : Polynomial ℝ) (j n : ℕ) :
    (shiftPoly P j).eval (n : ℝ) = P.eval ((n+j : ℕ) : ℝ) := by
  simp [shiftPoly, Polynomial.eval_comp]

private lemma shiftPoly_degree (P : Polynomial ℝ) (j : ℕ) :
    (shiftPoly P j).natDegree = P.natDegree := by
  rw [shiftPoly, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, Nat.mul_one]

private lemma shiftPoly_leadingCoeff (P : Polynomial ℝ) (j : ℕ) :
    (shiftPoly P j).leadingCoeff = P.leadingCoeff := by
  rw [shiftPoly, Polynomial.leadingCoeff_comp]
  · simp only [(Polynomial.monic_X_add_C (j : ℝ)).leadingCoeff,
      one_pow, mul_one, one_mul]
  · rw [Polynomial.natDegree_X_add_C]
    exact one_ne_zero

private lemma diffPoly_degree (P : Polynomial ℝ) (j k d : ℕ)
    (hp : P.natDegree ≤ d+1) :
    (diffPoly P j k).natDegree ≤ d := by
  let Q := diffPoly P j k
  have hle : Q.natDegree ≤ P.natDegree := by
    unfold Q diffPoly
    exact (Polynomial.natDegree_sub_le _ _).trans
      (by rw [shiftPoly_degree, shiftPoly_degree, max_self])
  by_contra! h
  change d < Q.natDegree at h
  have he : Q.natDegree = P.natDegree := by omega
  have hn : Q ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at h
    omega
  have hc (i : ℕ) :
      (shiftPoly P i).coeff P.natDegree = P.leadingCoeff := by
    rw [← shiftPoly_degree P i, Polynomial.coeff_natDegree,
      shiftPoly_leadingCoeff]
  apply (Polynomial.leadingCoeff_ne_zero.mpr hn)
  rw [← Polynomial.coeff_natDegree, he]
  unfold Q diffPoly
  rw [Polynomial.coeff_sub, hc, hc, sub_self]

private lemma diffPoly_zero (P : Polynomial ℝ) (j k : ℕ)
    (hp : P.natDegree ≤ 0) :
    diffPoly P j k = 0 := by
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  rw [he]
  simp [diffPoly, shiftPoly]

private lemma phase_shift (P : Polynomial ℝ) (j n : ℕ) :
    phase (shiftPoly P j) n = phase P (n+j) := by
  simp only [phase, shiftPoly_eval]

private lemma phase_difference (P : Polynomial ℝ) (j k n : ℕ) :
    phase P (n+j) * conj (phase P (n+k)) = phase (diffPoly P j k) n := by
  have he : phase P (n+j) =
      phase (diffPoly P j k) n * phase P (n+k) := by
    unfold phase diffPoly
    rw [← Complex.exp_add, Polynomial.eval_sub, shiftPoly_eval, shiftPoly_eval,
      Complex.ofReal_sub]
    congr 1
    ring
  have hu : phase P (n+k) * conj (phase P (n+k)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]
    norm_num
  rw [he, mul_assoc, hu, mul_one]

private def crossTerm (x : ℕ → ℂ) (j k n : ℕ) : ℂ :=
  x (n+j) * conj (x (n+k))

private lemma cross_wave (x : ℕ → ℂ) (P : Polynomial ℝ) (j k : ℕ) :
    crossTerm (wave x P) j k = wave (crossTerm x j k) (diffPoly P j k) := by
  funext n
  simp only [crossTerm, wave, map_mul, ← phase_difference]
  ring

private lemma cross_norm {x : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ n, ‖x n‖ ≤ C) (j k n : ℕ) :
    ‖crossTerm x j k n‖ ≤ C^2 := by
  simp only [crossTerm, norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul (hx _) (hx _) (norm_nonneg _) hC

private lemma cross_swap (x : ℕ → ℂ) (j k N : ℕ) :
    (complexMean (crossTerm x j k) N).re =
      (complexMean (crossTerm x k j) N).re := by
  rw [cm_re, cm_re]
  congr 1
  funext n
  simp [crossTerm, Complex.mul_re, mul_comm]

private lemma square_cm (x : ℕ → ℂ) (H : ℕ) :
    ‖complexMean x H‖ ^ 2 =
      (∑ j ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 H,
        (x j * conj (x k)).re) / (H : ℝ)^2 := by
  have hs (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [complexMean, norm_div, Complex.norm_natCast, div_pow, hs]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]

private lemma window_square (x : ℕ → ℂ) (H N : ℕ) :
    mean (fun n => ‖complexMean (fun j => x (n+j)) H‖ ^ 2) N =
      (∑ j ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 H,
        (complexMean (crossTerm x j k) N).re) / (H : ℝ)^2 := by
  simp only [square_cm, mean_div_aux, mean_sum_aux, cm_re, crossTerm]

private lemma norm_linear_square (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖z‖ ≤ δ + ‖z‖ ^ 2 / δ := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hδ]
  nlinarith [sq_nonneg (‖z‖ - δ)]

private lemma finite_vdc (x : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ n, ‖x n‖ ≤ C) {N H : ℕ} (hN : 0 < N) (hH : 0 < H)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖complexMean x N‖ ≤ 2 * (H : ℝ) * C / N +
      (δ + ((∑ j ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 H,
        (complexMean (crossTerm x j k) N).re) / (H : ℝ)^2) / δ) := by
  have hs := sliding_bound x hC hx id (fun _ => le_rfl) N H hH
  simp only [id_eq] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ mean (fun n => δ + ‖complexMean (fun j => x (n+j)) H‖ ^ 2 / δ) N :=
      mean_mono (fun n _ => norm_linear_square _ hδ) N
    _ = _ := by
      rw [mean_add_aux, mean_const hN, mean_div_aux, window_square]

private lemma pair_sum_bound (H : ℕ) (hH : 0 < H) (A : ℕ → ℕ → ℝ)
    (C t : ℝ) (ht : 0 ≤ t)
    (hd : ∀ j ∈ Finset.Icc 1 H, A j j ≤ C^2)
    (ho : ∀ j ∈ Finset.Icc 1 H, ∀ k ∈ Finset.Icc 1 H, j ≠ k → A j k ≤ t) :
    (∑ j ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 H, A j k) / (H : ℝ)^2 ≤
      C^2 / H + t := by
  have hcard : (Finset.Icc 1 H).card = H := by simp
  have hh : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  calc
    _ ≤ (∑ _j ∈ Finset.Icc 1 H, (C^2 + (H : ℝ) * t)) / (H : ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ k ∈ Finset.Icc 1 H, ((if j = k then C^2 else 0) + t) := by
          apply Finset.sum_le_sum
          intro k hk
          by_cases he : j = k
          · subst k
            simp only [if_true]
            exact (hd j hj).trans (le_add_of_nonneg_right ht)
          · simp only [if_neg he, zero_add]
            exact ho j hj k hk he
        _ = _ := by
          rw [Finset.sum_add_distrib]
          simp [hj, hcard, nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp

private lemma averaged_vdc
    (p : ∀ N, Bits N → ℝ) (hp : ∀ N, Mass (p N))
    (x : ∀ N, Bits N → ℕ → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hx : ∀ N s n, ‖x N s n‖ ≤ C)
    (ho : ∀ j k : ℕ, j < k → UpperZero (fun N =>
      wavg (p N) (fun s => (complexMean (crossTerm (x N s) j k) N).re))) :
    UpperZero (fun N => wavg (p N) (fun s => ‖complexMean (x N s) N‖)) := by
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : 0 < δ^2 := by positivity
  obtain ⟨H, hH, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (small_quotient (C^2) (δ^2) ht)).exists
  let A := fun (N j k : ℕ) =>
    wavg (p N) (fun s => (complexMean (crossTerm (x N s) j k) N).re)
  have hoff : ∀ j k, j ≠ k → ∀ᶠ N in atTop, A N j k ≤ δ^2 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · filter_upwards [ho j k h _ ht] with N hN
      exact hN.le
    · filter_upwards [ho k j h _ ht] with N hN
      have he : A N j k = A N k j := by
        unfold A
        exact congrArg (wavg (p N)) (funext fun s => cross_swap (x N s) j k N)
      rw [he]
      exact hN.le
  have hall : ∀ᶠ N in atTop, ∀ j ∈ Finset.Icc 1 H,
      ∀ k ∈ Finset.Icc 1 H, j ≠ k → A N j k ≤ δ^2 := by
    apply eventually_finset
    intro j hj
    apply eventually_finset
    intro k hk
    by_cases he : j = k
    · exact Eventually.of_forall fun _ h => (h he).elim
    · filter_upwards [hoff j k he] with N hN
      exact fun _ => hN
  filter_upwards [hall, eventually_gt_atTop (0 : ℕ),
    small_quotient (2 * (H : ℝ) * C) δ hδ] with N hpair hN hb
  have hdiag : ∀ j ∈ Finset.Icc 1 H, A N j j ≤ C^2 := by
    intro j hj
    apply wavg_le_const (hp N)
    intro s
    exact (Complex.re_le_norm _).trans
      (cm_bound (cross_norm hC (hx N s) j j) hN)
  have hsum := pair_sum_bound H hH (A N) C (δ^2) ht.le hdiag hpair
  have hv := wavg_mono (hp N)
    (fun s => finite_vdc (x N s) hC (hx N s) hN hH hδ)
  rw [wavg_add, wavg_const (hp N), wavg_add, wavg_const (hp N),
    wavg_div, wavg_div] at hv
  simp only [wavg_sum] at hv
  have hq :
      ((∑ j ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 H, A N j k) /
        (H : ℝ)^2) / δ ≤ 2 * δ := by
    rw [div_le_iff₀ hδ]
    exact hsum.trans (by nlinarith)
  refine hv.trans_lt ?_
  change 2 * (H : ℝ) * C / N +
    (δ + ((∑ j ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 H,
      A N j k) / (H : ℝ)^2) / δ) < ε
  have hd : 4 * δ = ε := by unfold δ; ring
  linarith

private def flipAt {N : ℕ} (s : Bits N) (i : Fin N) : Bits N :=
  Function.update s i (!(s i))

private lemma flipAt_apply {N : ℕ} (s : Bits N) (i : Fin N) :
    flipAt s i i = !(s i) := by
  simp [flipAt]

private lemma flipAt_other {N : ℕ} (s : Bits N) {i j : Fin N} (h : j ≠ i) :
    flipAt s i j = s j := by
  simp [flipAt, h]

private lemma flipAt_twice {N : ℕ} (s : Bits N) (i : Fin N) :
    flipAt (flipAt s i) i = s := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt_apply]
  · rw [flipAt_other _ h, flipAt_other _ h]

private def flipEquiv {N : ℕ} (i : Fin N) : Bits N ≃ Bits N where
  toFun s := flipAt s i
  invFun s := flipAt s i
  left_inv s := flipAt_twice s i
  right_inv s := flipAt_twice s i

private structure Fresh {N : ℕ} (p : Bits N → ℝ)
    (x : Bits N → ℕ → ℂ) (a : ℕ) : Prop where
  outside : ∀ s n, 1 ≤ n → N < n+a → x s n = 0
  earlier : ∀ s n (i : Fin N), 1 ≤ n → i.val+1 < n+a →
    x (flipAt s i) n = x s n
  cancel : ∀ s n (i : Fin N), 1 ≤ n → i.val+1 = n+a →
    (p (flipAt s i) : ℂ) * x (flipAt s i) n = -((p s : ℂ) * x s n)

private lemma fresh_cross {N a : ℕ} {p : Bits N → ℝ}
    {x : Bits N → ℕ → ℂ} (hx : Fresh p x a) (j k : ℕ) (hjk : j < k) :
    Fresh p (fun s => crossTerm (x s) j k) (a+j) := by
  constructor
  · intro s n hn hout
    simp only [crossTerm]
    rw [hx.outside s (n+j) (by omega) (by omega), zero_mul]
  · intro s n i hn hi
    simp only [crossTerm]
    rw [hx.earlier s (n+j) i (by omega) (by omega),
      hx.earlier s (n+k) i (by omega) (by omega)]
  · intro s n i hn hi
    simp only [crossTerm]
    rw [hx.earlier s (n+k) i (by omega) (by omega), ← mul_assoc,
      hx.cancel s (n+j) i (by omega) (by omega)]
    ring

private lemma fresh_zero {N a : ℕ} {p : Bits N → ℝ}
    {x : Bits N → ℕ → ℂ} (hx : Fresh p x a) (n : ℕ) (hn : 1 ≤ n) :
    wavg p (fun s => (x s n).re) = 0 := by
  by_cases h : N < n+a
  · simp [wavg, hx.outside _ _ hn h]
  · let i : Fin N := ⟨n+a-1, by omega⟩
    have hi : i.val+1 = n+a := by dsimp [i]; omega
    let f := fun s => p s * (x s n).re
    have he (s : Bits N) : f (flipEquiv i s) = -f s := by
      have ht := congrArg Complex.re (hx.cancel s n i hn hi)
      change p (flipAt s i) * (x (flipAt s i) n).re = -(p s * (x s n).re)
      simpa [Complex.mul_re] using ht
    have hs : (∑ s, f s) = -(∑ s, f s) := by
      calc
        _ = ∑ s, f (flipEquiv i s) := ((flipEquiv i).sum_comp f).symm
        _ = ∑ s, -f s := Finset.sum_congr rfl (fun s _ => he s)
        _ = _ := Finset.sum_neg_distrib f
    change (∑ s, f s) = 0
    linarith

private lemma fresh_cm_zero {N a : ℕ} {p : Bits N → ℝ}
    {x : Bits N → ℕ → ℂ} (hx : Fresh p x a) :
    wavg p (fun s => (complexMean (x s) N).re) = 0 := by
  simp only [cm_re, mean, wavg_div, wavg_sum]
  have hz : (∑ n ∈ Finset.Icc 1 N, wavg p (fun s => (x s n).re)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact fresh_zero hx n (Finset.mem_Icc.mp hn).1
  rw [hz, zero_div]

private lemma fresh_polynomial
    (p : ∀ N, Bits N → ℝ) (hp : ∀ N, Mass (p N)) (d : ℕ) :
    ∀ (a : ℕ) (C : ℝ), 0 ≤ C →
    ∀ (x : ∀ N, Bits N → ℕ → ℂ),
      (∀ N s n, ‖x N s n‖ ≤ C) →
      (∀ N, Fresh (p N) (x N) a) →
    ∀ (P : ∀ N, Bits N → Polynomial ℝ),
      (∀ N s, (P N s).natDegree ≤ d) →
      UpperZero (fun N =>
        wavg (p N) (fun s => ‖complexMean (wave (x N s) (P N s)) N‖)) := by
  induction d with
  | zero =>
    intro a C hC x hx hf P hP
    apply averaged_vdc p hp (fun N s => wave (x N s) (P N s)) hC
    · intro N s n
      rw [wave_norm]
      exact hx N s n
    · intro j k hjk ε hε
      refine Eventually.of_forall fun N => ?_
      have he (s : Bits N) :
          crossTerm (wave (x N s) (P N s)) j k = crossTerm (x N s) j k := by
        rw [cross_wave, diffPoly_zero _ _ _ (hP N s)]
        funext n
        simp [wave, phase]
      simp only [he]
      rw [fresh_cm_zero (fresh_cross (hf N) j k hjk)]
      exact hε
  | succ d ih =>
    intro a C hC x hx hf P hP
    apply averaged_vdc p hp (fun N s => wave (x N s) (P N s)) hC
    · intro N s n
      rw [wave_norm]
      exact hx N s n
    · intro j k hjk
      have hr := ih (a+j) (C^2) (sq_nonneg _)
        (fun N s => crossTerm (x N s) j k)
        (fun N s n => cross_norm hC (hx N s) j k n)
        (fun N => fresh_cross (hf N) j k hjk)
        (fun N s => diffPoly (P N s) j k)
        (fun N s => diffPoly_degree _ _ _ d (hP N s))
      intro ε hε
      filter_upwards [hr ε hε] with N hN
      refine lt_of_le_of_lt (wavg_mono (hp N) ?_) hN
      intro s
      rw [cross_wave]
      exact Complex.re_le_norm _

private def letterProb (r : ℝ) (b c : Bool) : ℝ :=
  if b = c then (1+r)/2 else (1-r)/2

private def channel {N : ℕ} (r : ℝ) (v u : Bits N) : ℝ :=
  ∏ i : Fin N, letterProb r (v i) (u i)

private lemma letterProb_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (b c : Bool) : 0 ≤ letterProb r b c := by
  unfold letterProb
  split <;> linarith [hr.1, hr.2]

private lemma letterProb_sum (r : ℝ) (b : Bool) :
    ∑ c : Bool, letterProb r b c = 1 := by
  cases b <;> simp [letterProb] <;> ring

private lemma channel_mass {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (v : Bits N) : Mass (channel r v) := by
  constructor
  · intro u
    exact Finset.prod_nonneg fun i _ => letterProb_nonneg hr _ _
  · classical
    have he := Fintype.prod_sum (fun (i : Fin N) (b : Bool) => letterProb r (v i) b)
    simpa only [channel, letterProb_sum, Finset.prod_const_one] using he.symm

private def readBit {N : ℕ} (v : Bits N) (n : ℕ) : ℂ :=
  if h : n-1 < N then (sign (v ⟨n-1,h⟩) : ℂ) else 0

private lemma readBit_at {N : ℕ} (v : Bits N) (i : Fin N) :
    readBit v (i.val+1) = (sign (v i) : ℂ) := by
  simp [readBit, i.isLt]

private lemma readBit_outside {N : ℕ} (v : Bits N) {n : ℕ} (hn : N < n) :
    readBit v n = 0 := by
  simp [readBit, show ¬ n-1 < N by omega]

private lemma readBit_norm {N : ℕ} (v : Bits N) (n : ℕ) :
    ‖readBit v n‖ ≤ 1 := by
  unfold readBit
  split
  · simp [Complex.norm_real]
  · simp

private def innovation {N : ℕ} (r : ℝ) (v u : Bits N) (n : ℕ) : ℂ :=
  readBit u n - (r : ℂ) * readBit v n

private lemma innovation_bound {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (v u : Bits N) (n : ℕ) :
    ‖innovation r v u n‖ ≤ 2 := by
  have hr' : ‖(r : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
  unfold innovation
  calc
    _ ≤ ‖readBit u n‖ + ‖(r : ℂ) * readBit v n‖ := norm_sub_le _ _
    _ ≤ 1 + 1 * 1 := by
      rw [norm_mul]
      exact add_le_add (readBit_norm _ _)
        (mul_le_mul hr' (readBit_norm _ _) (norm_nonneg _) zero_le_one)
    _ = 2 := by norm_num

private lemma weighted_flip_letter (r : ℝ) (b c : Bool) :
    (letterProb r b (!c) : ℂ) *
        ((sign (!c) : ℂ) - (r : ℂ) * (sign b : ℂ)) =
      -((letterProb r b c : ℂ) *
        ((sign c : ℂ) - (r : ℂ) * (sign b : ℂ))) := by
  cases b <;> cases c <;> norm_num [letterProb, sign] <;> ring

private lemma channel_factor {N : ℕ} (r : ℝ) (v u : Bits N) (i : Fin N) :
    channel r v u = letterProb r (v i) (u i) *
      ∏ j ∈ Finset.univ.erase i, letterProb r (v j) (u j) := by
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

private lemma innovation_fresh {N : ℕ} (r : ℝ) (v : Bits N) :
    Fresh (channel r v) (innovation r v) 0 := by
  constructor
  · intro s n hn hout
    have h : N < n := by omega
    simp [innovation, readBit_outside _ h]
  · intro s n i hn hi
    unfold innovation
    have he : readBit (flipAt s i) n = readBit s n := by
      unfold readBit
      split
      · rename_i h
        have hne : (⟨n-1,h⟩ : Fin N) ≠ i := by
          intro he
          have := congrArg Fin.val he
          simp only at this
          omega
        rw [flipAt_other _ hne]
      · rfl
    rw [he]
  · intro s n i hn hi
    have hni : n = i.val+1 := by omega
    subst n
    have he :
        (∏ j ∈ Finset.univ.erase i, letterProb r (v j) (flipAt s i j)) =
          ∏ j ∈ Finset.univ.erase i, letterProb r (v j) (s j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [flipAt_other s (Finset.mem_erase.mp hj).1]
    rw [channel_factor r v (flipAt s i) i, channel_factor r v s i, he,
      flipAt_apply]
    simp only [innovation, readBit_at, flipAt_apply, Complex.ofReal_mul]
    have ha := weighted_flip_letter r (v i) (s i)
    calc
      _ = ((letterProb r (v i) (!(s i)) : ℂ) *
          ((sign (!(s i)) : ℂ) - (r : ℂ) * (sign (v i) : ℂ))) *
          ((∏ j ∈ Finset.univ.erase i, letterProb r (v j) (s j) : ℝ) : ℂ) := by ring
      _ = _ := by rw [ha]; ring

private abbrev PhaseIndex (d : ℕ) := {P : Polynomial ℝ // P.natDegree ≤ d}

private def peak (d N : ℕ) (u : Bits N) : ℝ :=
  ⨆ P : PhaseIndex d, ‖complexMean (wave (readBit u) P.val) N‖

private lemma phaseIndex_nonempty (d : ℕ) : Nonempty (PhaseIndex d) :=
  ⟨⟨0, by simp⟩⟩

private lemma readBit_cm_bound {N : ℕ} (u : Bits N) (P : Polynomial ℝ) :
    ‖complexMean (wave (readBit u) P) N‖ ≤ 1 := by
  by_cases hN : 0 < N
  · apply cm_bound _ hN
    intro n
    rw [wave_norm]
    exact readBit_norm _ _
  · have : N = 0 := by omega
    subst N
    simp [complexMean]

private lemma peak_le (d N : ℕ) (u : Bits N) : peak d N u ≤ 1 := by
  letI := phaseIndex_nonempty d
  exact ciSup_le fun P => readBit_cm_bound u P.val

private lemma le_peak {d N : ℕ} (u : Bits N) (P : Polynomial ℝ)
    (hp : P.natDegree ≤ d) :
    ‖complexMean (wave (readBit u) P) N‖ ≤ peak d N u := by
  have hb : BddAbove (Set.range (fun Q : PhaseIndex d =>
      ‖complexMean (wave (readBit u) Q.val) N‖)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨Q, rfl⟩
    exact readBit_cm_bound u _
  exact le_ciSup hb (⟨P, hp⟩ : PhaseIndex d)

private lemma peak_nonneg (d N : ℕ) (u : Bits N) : 0 ≤ peak d N u :=
  (norm_nonneg _).trans (le_peak u 0 (by simp))

private lemma peak_approx (d N : ℕ) (u : Bits N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
      peak d N u ≤ ‖complexMean (wave (readBit u) P) N‖ + δ := by
  classical
  letI := phaseIndex_nonempty d
  by_contra! h
  have he : peak d N u ≤ peak d N u - δ := by
    apply ciSup_le
    intro P
    linarith [h P.val P.property]
  linarith

private lemma innovation_cm {N : ℕ} (r : ℝ) (v u : Bits N) (P : Polynomial ℝ) :
    complexMean (wave (innovation r v u) P) N =
      complexMean (wave (readBit u) P) N -
        (r : ℂ) * complexMean (wave (readBit v) P) N := by
  simp only [complexMean, wave, innovation, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]

private lemma peak_channel_pointwise {N d : ℕ} {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (v u : Bits N) (P : Polynomial ℝ)
    (hp : P.natDegree ≤ d) (δ : ℝ)
    (ha : peak d N u ≤ ‖complexMean (wave (readBit u) P) N‖ + δ) :
    peak d N u ≤
      ‖complexMean (wave (innovation r v u) P) N‖ + (peak d N v + δ) := by
  have hr' : ‖(r : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
  have hb : ‖(r : ℂ) * complexMean (wave (readBit v) P) N‖ ≤ peak d N v := by
    rw [norm_mul]
    calc
      _ ≤ 1 * peak d N v :=
        mul_le_mul hr' (le_peak v P hp) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have ht := norm_add_le (complexMean (wave (innovation r v u) P) N)
    ((r : ℂ) * complexMean (wave (readBit v) P) N)
  rw [innovation_cm, sub_add_cancel] at ht
  rw [innovation_cm]
  linarith

private lemma channel_uniform (d : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ v : Bits N,
      wavg (channel r v) (peak d N) ≤ peak d N v + ε := by
  classical
  let F := fun (N : ℕ) (v : Bits N) =>
    wavg (channel r v) (peak d N) - peak d N v
  have hm (N : ℕ) : ∃ v : Bits N, ∀ u : Bits N, F N u ≤ F N v := by
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Bits N)) (F N) Finset.univ_nonempty
    exact ⟨v, fun u => hmax u (Finset.mem_univ u)⟩
  choose v hv using hm
  have hδ : 0 < ε/2 := by positivity
  choose P hP happrox using
    (fun (N : ℕ) (u : Bits N) => peak_approx d N u hδ)
  let p := fun N => channel r (v N)
  have hp (N : ℕ) : Mass (p N) := channel_mass hr (v N)
  have hsmall := fresh_polynomial p hp d 0 2 (by norm_num)
    (fun N => innovation r (v N))
    (fun N s n => innovation_bound hr (v N) s n)
    (fun N => innovation_fresh r (v N)) P hP
  filter_upwards [hsmall (ε/2) hδ] with N hN
  have he := wavg_mono (hp N) (fun u =>
    peak_channel_pointwise hr (v N) u (P N u) (hP N u) (ε/2) (happrox N u))
  rw [wavg_add, wavg_const (hp N)] at he
  intro u
  have hu := hv N u
  unfold F at hu
  change wavg (p N) (peak d N) ≤ _ at he
  change wavg (channel r u) (peak d N) - peak d N u ≤
    wavg (p N) (peak d N) - peak d N (v N) at hu
  linarith

private lemma block_read (a : Word) (n N i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
    readBit (block a n N) i = complexWord a (n+(i-1)) := by
  have h : i-1 < N := by omega
  simp [readBit, h, block, complexWord]

private lemma block_cm (a : Word) (n N : ℕ) (P : Polynomial ℝ) :
    complexMean (wave (readBit (block a n N)) P) N =
      complexMean (fun i => complexWord a (n+(i-1)) * phase P i) N := by
  apply cm_congr
  intro i hi hiN
  simp only [wave, block_read a n N i hi hiN]

private lemma peak_generic_tendsto {a : Word} (ha : PolyCancellation a) (d : ℕ) :
    Tendsto (fun N => peak d N (block a 1 N)) atTop (𝓝 0) := by
  apply tendsto_of_upperZero (fun N => peak_nonneg _ _ _)
  intro ε hε
  have hδ : 0 < ε/2 := by positivity
  filter_upwards [ha d (ε/2) hδ] with N hN
  have he : peak d N (block a 1 N) ≤ ε/2 := by
    letI := phaseIndex_nonempty d
    apply ciSup_le
    intro P
    rw [block_cm]
    have hc :
        complexMean (fun i => complexWord a (1+(i-1)) * phase P.val i) N =
          complexMean (fun i => complexWord a i * phase P.val i) N := by
      apply cm_congr
      intro i hi hiN
      rw [show 1+(i-1) = i by omega]
    rw [hc]
    exact (hN P.val P.property).le
  linarith

private lemma block_measurable (N : ℕ) :
    Measurable (fun z : Name => block (forward z) 1 N) := by
  exact Measurable.of_eval fun i => measurable_pi_apply ((1+i.val : ℕ) : ℤ)

private lemma cylinder_measurable {N : ℕ} (u : Bits N) :
    MeasurableSet {z : Name | block (forward z) 1 N = u} := by
  exact (block_measurable N) (measurableSet_singleton u)

private lemma pattern_integral (ν : Law) [IsProbabilityMeasure ν] {N : ℕ}
    (u : Bits N) :
    (∫ z : Name, if block (forward z) 1 N = u then (1 : ℝ) else 0 ∂ν) =
      patternProb ν u := by
  let S := {z : Name | block (forward z) 1 N = u}
  have hS : MeasurableSet S := cylinder_measurable u
  have he :
      (fun z : Name => if block (forward z) 1 N = u then (1 : ℝ) else 0) =
        S.indicator (fun _ => (1 : ℝ)) := by
    funext z
    simp [S, Set.indicator]
  rw [he, integral_indicator hS, setIntegral_const]
  simp [patternProb, S]

private lemma pattern_integrable (ν : Law) [IsProbabilityMeasure ν] {N : ℕ}
    (u : Bits N) :
    Integrable (fun z : Name => if block (forward z) 1 N = u then (1 : ℝ) else 0) ν := by
  let S := {z : Name | block (forward z) 1 N = u}
  have hS : MeasurableSet S := cylinder_measurable u
  have he :
      (fun z : Name => if block (forward z) 1 N = u then (1 : ℝ) else 0) =
        S.indicator (fun _ => (1 : ℝ)) := by
    funext z
    simp [S, Set.indicator]
  rw [he]
  exact (integrable_const (μ := ν) (1 : ℝ)).indicator hS

private lemma block_integral (ν : Law) [IsProbabilityMeasure ν] (N : ℕ)
    (F : Bits N → ℝ) :
    (∫ z : Name, F (block (forward z) 1 N) ∂ν) =
      wavg (fun u : Bits N => patternProb ν u) F := by
  classical
  have he :
      (fun z : Name => F (block (forward z) 1 N)) =
        fun z => ∑ u : Bits N,
          (if block (forward z) 1 N = u then (1 : ℝ) else 0) * F u := by
    funext z
    simp [ite_mul]
  rw [he, integral_finsetSum]
  · unfold wavg
    apply Finset.sum_congr rfl
    intro u hu
    rw [integral_mul_const, pattern_integral]
  · intro u hu
    exact (pattern_integrable ν u).mul_const _

private lemma pattern_mass (ν : Law) [IsProbabilityMeasure ν] (N : ℕ) :
    Mass (fun u : Bits N => patternProb ν u) := by
  constructor
  · intro u
    unfold patternProb
    exact ENNReal.toReal_nonneg
  · simpa [wavg] using (block_integral ν N (fun _ => 1)).symm

private lemma shift_block (z : Name) (j N : ℕ) :
    block (forward (shift^[j] z)) 1 N = block (forward z) (j+1) N := by
  funext i
  change (nameShift^[j] z) ((1+i.val : ℕ) : ℤ) =
    z ((j+1+i.val : ℕ) : ℤ)
  rw [nameShift_iterate]
  congr 1
  push_cast
  ring

private lemma cylinder_birkhoff (z : Name) {N : ℕ} (u : Bits N) (M : ℕ) :
    birkhoffAverage ℝ shift
      (fun y : Name => if block (forward y) 1 N = u then (1 : ℝ) else 0) M z =
      mean (fun n => if block (forward z) n N = u then 1 else 0) M := by
  unfold birkhoffAverage birkhoffSum mean
  rw [sum_reindex]
  simp only [shift_block, smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma local_typical (ν : Law) [IsProbabilityMeasure ν]
    (he : Ergodic shift ν) : TypicalNames ν := by
  unfold TypicalNames Generic
  refine ae_all_iff.mpr fun N => ae_all_iff.mpr fun u => ?_
  have ht := he.ae_tendsto_birkhoffAverage (pattern_integrable ν u)
  rw [pattern_integral] at ht
  filter_upwards [ht] with z hz
  simpa only [cylinder_birkhoff] using hz

private def expectedPeak (ν : Law) (d N : ℕ) : ℝ :=
  wavg (fun u : Bits N => patternProb ν u) (peak d N)

private lemma expectedPeak_tendsto (ν : Law) [IsProbabilityMeasure ν]
    (he : Ergodic shift ν)
    (hc : ∀ a, Generic a ν → PolyCancellation a) (d : ℕ) :
    Tendsto (expectedPeak ν d) atTop (𝓝 0) := by
  let F := fun (N : ℕ) (z : Name) => peak d N (block (forward z) 1 N)
  have hm (N : ℕ) : Measurable (F N) := by
    exact (measurable_of_finite (peak d N)).comp (block_measurable N)
  have ha : ∀ᵐ z ∂ν, Tendsto (fun N => F N z) atTop (𝓝 0) := by
    filter_upwards [local_typical ν he] with z hz
    exact peak_generic_tendsto (hc _ hz) d
  have ht :
      Tendsto (fun N => ∫ z, F N z ∂ν) atTop
        (𝓝 (∫ _z : Name, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => (hm N).aestronglyMeasurable) (integrable_const _) ?_ ha
    intro N
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (peak_nonneg _ _ _)]
    exact peak_le _ _ _
  have heq (N : ℕ) : (∫ z, F N z ∂ν) = expectedPeak ν d N :=
    block_integral ν N (peak d N)
  simpa only [heq, integral_zero] using ht

private lemma noisy_expectation (ν τ : Law) (r : ℝ) (N : ℕ)
    (hlaw : ∀ u : Bits N, patternProb τ u =
      ∑ v : Bits N, patternProb ν v * channel r v u) (F : Bits N → ℝ) :
    wavg (fun u : Bits N => patternProb τ u) F =
      wavg (fun v : Bits N => patternProb ν v)
        (fun v => wavg (channel r v) F) := by
  unfold wavg
  simp only [hlaw, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma noisy_peak_small (ν τ : Law) [IsProbabilityMeasure ν]
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hlaw : ∀ N, ∀ u : Bits N, patternProb τ u =
      ∑ v : Bits N, patternProb ν v * channel r v u)
    (d : ℕ) (hb : Tendsto (expectedPeak ν d) atTop (𝓝 0)) :
    UpperZero (expectedPeak τ d) := by
  intro ε hε
  have hδ : 0 < ε/2 := by positivity
  filter_upwards [channel_uniform d hr (ε/2) hδ,
    upperZero_of_tendsto hb (ε/2) hδ] with N hN hbase
  unfold expectedPeak
  rw [noisy_expectation ν τ r N (hlaw N)]
  have hw := wavg_mono (pattern_mass ν N) hN
  rw [wavg_add, wavg_const (pattern_mass ν N)] at hw
  unfold expectedPeak at hbase
  exact hw.trans_lt (by linarith)

private lemma generic_block_mean {a : Word} {ν : Law} (ha : Generic a ν)
    (H : ℕ) (F : Bits H → ℝ) :
    Tendsto (mean (fun n => F (block a n H))) atTop
      (𝓝 (wavg (fun u : Bits H => patternProb ν u) F)) := by
  classical
  have he (N : ℕ) :
      mean (fun n => F (block a n H)) N =
        ∑ u : Bits H,
          mean (fun n => if block a n H = u then 1 else 0) N * F u := by
    have hf :
        (fun n => F (block a n H)) =
          fun n => ∑ u : Bits H,
            (if block a n H = u then (1 : ℝ) else 0) * F u := by
      funext n
      simp [ite_mul]
    rw [hf, mean_sum_aux]
    apply Finset.sum_congr rfl
    intro u hu
    exact mean_mul_aux _ _ _
  have ht := tendsto_finsetSum (Finset.univ : Finset (Bits H))
    (fun u _ => (ha H u).mul_const (F u))
  simp only [wavg]
  exact ht.congr' (Eventually.of_forall fun N => (he N).symm)

private lemma block_phase_bound (a : Word) (d H n : ℕ) (hn : 1 ≤ n)
    (P : Polynomial ℝ) (hp : P.natDegree ≤ d) :
    ‖complexMean (fun j =>
      complexWord a (n+(j-1)) * phase P (n+(j-1))) H‖ ≤
        peak d H (block a n H) := by
  have hdeg : (shiftPoly P (n-1)).natDegree ≤ d := by
    rw [shiftPoly_degree]
    exact hp
  have hb := le_peak (block a n H) (shiftPoly P (n-1)) hdeg
  rw [block_cm] at hb
  have he :
      complexMean (fun j =>
        complexWord a (n+(j-1)) * phase P (n+(j-1))) H =
      complexMean (fun j =>
        complexWord a (n+(j-1)) * phase (shiftPoly P (n-1)) j) H := by
    apply cm_congr
    intro j hj hjH
    rw [phase_shift, show j+(n-1) = n+(j-1) by omega]
  rw [he]
  exact hb

private lemma polynomial_block_bound (a : Word) (d H N : ℕ) (hH : 0 < H)
    (P : Polynomial ℝ) (hp : P.natDegree ≤ d) :
    ‖complexMean (fun n => complexWord a n * phase P n) N‖ ≤
      2 * (H : ℝ) / N + mean (fun n => peak d H (block a n H)) N := by
  have hx (n : ℕ) : ‖complexWord a n * phase P n‖ ≤ 1 := by
    simp [complexWord, norm_mul, phase_norm, Complex.norm_real]
  have hs := sliding_bound (fun n => complexWord a n * phase P n)
    zero_le_one hx (fun j => j-1) (fun j => Nat.sub_le _ _) N H hH
  rw [mul_one] at hs
  exact hs.trans (add_le_add le_rfl
    (mean_mono (fun n hn => block_phase_bound a d H n hn P hp) N))

private lemma cancellation_from_peaks {a : Word} {ν : Law}
    (ha : Generic a ν) (hpeak : ∀ d, UpperZero (expectedPeak ν d)) :
    PolyCancellation a := by
  intro d ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨H, hH, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hpeak d (ε/3) hδ)).exists
  have hm := generic_block_mean ha H (peak d H)
  change Tendsto _ atTop (𝓝 (expectedPeak ν d H)) at hm
  have hupper : expectedPeak ν d H < 2*ε/3 := by linarith
  filter_upwards [hm.eventually (gt_mem_nhds hupper),
    small_quotient (2 * (H : ℝ)) (ε/3) hδ] with N hN hb
  intro P hp
  refine (polynomial_block_bound a d H N hH P hp).trans_lt ?_
  change mean (fun n => peak d H (block a n H)) N < 2*ε/3 at hN
  linarith

theorem proveNoiseCancellation : targetNoiseCancellation := by
  intro μ σ hp hw hn
  letI : IsProbabilityMeasure (sceneryLaw μ) := hw.1
  intro h hh a ha
  apply cancellation_from_peaks ha
  intro d
  have hb := expectedPeak_tendsto (sceneryLaw μ) hw.2.1 hw.2.2.2.2 d
  apply noisy_peak_small (sceneryLaw μ) (σ h) (rho h) (rho_mem hh) _ d hb
  intro N u
  simpa only [channel, letterProb] using (hn h hh).2 N u

end StationaryWords.Walks.DistanceProof
