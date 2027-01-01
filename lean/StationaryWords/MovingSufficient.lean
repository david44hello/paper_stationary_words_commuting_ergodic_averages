-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MovingCentered
public import StationaryWords.MovingExponential

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

/-! Section 3.4. For any sublist discard starts heavier than L/M,
group equal remaining starts, and apply the weighted subgaussian estimate.
A fixed number of prefixes suffices at each tolerance. -/

variable {k : ℕ}

theorem moving_discard {k : ℕ} (u : Path k) (j : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1) :
    0 < occupation u j δ ∧ ∃ G : Sites k, (visits u j G : ℝ) < δ * 2 ^ j ∧
      ∀ v ∉ G, ((block j).filter fun n => u n = v).card * occupation u j δ ≤ 2 ^ j := by
  let M := occupation u j δ
  have hp : 0 < M := by
    obtain ⟨F, hF, hV⟩ := occupation_attained u j hδ'.le
    by_contra! hn
    have he : F = ∅ := Finset.card_eq_zero.mp (hF.trans (Nat.eq_zero_of_le_zero hn))
    simp [he, visits] at hV
    exact (by positivity : 0 < δ * 2 ^ j).not_ge hV
  let c (v : Site k) := ((block j).filter fun n => u n = v).card
  let G := ((block j).image u).filter fun v => 2 ^ j < c v * M
  have hg : G.card < M := by
    by_cases h : G.Nonempty
    · have hl : G.card * 2 ^ j < visits u j G * M := by
        have he : ∑ v ∈ G, c v = visits u j G :=
          Finset.sum_card_fiberwise_eq_card_filter _ _ _
        rw [← he, Finset.sum_mul]
        simpa using Finset.sum_lt_sum_of_nonempty h
          (f := fun _ => 2 ^ j) (g := fun v => c v * M)
          (fun v hv => (Finset.mem_filter.mp hv).2)
      have hle : visits u j G ≤ 2 ^ j :=
        (Finset.card_filter_le _ _).trans (block_card j).le
      have hm := hl.trans_le (Nat.mul_le_mul_right M hle)
      rw [Nat.mul_comm (2 ^ j) M] at hm
      exact Nat.lt_of_mul_lt_mul_right hm
    · simpa only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty] using hp
  refine ⟨hp, G, ?_, ?_⟩
  · by_contra! h
    apply hg.not_ge
    exact Nat.sInf_le (s := {m | ∃ F : Sites k, F.card = m ∧ δ * 2 ^ j ≤ (visits u j F : ℝ)})
      ⟨G, rfl, h⟩
  · intro v hv
    by_contra! h
    have hpos : 0 < c v := Nat.pos_of_ne_zero fun e => by
      change 2 ^ j < c v * M at h
      simp [e] at h
    obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, Finset.mem_filter.mp hn⟩, h⟩)

private theorem moving_pos {n j : ℕ} (hn : n ∈ block j) : 0 < n :=
  lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hn).1

private theorem moving_bound_sum (f : ℕ → ℂ) (hf : UnitWeights f) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n) : ‖∑ n ∈ s, f n‖ ≤ (s.card : ℝ) := by
  calc
    _ ≤ ∑ n ∈ s, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ s, (1 : ℝ) := Finset.sum_le_sum fun n hn => hf n (hs n hn)
    _ = _ := by simp

theorem moving_axial_abs (D : Axes k) (v : Site k) : |axialProduct D v| = 1 := by
  rcases moving_axial_sign v D with h | h <;> simp [h]

theorem moving_axial_weights (b : ℕ → ℂ) (hb : UnitWeights b)
    (u : Path k) (D : Axes k) :
    UnitWeights (fun n => b n * (axialProduct D (u n) : ℂ)) := by
  intro n hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, moving_axial_abs, mul_one]
  exact hb n hn

private theorem moving_energy (u : Path k)
    (b : ℕ → ℂ) (hb : UnitWeights b) (j : ℕ) (T : Finset ℕ) (hT : T ⊆ block j)
    (M : ℕ) (hp : 0 < M) (hc : ∀ v ∈ T.image u,
      (T.filter fun n => u n = v).card * M ≤ 2 ^ j) :
    ∑ v ∈ T.image u, ‖∑ n ∈ T with u n = v, b n‖ ^ 2 ≤ ((2 : ℝ)^j) ^ 2 / M := by
  let V := T.image u
  let N (v : Site k) := (T.filter fun n => u n = v).card
  let a (v : Site k) := ∑ n ∈ T with u n = v, b n
  have hM : 0 < (M : ℝ) := by positivity
  have ha : ∑ v ∈ V, ‖a v‖ ^ 2 ≤ ((2 : ℝ)^j) ^ 2 / M := by
    have hsum : ∑ v ∈ V, N v = T.card := by
      symm
      exact Finset.card_eq_sum_card_fiberwise (s := T) (f := u)
        (t := V) (fun n hn => Finset.mem_image_of_mem u hn)
    have hcard : (T.card : ℝ) ≤ 2 ^ j := by
      exact_mod_cast (Finset.card_le_card hT).trans (block_card j).le
    calc
      _ ≤ ∑ v ∈ V, (N v : ℝ) * (2 ^ j / M) := by
        apply Finset.sum_le_sum
        intro v hv
        have hnv : ‖a v‖ ≤ N v := moving_bound_sum _ hb _ fun n hn =>
          moving_pos (hT (Finset.mem_filter.mp hn).1)
        have hn : (N v : ℝ) ≤ 2^j / M := by
          apply (le_div_iff₀ hM).mpr
          exact_mod_cast hc v hv
        rw [pow_two]
        exact mul_le_mul hnv (hnv.trans hn) (norm_nonneg _) (by positivity)
      _ = T.card * (2 ^ j / (M : ℝ)) := by rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
      _ ≤ (2 : ℝ)^j * (2^j / M) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  exact ha

private theorem axial_mgf (hk : 3 ≤ k) (v : Site k) :
    HasSubgaussianMGF (fun D => axialProduct D v) 1 (axesLaw k) := by
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  have h := Moving.centered_subgaussian (μ := axesLaw k) (fun D => axialProduct D v)
    (moving_axial_measurable v) (fun D => (moving_axial_abs D v).le)
  simp only [(moving_axes hk).2 v, sub_zero] at h
  exact h

private theorem axial_precomp (hk : 3 ≤ k) (V : Sites k)
    (l : ∀ v : ↥V, layer v.val = 0) :
    iIndepFun (fun (v : ↥V) (D : Axes k) => axialProduct D v.val) (axesLaw k) := by
  let e : ↥V → MovingStart k := fun v => ⟨v.val, l v⟩
  have he : Function.Injective e :=
    fun _ _ h => Subtype.ext (congrArg (fun w : MovingStart k => w.val) h)
  exact (moving_axes hk).1.precomp he

private theorem moving_axial_tail (hk : 3 ≤ k) (V : Sites k)
    (l : ∀ v : ↥V, layer v.val = 0) (a : Site k → ℂ)
    {C r : ℝ} (hC : 0 < C) (ha : ∑ v ∈ V, ‖a v‖ ^ 2 ≤ C) (hr : 0 < r) :
    (axesLaw k).real {D | r ≤ ‖∑ v ∈ V, a v * (axialProduct D v : ℂ)‖} ≤
      4 * Real.exp (-r ^ 2 / (8 * C)) := by
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  let g (v : ↥V) (D : Axes k) := axialProduct D v.val
  have hi : iIndepFun g (axesLaw k) := axial_precomp hk V l
  have hg (v : ↥V) : HasSubgaussianMGF (g v) 1 (axesLaw k) := axial_mgf hk v.val
  have ha' : ∑ v : ↥V, ‖a v.val‖ ^ 2 ≤ C :=
    (Finset.sum_coe_sort V (fun v => ‖a v‖ ^ 2)).le.trans ha
  have h := Moving.weighted_tail hi hg Finset.univ (fun v => a v.val) hC ha' hr
  have he (D : Axes k) : (∑ v ∈ V, a v * (axialProduct D v : ℂ)) =
      ∑ v : ↥V, a v.val * (g v D : ℂ) :=
    (Finset.sum_coe_sort V (fun v => a v * (axialProduct D v : ℂ))).symm
  simp_rw [he]
  exact h

private theorem moving_retained (hk : 3 ≤ k) (u : Path k) (hu : InLayer u)
    (b : ℕ → ℂ) (hb : UnitWeights b) (j : ℕ) (T : Finset ℕ) (hT : T ⊆ block j)
    (M : ℕ) (hp : 0 < M) (hc : ∀ v ∈ T.image u,
      (T.filter fun n => u n = v).card * M ≤ 2 ^ j)
    {δ : ℝ} (hδ : 0 < δ) :
    (axesLaw k).real {D | δ * 2 ^ j ≤ ‖∑ n ∈ T, b n * (axialProduct D (u n) : ℂ)‖} ≤
      4 * Real.exp (-(δ^2/8) * M) := by
  let V := T.image u
  let a (v : Site k) := ∑ n ∈ T with u n = v, b n
  have ha := moving_energy u b hb j T hT M hp hc
  have l (v : ↥V) : layer v.val = 0 := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp v.property
    rw [← he]
    exact hu n (moving_pos (hT hn))
  have he (D : Axes k) :
      (∑ n ∈ T, b n * (axialProduct D (u n) : ℂ)) =
        ∑ v ∈ V, a v * (axialProduct D v : ℂ) := by
    have hmap : ∀ n ∈ T, u n ∈ V := fun n hn => Finset.mem_image_of_mem _ hn
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun n => b n * (axialProduct D (u n) : ℂ))]
    apply Finset.sum_congr rfl
    intro v _
    unfold a
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    rw [(Finset.mem_filter.mp hn).2]
  simp_rw [he]
  refine (moving_axial_tail hk V l a (C := ((2 : ℝ)^j)^2 / M) (by positivity) ha
    (mul_pos hδ (by positivity))).trans ?_
  apply le_of_eq
  congr 2
  field_simp

theorem moving_tail {k : ℕ} (hk : 3 ≤ k) (u : Path k) (hu : InLayer u)
    (b : ℕ → ℂ) (hb : UnitWeights b) (j : ℕ) (S : Finset ℕ) (hS : S ⊆ block j)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    (axesLaw k).real {D | 2 * δ * 2 ^ j ≤ ‖∑ n ∈ S, b n * (axialProduct D (u n) : ℂ)‖} ≤
      4 * Real.exp (-(δ^2/8) * occupation u j δ) := by
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  obtain ⟨hp, G, hG, hc⟩ := moving_discard u j hδ hδ'
  let T := S.filter fun n => u n ∉ G
  let A := S.filter fun n => u n ∈ G
  have ht : T ⊆ block j := (Finset.filter_subset _ _).trans hS
  have hret (v) (hv : v ∈ T.image u) :
      (T.filter fun n => u n = v).card * occupation u j δ ≤ 2 ^ j := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    refine le_trans ?_ (hc _ (Finset.mem_filter.mp hn).2)
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset_filter _ ht))
  refine (measureReal_mono ?_).trans (moving_retained hk u hu b hb j T ht _ hp hret hδ)
  intro D hD
  let f (n : ℕ) := b n * (axialProduct D (u n) : ℂ)
  have ha : ‖∑ n ∈ A, f n‖ < δ * 2 ^ j := by
    have hcard : A.card ≤ visits u j G :=
      Finset.card_le_card (Finset.filter_subset_filter _ hS)
    refine lt_of_le_of_lt (moving_bound_sum f (moving_axial_weights b hb u D) _
      (fun _ hn => moving_pos (hS (Finset.mem_filter.mp hn).1))) ?_
    exact lt_of_le_of_lt (by exact_mod_cast hcard) hG
  have he : (∑ n ∈ A, f n) + (∑ n ∈ T, f n) = ∑ n ∈ S, f n :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change 2 * δ * 2 ^ j ≤ ‖∑ n ∈ S, f n‖ at hD
  rw [← he] at hD
  change δ * 2 ^ j ≤ ‖∑ n ∈ T, f n‖
  linarith [hD.trans (norm_add_le _ _)]

private def gridSet (p i j : ℕ) :=
  (block j).filter fun n => n < 2 ^ j + i * (2 ^ j / p + 1)

private theorem grid_interpolate (p : ℕ) (hp : 0 < p) (j : ℕ) (f : ℕ → ℂ)
    (hb : UnitWeights f)
    (hg : ∀ i : Fin p, ‖∑ n ∈ gridSet p i.val j, f n‖ < 2 * (1 / (p : ℝ)) * 2 ^ j)
    (N : ℕ) (hN : 2 ^ j ≤ N) (hN' : N ≤ 2 ^ (j + 1)) :
    ‖∑ n ∈ Finset.Ico (2 ^ j) N, f n‖ ≤ 3 * (1 / (p : ℝ)) * 2 ^ j := by
  let L : ℕ := 2 ^ j
  let d := L / p + 1
  have hd : 0 < d := Nat.succ_pos _
  have hL : N - L ≤ L := by rw [pow_succ] at hN'; unfold L; omega
  let i : Fin p := ⟨(N - L) / d,
    (Nat.div_lt_iff_lt_mul hd).mpr (hL.trans_lt (Nat.lt_mul_div_succ L hp))⟩
  let K := L + i.val * d
  have hK : 2 ^ j ≤ K := Nat.le_add_right _ _
  have hKN : K ≤ N := by
    change L + ((N - L) / d) * d ≤ N
    change L ≤ N at hN
    have := Nat.div_mul_le_self (N - L) d
    omega
  have hNK : N - K ≤ L / p := by
    have h := Nat.mod_lt (N - L) hd
    have hdiv := Nat.mod_add_div (N - L) d
    rw [Nat.mul_comm d] at hdiv
    change N - (L + ((N - L) / d) * d) ≤ L / p
    have : d = L / p + 1 := rfl
    omega
  have he : gridSet p i.val j = Finset.Ico (2 ^ j) K := by
    ext n
    change n ∈ (block j).filter (fun n => n < K) ↔ _
    simp only [block, Finset.mem_filter, Finset.mem_Ico]
    omega
  have hs := hg i
  rw [he] at hs
  have hrest : ‖∑ n ∈ Finset.Ico K N, f n‖ ≤ 1 / (p : ℝ) * 2 ^ j := by
    refine (moving_bound_sum f hb _ (fun n hn => lt_of_lt_of_le
      (by positivity : 0 < 2 ^ j) (hK.trans (Finset.mem_Ico.mp hn).1))).trans ?_
    rw [Nat.card_Ico, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right p hNK).trans (Nat.div_mul_le_self L p)
  rw [← Finset.sum_Ico_consecutive f hK hKN]
  exact (norm_add_le _ _).trans (by linarith)

private theorem moving_from_prefixes (f : ℕ → ℂ)
    (h : ∀ m : ℕ, ∀ᶠ j in atTop, ∀ N : ℕ, 2 ^ j ≤ N → N ≤ 2 ^ (j+1) →
      ‖∑ n ∈ Finset.Ico (2 ^ j) N, f n‖ ≤ 3 * (1 / ((m+2 : ℕ) : ℝ)) * 2 ^ j) :
    Tendsto (avg f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 12)
  let c := 3 * (1 / ((m+2 : ℕ) : ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hc' : 2 * c < ε / 2 := by
    have hdiv : 1 / ((m+2 : ℕ) : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    unfold c
    linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h m)
  let P (N : ℕ) := ∑ n ∈ Finset.Ico 1 N, f n
  let C := ‖P (2 ^ J)‖
  have hB (j : ℕ) (hj : J ≤ j) : ‖P (2 ^ j)‖ ≤ C + c * 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ j hj ih =>
      have hle : (2:ℕ)^j ≤ 2^(j+1) :=
        pow_le_pow_right₀ (by decide) (Nat.le_succ j)
      have ht := hJ j hj _ hle le_rfl
      change ‖_‖ ≤ c * 2 ^ j at ht
      have he : P (2 ^ (j+1)) = P (2 ^ j) + ∑ n ∈ block j, f n :=
        (Finset.sum_Ico_consecutive f (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) hle).symm
      rw [he, pow_succ]
      exact (norm_add_le _ _).trans ((add_le_add ih ht).trans (by linarith))
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (ε / 2))
  filter_upwards [eventually_ge_atTop (2 ^ J), eventually_ge_atTop K] with N hN hN'
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  let j := Nat.log 2 N
  have hl : 2 ^ j ≤ N := Nat.pow_log_le_self 2 hp.ne'
  have hu : N + 1 ≤ 2 ^ (j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hj : J ≤ j := by
    by_contra! hj
    have hlj := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show j+1 ≤ J from hj)
    omega
  have ht := hJ j hj (N + 1) (by omega) hu
  have he : P (N+1) = P (2 ^ j) + ∑ n ∈ Finset.Ico (2 ^ j) (N+1), f n :=
    (Finset.sum_Ico_consecutive f (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (by omega)).symm
  have hn : ‖P (N+1)‖ ≤ C + 2 * c * 2 ^ j := by
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (hB j hj) ht).trans ?_)
    unfold c
    linarith
  have hcn : C < ε / 2 * (N : ℝ) :=
    (div_lt_iff₀' (half_pos hε)).mp (hK.trans_le (by exact_mod_cast hN'))
  rw [dist_zero_right, avg, norm_div, Complex.norm_natCast, div_lt_iff₀ (by positivity),
    ← Finset.Ico_add_one_right_eq_Icc]
  have hsmall := (mul_le_mul_of_nonneg_left (by exact_mod_cast hl : (2 : ℝ)^j ≤ N)
    (by positivity : 0 ≤ 2*c)).trans_lt (mul_lt_mul_of_pos_right hc' (by positivity))
  exact hn.trans_lt (by linarith)

theorem moving_grid {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℕ → ℂ) (hb : ∀ x, UnitWeights (f x))
    (ht : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ S : ℕ → Finset ℕ, (∀ j, S j ⊆ block j) →
      ∀ᵐ x ∂μ, ∀ᶠ j in atTop, ‖∑ n ∈ S j, f x n‖ < 2 * δ * 2 ^ j) :
    ∀ᵐ x ∂μ, Tendsto (avg (f x)) atTop (𝓝 0) := by
  have hg (m : ℕ) : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, ∀ N : ℕ, 2 ^ j ≤ N → N ≤ 2 ^ (j+1) →
      ‖∑ n ∈ Finset.Ico (2 ^ j) N, f x n‖ ≤ 3 * (1 / ((m+2 : ℕ) : ℝ)) * 2 ^ j := by
    let p := m + 2
    have hp : 0 < p := by omega
    have hi (i : Fin p) := ht (1 / (p:ℝ)) (by positivity)
      (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < p))
      (gridSet p i.val) (fun _ => Finset.filter_subset _ _)
    filter_upwards [ae_all_iff.mpr hi] with x hx
    filter_upwards [eventually_all.mpr hx] with j hj
    exact grid_interpolate p hp j _ (hb x) hj
  filter_upwards [ae_all_iff.mpr hg] with x hx
  exact moving_from_prefixes _ hx

theorem moving_sufficient {k : ℕ} (hk : 3 ≤ k) (u : Path k) (hu : InLayer u)
    (hh : HeavyVisits u) (b : ℕ → ℂ) (hb : UnitWeights b) :
    ∀ᵐ D ∂axesLaw k, Tendsto (avg fun n => b n * axialProduct D (u n)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (axesLaw k) := by unfold axesLaw; infer_instance
  apply moving_grid (axesLaw k) (fun D n => b n * (axialProduct D (u n) : ℂ))
    (moving_axial_weights b hb u)
  intro δ hδ hδ' S hS
  let E (j : ℕ) := {D : Axes k |
    2 * δ * 2 ^ j ≤ ‖∑ n ∈ S j, b n * (axialProduct D (u n) : ℂ)‖}
  have he : Summable (fun j => (axesLaw k).real (E j)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun j => moving_tail hk u hu b hb j (S j) (hS j) hδ hδ')
      ((moving_exponential u hh hδ hδ' (by positivity : 0 < δ^2 / 8)).mul_left 4)
  simpa only [E, Set.mem_ofPred_eq, not_le] using Moving.ae_of_summable_real E he

end StationaryWords.Fields
