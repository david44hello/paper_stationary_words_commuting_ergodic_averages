-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpData

/-!
# Deterministic grids for bounded averages (§4.5)

Subdivide each dyadic range into
`2^s` equal parts. The step is integral since the exponent is at least
`2^s ≥ s`. We use left endpoints, so each group needs at most `4^s` lengths.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Walks.Jumps
open Filter Topology

/-- Left endpoints in the dyadic ranges with exponents in [2^s, 2^(s+1)). -/
def grid (s : ℕ) : Finset ℕ :=
  ((Finset.Ico (2 ^ s) (2 ^ (s + 1))) ×ˢ Finset.range (2 ^ s)).image
    fun p : ℕ × ℕ => 2 ^ p.1 + p.2 * 2 ^ (p.1 - s)

private theorem block_width {s k : ℕ} (hk : 2 ^ s ≤ k) :
    2 ^ s * 2 ^ (k - s) = (2 : ℕ) ^ k := by
  have hs : s < 2 ^ s := Nat.lt_pow_self (by decide)
  rw [← pow_add, Nat.add_sub_of_le (hs.le.trans hk)]

private theorem grid_bounds {s n : ℕ} (h : n ∈ grid s) :
    2 ^ (2 ^ s : ℕ) ≤ n ∧ n ≤ cap s := by
  obtain ⟨⟨k, i⟩, hp, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hk, hi⟩ := Finset.mem_product.mp hp
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hk
  refine ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans (Nat.le_add_right _ _), ?_⟩
  calc
    2 ^ k + i * 2 ^ (k - s) ≤ 2 ^ k + 2 ^ s * 2 ^ (k - s) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.mem_range.mp hi).le) _
    _ = 2 ^ (k + 1) := by rw [block_width hl, pow_succ, mul_two]
    _ ≤ cap s := Nat.pow_le_pow_right (by decide : 0 < 2) hr

theorem grid_range {s n : ℕ} (h : n ∈ grid s) : 1 ≤ n ∧ n ≤ cap s :=
  ⟨(Nat.one_le_pow _ _ (by decide : 0 < 2)).trans (grid_bounds h).1, (grid_bounds h).2⟩

theorem grid_size : ∀ᶠ s : ℕ in atTop, (grid s).card ≤ 4 ^ s := by
  refine Eventually.of_forall fun s => Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Ico, Finset.card_range, pow_succ, mul_two,
    Nat.add_sub_cancel, ← mul_pow]
  norm_num

theorem grid_log : ∀ᶠ s : ℕ in atTop, ∀ n ∈ grid s,
    Real.log (s : ℝ) / 2 ≤ Real.log (Real.log (Real.log (n : ℝ))) := by
  filter_upwards [eventually_ge_atTop 16] with s hs n hn
  have hs' : (16 : ℝ) ≤ s := by exact_mod_cast hs
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1
    norm_num
  have hpow : (2 : ℝ) ^ (2 ^ s : ℕ) ≤ n := by exact_mod_cast (grid_bounds hn).1
  have hlog : (2 : ℝ) ^ s / 2 ≤ Real.log n := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hpow)
    rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left htwo (by positivity)
  have hloglog : (s : ℝ) / 4 ≤ Real.log (Real.log n) := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hlog)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    nlinarith
  refine le_trans ?_ (Real.log_le_log (by positivity) hloglog)
  have hsq : Real.log ((4 : ℝ) ^ 2) ≤ Real.log s :=
    Real.log_le_log (by positivity) (by norm_num; exact hs)
  rw [Real.log_pow, Nat.cast_ofNat] at hsq
  rw [Real.log_div (by positivity) (by norm_num)]
  linarith

theorem grid_large (M : ℕ) : ∀ᶠ s : ℕ in atTop, ∀ n ∈ grid s, M ≤ n := by
  filter_upwards [eventually_ge_atTop M] with s hs n hn
  have h₁ : s < 2 ^ s := Nat.lt_pow_self (by decide)
  have h₂ : 2 ^ s < 2 ^ (2 ^ s : ℕ) := Nat.lt_pow_self (by decide)
  exact hs.trans (h₁.le.trans (h₂.le.trans (grid_bounds hn).1))

/-- Round down within one dyadic range. The shortfall is less than one step. -/
private theorem grid_near {s k n : ℕ} (hk : 2 ^ s ≤ k) (hk' : k < 2 ^ (s + 1))
    (hn : 2 ^ k ≤ n) (hn' : n < 2 ^ (k + 1)) :
    ∃ m ∈ grid s, m ≤ n ∧ (n - m) * 2 ^ s ≤ n := by
  let d := 2 ^ (k - s)
  have hd : 0 < d := by unfold d; positivity
  let i := (n - 2 ^ k) / d
  have hi : i < 2 ^ s := by
    apply (Nat.div_lt_iff_lt_mul hd).2
    rw [show 2 ^ s * d = 2 ^ k from block_width hk]
    rw [pow_succ, mul_two] at hn'
    omega
  have heq : (n - 2 ^ k) % d + i * d = n - 2 ^ k := by
    rw [Nat.mul_comm i]
    exact Nat.mod_add_div _ _
  have hrem := Nat.mod_lt (n - 2 ^ k) hd
  refine ⟨2 ^ k + i * d, Finset.mem_image.mpr ⟨(k, i), Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨hk, hk'⟩, Finset.mem_range.mpr hi⟩, rfl⟩, by omega, ?_⟩
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (show n - (2 ^ k + i * d) ≤ d by omega)).trans
    ((block_width hk).le.trans hn)

/-- A prefix of length `m` contributes at most the modulus of its own mean.
The remaining terms cost at most the relative gap. -/
private theorem mean_bound (u : ℕ → ℝ) (hu : ∀ n, 1 ≤ n → |u n| ≤ 1)
    {s m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hgap : (n - m) * 2 ^ s ≤ n) :
    |mean u n| ≤ |mean u m| + ((2 : ℝ) ^ s)⁻¹ := by
  have hn : 0 < n := hm.trans hmn
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc le_rfl hmn
  have htail : |∑ i ∈ Finset.Icc 1 n \ Finset.Icc 1 m, u i| ≤ ((2 : ℝ) ^ s)⁻¹ * n := by
    calc
      _ ≤ ∑ i ∈ Finset.Icc 1 n \ Finset.Icc 1 m, (1 : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
          hu i (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).1)
      _ = ((n - m : ℕ) : ℝ) := by simp [Finset.card_sdiff_of_subset hsub, Nat.card_Icc]
      _ ≤ _ := by
        rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact_mod_cast hgap
  have hhead : |∑ i ∈ Finset.Icc 1 m, u i| ≤ |mean u m| * n := by
    calc
      _ = |mean u m| * m := by
        rw [mean, abs_div, Nat.abs_cast, div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (abs_nonneg _)
  rw [mean, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), ← Finset.sum_sdiff hsub,
    add_mul, add_comm (|mean u m| * n)]
  exact (abs_add_le _ _).trans (add_le_add htail hhead)

theorem tendsto_of_grid (u : ℕ → ℝ) (hu : ∀ n, 1 ≤ n → |u n| ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop, ∀ n ∈ grid s, |mean u n| < ε) :
    Tendsto (mean u) atTop (𝓝 0) := by
  have hlog : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (2 ^ b)).mono fun _ hb =>
      Nat.le_log_of_pow_le (by decide) hb
  have hmesh : Tendsto (fun s : ℕ => ((2 : ℝ) ^ s)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := half_pos hε
  filter_upwards [eventually_ge_atTop 2,
    (hlog.comp hlog).eventually (h _ he),
    (hlog.comp hlog).eventually (hmesh.eventually (gt_mem_nhds he))] with n hn hsmall hstep
  have hk := Nat.log_pos (by decide : 1 < 2) hn
  obtain ⟨m, hm, hmn, hgap⟩ := grid_near (Nat.pow_log_le_self 2 hk.ne')
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 n))
    (Nat.pow_log_le_self 2 (by omega : n ≠ 0)) (Nat.lt_pow_succ_log_self (by decide) n)
  rw [Real.dist_eq, sub_zero]
  exact (mean_bound u hu (grid_range hm).1 hmn hgap).trans_lt
    ((add_lt_add (hsmall m hm) hstep).trans_eq (add_halves ε))

end StationaryWords.Walks.Jumps
