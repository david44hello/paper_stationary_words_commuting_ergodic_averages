-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SelfPathsPieces
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.SelfPaths
open Filter Topology
open scoped unitInterval

/-! Replacing a tuple of partners by a matching prefix. Each incorrect
letter changes the signed sum by two. The estimate holds for all shorter
prefixes simultaneously. -/

variable {d N : ℕ}

def partners (d : ℕ) (z : Word) (e : ℕ → Bool) (i : Fin d) : Word :=
  if e i.val then z else fun k => !(z k)

def product (a z : Word) (n : ℕ) : ℝ := sign (a n) * sign (z n)

private theorem one_error (a z : Word) (n : ℕ) (e : ℕ → Bool) (i : Fin d) :
    |product a z n - sign (e i.val)| =
      2 * (if a n ≠ partners d z e i n then (1:ℝ) else 0) := by
  unfold product partners sign
  cases e i.val <;> cases a n <;> cases hz : z n <;> norm_num [hz]

theorem prefix_error (hd : 0 < d) (a z : Word) (e : ℕ → Bool) {m : ℕ} (hm : m ≤ N) :
    |prefixSum (product a z) m / N - prefixSum (predicted hd e N) m / N| ≤
      2 * pieceError hd a (partners d z e) N := by
  rw [← sub_div, abs_div, Nat.abs_cast, pieceError, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  unfold prefixSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs : Finset.Icc 1 m ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨h₁,h₂.trans hm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  simp only [predicted, one_error, ← Finset.mul_sum, Finset.sum_boole, le_refl]

private theorem product_bound (a z : Word) (n : ℕ) : |product a z n| = 1 := by
  unfold product
  cases a n <;> cases z n <;> norm_num [sign]

private theorem prefix_change (a z : Word) {m n : ℕ} (hmn : m ≤ n) :
    |prefixSum (product a z) n - prefixSum (product a z) m| ≤ (n:ℝ) - m := by
  rw [prefix_diff _ hmn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [product_bound, Nat.card_Ioc, Nat.cast_sub hmn]

/-- The index j*N/d is a lower integer approximation to the mesh time.
The leftover interval has normalized length at most 1/d + 1/N. -/
private lemma leftover (hd : 0 < d) (hN : 0 < N) {j : ℕ} {t : I}
    (hj : j ≤ d) (hjt : (j:ℝ)/d ≤ (t:ℝ)) (hnear : dist t (stamp j d) ≤ 1 / (d:ℝ)) :
    j*N/d ≤ ⌊(t:ℝ) * N⌋₊ ∧
    ((⌊(t:ℝ) * N⌋₊:ℝ) - (j*N/d : ℕ)) / N ≤ 1/(d:ℝ) + 1/(N:ℝ) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have h₁ : ((j*N/d : ℕ):ℝ) * d ≤ (j:ℝ)*N := by
    exact_mod_cast Nat.div_mul_le_self (j*N) d
  have h₂ : (j:ℝ)*N ≤ ((j*N/d : ℕ):ℝ) * d + d := by
    have hh : j*N ≤ j*N/d*d + d := by
      have hm := Nat.mod_lt (j*N) hd
      have he := Nat.mod_add_div (j*N) d
      rw [Nat.mul_comm d] at he
      omega
    exact_mod_cast hh
  have hc : ((j*N/d : ℕ):ℝ) ≤ (t:ℝ) * N := by
    apply le_of_mul_le_mul_right _ hdr
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hdr).mp hjt) hNr.le
    linarith
  refine ⟨Nat.le_floor hc, ?_⟩
  change dist (t:ℝ) (stamp j d : ℝ) ≤ _ at hnear
  rw [Real.dist_eq, stamp_val hj, abs_of_nonneg (sub_nonneg.mpr hjt)] at hnear
  have hf := Nat.floor_le (mul_nonneg t.property.1 hNr.le)
  field_simp at hnear ⊢
  linarith [mul_le_mul_of_nonneg_right hnear hNr.le, mul_le_mul_of_nonneg_right hf hdr.le]

theorem uniform_error (hd : 0 < d) (a z : Word) {f : I → ℝ} (hzero : f 0 = 0)
    (hf : LipschitzWith 1 f) (hN : d ≤ N)
    (he : pieceError hd a (partners d z (slope f d)) N ≤ 1/(d:ℝ))
    (hi : ∀ j ≤ d, |ideal hd (slope f d) j N - level f d j| ≤ 1/(d:ℝ))
    (t : I) : dist (pathValue a z N t) (f t) ≤ 7 / (d:ℝ) := by
  have hp := hd.trans_le hN
  obtain ⟨j,hj,hjt,hnear⟩ := mesh_point hd t
  obtain ⟨hle,hl⟩ := leftover hd hp hj hjt hnear
  have hm : j*N/d ≤ N := by
    have h := Nat.floor_le (mul_nonneg t.property.1 (Nat.cast_nonneg (α := ℝ) N))
    have h' := h.trans (mul_le_of_le_one_left (Nat.cast_nonneg N) t.property.2)
    exact hle.trans (Nat.cast_le.mp h')
  have h₁ : |pathValue a z N t - prefixSum (product a z) (j*N/d) / N| ≤
      1/(d:ℝ) + 1/(N:ℝ) := by
    rw [pathValue, ← div_eq_inv_mul, ← sub_div, abs_div, Nat.abs_cast]
    exact (div_le_div_of_nonneg_right (prefix_change a z hle) (Nat.cast_nonneg N)).trans hl
  have h₂ := (prefix_error hd a z (slope f d) hm).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
  have h₃ := hi j hj
  unfold ideal at h₃
  have h₄ := level_close hzero hf d j hj
  have h₅ := (lip_bound hf t (stamp j d)).trans hnear
  have h₆ : 1/(N:ℝ) ≤ 1/(d:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hN)
  rw [Real.dist_eq, abs_le]
  rw [show 7 / (d:ℝ) = 7 * (1/(d:ℝ)) by ring]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp h₄,abs_le.mp h₅]

end StationaryWords.Shift.SelfPaths
