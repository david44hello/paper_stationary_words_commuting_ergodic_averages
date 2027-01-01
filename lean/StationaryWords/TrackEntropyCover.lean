-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TrackEntropyBlocks
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.TrackEntropy
open MeasureTheory Filter Topology
open scoped Classical

/-! ## Sample covers on finite binary blocks

Compare the block law with an equal mixture of one uniform law and one
independent bit-flip law per sample. The uniform component handles the
exceptional set. No disjointness or measurable choice of centers is needed.
-/

variable {n : ℕ} {ν : Law} {δ : ℝ}

def distance (u v : Block n) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

/-- Hamming balls of normalized radius δ, at offset k (starting at k+1). -/
def cover (k : ℕ) (D : Finset (Block n)) (δ : ℝ) : Set Word :=
  {x | ∃ v ∈ D, (distance (window k n x) v : ℝ) ≤ δ * n}

theorem measurableSet_cover (k : ℕ) (D : Finset (Block n)) (δ : ℝ) :
    MeasurableSet (cover k D δ) :=
  (measurable_window k n) (Set.toFinite
    {u : Block n | ∃ v ∈ D, (distance u v : ℝ) ≤ δ * n}).measurableSet

private def weight (δ : ℝ) (a b : Bool) : ℝ := if a ≠ b then δ else 1 - δ

private def noise (δ : ℝ) (v u : Block n) : ℝ :=
  ∏ i, weight δ (u i) (v i)

private theorem noise_sum (δ : ℝ) (v : Block n) : (∑ u, noise δ v u) = 1 := by
  have hw (b : Bool) : (∑ a : Bool, weight δ a b) = 1 := by
    cases b <;> simp [weight]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i a => weight δ a (v i))).symm.trans (by simp only [hw, Finset.prod_const_one])

private theorem weight_pos (hd : 0 < δ) (hd' : δ < 1) (a b : Bool) :
    0 < weight δ a b := by
  unfold weight
  split <;> linarith

private theorem noise_pos (hd : 0 < δ) (hd' : δ < 1) (v u : Block n) :
    0 < noise δ v u := Finset.prod_pos fun _ _ => weight_pos hd hd' _ _

private theorem noise_cost (hd : 0 < δ) (hd' : δ < 1/2) (v u : Block n)
    (hu : (distance u v : ℝ) ≤ δ * n) :
    -Real.log (noise δ v u) ≤ n * Real.binEntropy δ := by
  have hδ : δ ≤ 1 - δ := by linarith
  have he (a b : Bool) : Real.log (weight δ a b) =
      Real.log (1 - δ) - (if a ≠ b then 1 else 0) * (Real.log (1 - δ) - Real.log δ) := by
    by_cases h : a ≠ b <;> simp [weight, h]
  have hle := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (Real.log_le_log hd hδ))
  rw [noise, Real.log_prod (fun i _ => (weight_pos hd (by linarith : δ < 1) (u i) (v i)).ne')]
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]
  unfold distance at hle
  linarith

private def uniform (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹

private def mixture (D : Finset (Block n)) (δ : ℝ) (u : Block n) : ℝ :=
  (uniform n + ∑ v ∈ D, noise δ v u) / (D.card + 1 : ℝ)

private theorem mixture_sum (D : Finset (Block n)) (δ : ℝ) : ∑ u, mixture D δ u = 1 := by
  have hu : (∑ _ : Block n, uniform n) = 1 := by
    simp [uniform, Block]
  unfold mixture
  rw [← Finset.sum_div, Finset.sum_add_distrib, hu, Finset.sum_comm]
  simp only [noise_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [add_comm, div_self (by positivity)]

private theorem mixture_pos (hd : 0 < δ) (hd' : δ < 1) (D : Finset (Block n)) (u : Block n) :
    0 < mixture D δ u := by
  have hu : 0 < uniform n := by unfold uniform; positivity
  exact div_pos (add_pos_of_pos_of_nonneg hu
    (Finset.sum_nonneg fun v _ => (noise_pos hd hd' v u).le)) (by positivity)

private theorem mixture_cost (D : Finset (Block n)) (u : Block n)
    {w : ℝ} (hw : 0 < w) (hle : w ≤ uniform n + ∑ v ∈ D, noise δ v u) :
    -Real.log (mixture D δ u) ≤ Real.log (D.card + 1 : ℝ) + -Real.log w := by
  have hden : 0 < (D.card + 1 : ℝ) := by positivity
  have hlog := Real.log_le_log (div_pos hw hden) (div_le_div_of_nonneg_right hle hden.le)
  rw [Real.log_div hw.ne' hden.ne'] at hlog
  unfold mixture
  linarith

/-- A finite block estimate in nats. An extra uniform component costs
one more index, and gives a worst-case cost of n log 2 on the exceptional set. -/
theorem blockEntropy_le_of_cover (hs : Stationary ν) (k : ℕ) (D : Finset (Block n))
    (hd : 0 < δ) (hd' : δ < 1/2)
    (hc : 1 - δ ≤ (ν : Measure Word).real (cover k D δ)) :
    Walks.blockEntropy ν n ≤ Real.log (D.card + 1 : ℝ) + n * Real.binEntropy δ +
      δ * (n * Real.log 2) := by
  have hd₁ : δ < 1 := by linarith
  let base := Real.log (D.card + 1 : ℝ) + n * Real.binEntropy δ
  let fee := (n : ℝ) * Real.log 2
  let good (u : Block n) := ∃ v ∈ D, (distance u v : ℝ) ≤ δ * n
  let cost (u : Block n) := base + if good u then 0 else fee
  have hcost (u : Block n) : -Real.log (mixture D δ u) ≤ cost u := by
    unfold cost
    split
    · rename_i h
      obtain ⟨v, hv, hclose⟩ := h
      have hle : noise δ v u ≤ ∑ z ∈ D, noise δ z u :=
        Finset.single_le_sum (fun z _ => (noise_pos hd hd₁ z u).le) hv
      rw [add_zero]
      refine (mixture_cost D u (noise_pos hd hd₁ v u)
        (hle.trans (le_add_of_nonneg_left ?_))).trans ?_
      · unfold uniform
        positivity
      exact add_le_add le_rfl (noise_cost hd hd' v u hclose)
    · have hu : 0 < uniform n := by unfold uniform; positivity
      refine (mixture_cost D u hu (le_add_of_nonneg_right
        (Finset.sum_nonneg fun v _ => (noise_pos hd hd₁ v u).le))).trans ?_
      have hbin := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.binEntropy_nonneg hd.le hd₁.le)
      unfold base fee uniform
      rw [Real.log_inv, neg_neg, Real.log_pow]
      exact add_le_add (le_add_of_nonneg_right hbin) le_rfl
  refine (entropy_le_cost hs k (mixture D δ) cost
    (fun u => (mixture_pos hd hd₁ D u).le) (mixture_sum D δ)
    (fun u _ => ⟨mixture_pos hd hd₁ D u, hcost u⟩)).trans ?_
  have hmeas := measurableSet_cover k D δ
  have hbad : (ν : Measure Word).real (cover k D δ)ᶜ ≤ δ := by
    rw [measureReal_compl hmeas, probReal_univ]
    linarith
  have he : (fun x => cost (window k n x)) = fun x =>
      base + (cover k D δ)ᶜ.indicator (fun _ => fee) x := by
    funext x
    by_cases h : good (window k n x)
    · have hx : x ∈ cover k D δ := h
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      simp only [cost, ite_eq_left h]
    · have hx : x ∈ (cover k D δ)ᶜ := h
      rw [Set.indicator_of_mem hx]
      simp only [cost, ite_eq_right h]
  have hfee : 0 ≤ fee := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  rw [he, integral_add (integrable_const _) ((integrable_const _).indicator hmeas.compl),
    integral_const, probReal_univ, one_smul, integral_indicator hmeas.compl,
    setIntegral_const, smul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad hfee)

/-- Arbitrarily good covers suffice. There is no requirement that each
length have a cover, and the offset may depend on the tolerance. -/
theorem entropy_zero_of_covers (hs : Stationary ν)
    (hcov : ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ (n k : ℕ) (D : Finset (Block n)), 0 < n ∧
        Real.log (D.card + 1 : ℝ) ≤ δ * n ∧
        1 - δ ≤ (ν : Measure Word).real (cover k D δ)) :
    Walks.HasEntropy ν 0 := by
  have h := entropy_subadditive hs
  have ht := h.tendsto_lim (rate_bddBelow ν)
  have h₀ : 0 ≤ h.lim := ge_of_tendsto ht (Eventually.of_forall (rate_nonneg ν))
  have h₁ : h.lim ≤ 0 := by
    have hcont : Continuous (fun δ : ℝ => δ + Real.binEntropy δ + δ * Real.log 2) :=
      (continuous_id.add Real.binEntropy_continuous).add (continuous_id.mul continuous_const)
    have hzero : Tendsto (fun δ : ℝ => δ + Real.binEntropy δ + δ * Real.log 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    apply ge_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with δ hd hd'
    obtain ⟨n, k, D, hn, hsize, hmass⟩ := hcov δ hd hd'
    refine (h.lim_le_div (rate_bddBelow ν) hn.ne').trans ?_
    apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
    refine (blockEntropy_le_of_cover hs k D hd hd' hmass).trans ?_
    linarith only [hsize]
  rw [le_antisymm h₁ h₀] at ht
  exact ht

end StationaryWords.Shift.TrackEntropy

namespace StationaryWords.Walks
open MeasureTheory Shift.TrackEntropy

/-- The cover criterion with the unbundled stationary law used in Section 4. -/
theorem entropy_zero_of_covers {ν : Law} (hs : Stationary ν)
    (hcov : ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ (n k : ℕ) (D : Finset (Block n)), 0 < n ∧
        Real.log (D.card + 1 : ℝ) ≤ δ * n ∧
        1 - δ ≤ ν.real (cover k D δ)) :
    HasEntropy ν 0 :=
  Shift.TrackEntropy.entropy_zero_of_covers (ν := ⟨ν, hs.1⟩) hs.2 hcov

end StationaryWords.Walks
