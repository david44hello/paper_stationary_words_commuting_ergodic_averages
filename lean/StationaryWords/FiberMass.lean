-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FiberCount
public import StationaryWords.FiberDensity
public import StationaryWords.GridExtend
public import StationaryWords.GridTestLimits
public import StationaryWords.GridSqueeze
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}
    {B A : Set Y} {γ : Measure (Word R)} {κ : Measure (Grid k m R)}

def MassBound (X : Model k R Y) (B : Set Y) (m : ℕ) : Prop :=
  ∀ C ⊆ B, MeasurableSet C → ∀ D : ℝ,
    (∀ i, ∃ p, Tendsto (matchRate X C i) atTop (𝓝 p) ∧ p ≤ D) →
    X.μ.real C ^ (m^k) ≤ ((m^k).choose 2 : ℝ) * D

/-- Once all the one-axis limits are at most D, the same holds for all
the finitely many pair contributions up to any positive tolerance. -/
theorem mass_of_collision (h : Acts X V) (hB : MeasurableSet B)
    (hf : ForcesRepeat k m γ) (hκ : Coupling γ κ) (hr : Realizations X V B κ)
    (hm : 2 ≤ m)
    (hcol : ∀ C, MeasurableSet C → ∀ H, 1 ≤ H → ∀ a b : Vertex k m, ∀ i, a i ≠ b i →
      (∑ v : Draw k m H, X.μ.real (collision X V C a b v)) /
        Fintype.card (Draw k m H) ≤ square X C i H)
    (hsq : ∀ C, MeasurableSet C → ∀ i p, Tendsto (matchRate X C i) atTop (𝓝 p) →
      Tendsto (square X C i) atTop (𝓝 p)) :
    MassBound X B m := by
  intro C hs hc D hd
  have ht : Tendsto (fun r : ℝ => ((m^k).choose 2 : ℝ) * r) (𝓝[>] D)
      (𝓝 (((m^k).choose 2 : ℝ) * D)) :=
    (continuous_const.mul continuous_id).continuousWithinAt.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hD
  have hb (i : Fin k) : ∀ᶠ H : ℕ in atTop, square X C i H < r := by
    obtain ⟨p,hp,hp'⟩ := hd i
    exact (hsq C hc i p hp).eventually_lt_const (hp'.trans_lt hD)
  obtain ⟨H,hh,hH⟩ := ((eventually_ge_atTop 1).and (eventually_all.mpr hb)).exists
  refine finite_pair_bound h hB hc hs hf hκ hr hm hh ?_
  intro p hp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Finset.mem_offDiag.mp hp).2.2
  exact (hcol C hc H hh _ _ i hi).trans (hH i).le

private theorem limit_dom [IsProbabilityMeasure γ] {N : ℕ → ℕ}
    {C : Set (Word R)} (hc : IsCompact C) (hs : starts X B C ⊆ A) (ha : MeasurableSet A)
    (hn : Tendsto N atTop atTop) (ht : AveragesTo X A N γ)
    {i : Fin k} {p : ℝ} (hp : Tendsto (matchRate X (starts X B C) i) atTop (𝓝 p)) :
    p ≤ X.μ.real A * γ.real C := by
  have := X.prob
  have hl : Tendsto (fun r : ℝ => X.μ.real A * r) (𝓝[>] (γ.real C))
      (𝓝 (X.μ.real A * γ.real C)) :=
    (continuous_const.mul continuous_id).continuousWithinAt.tendsto
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hlt := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top γ C)).mpr hr
  obtain ⟨U,hsub,hU,hu⟩ := Set.exists_isOpen_lt_of_lt _ _ hlt
  obtain ⟨f,hone,hf,hint⟩ := open_test (γ := γ) hc hU hsub
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hint.trans (ENNReal.toReal_lt_of_lt_ofReal hu).le) (measureReal_nonneg (μ := X.μ) (s := A)))
  refine le_of_tendsto_of_tendsto (hp.comp hn) (ht f) (Eventually.of_forall fun j => ?_)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => ?_) (Nat.cast_nonneg (N j))
  refine le_trans ?_ (return_majorant hc hs ha f hone hf n)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro y hy
  exact ⟨show shift n (X.word y) ∈ C from hy.2.2 ▸
    (show X.word ((X.T i)^[n] y) ∈ C from hy.2.1.1),hy.1⟩

theorem sharp_image_estimate (hmass : MassBound X B m) (hB : MeasurableSet B)
    (hγ : Stationary (shift 1) γ) (hi : Integrated X B γ)
    (hg : Ergodic (shift 1) γ → X.genericOn B γ)
    (ht : ∀ C, MeasurableSet C → ∀ i, Convergent X C i)
    (hk : 1 ≤ k) (hm : 2 ≤ m) :
    ImageBounds X B γ (m^k) ((m^k).choose 2) := by
  have := X.prob
  have := hγ.1
  have : IsFiniteMeasure (X.imageLaw B) := by unfold Model.imageLaw; infer_instance
  obtain ⟨N,hN⟩ := hi
  let K := (m^k).choose 2
  have hr : 2 ≤ m^k := hm.trans (by simpa using
    (Nat.pow_le_pow_right (by omega : 0 < m) hk))
  have hcompact (C : Set (Word R)) (hc : IsCompact C) (A : Set Y)
      (hs : starts X B C ⊆ A) (ha : MeasurableSet A) (he : AveragesTo X A N γ) :
      X.μ.real (starts X B C) ^ (m^k) ≤ K * (X.μ.real A * γ.real C) := by
    have hC := starts_measurable X hB hc
    apply hmass _ inter_subset_right hC
    intro i
    obtain ⟨p,hp,_⟩ := match_limit hC (ht _ hC i)
    exact ⟨p,hp,limit_dom hc hs ha hN.2.2.1 he hp⟩
  constructor
  · apply extend_bound _ _ (by omega) _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (measure_ne_top _ _))
    intro C hc
    rw [starts_real X B hc,ENNReal.toReal_mul,ENNReal.toReal_natCast,mul_assoc]
    exact hcompact C hc B inter_subset_right hB (estimates_integrated hN)
  intro h
  apply extend_bound _ _ (by omega) (K:ℝ≥0∞) (ENNReal.natCast_ne_top _)
  intro C hc
  rw [starts_real X B hc,ENNReal.toReal_natCast]
  by_cases hz : X.μ.real (starts X B C) = 0
  · rw [hz, zero_pow (by omega : m^k-1 ≠ 0)]
    positivity
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ m^k),mul_assoc,mul_comm (γ.real C)]
  exact hcompact C hc _ (Subset.refl _) (starts_measurable X hB hc)
    (estimates_generic hN.2.2.1 (h.elim hg id) inter_subset_right)

end StationaryWords.Words.Grids
