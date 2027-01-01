-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset
open scoped ENNReal

private def atomProb (a : Word) (n : ℕ) : Law :=
  ⟨((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ i ∈ range (n+1), Measure.dirac (S^[i] a), by
    constructor
    simp
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  ⟩

private theorem atomProb_integral (a : Word) (n : ℕ) (f : Word → ℝ) :
    (∫ x, f x ∂(atomProb a n : Measure Word)) =
      ((n+1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n+1), f (S^[i] a) := by
  simp only [atomProb, ProbabilityMeasure.coe_mk, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [integral_finsetSum_measure (fun i _ => integrable_dirac (by finiteness))]
  simp

private theorem atomProb_support (a : Word) {ν : Law} {u : ℕ → ℕ}
    (ht : Tendsto (atomProb a ∘ u) atTop (𝓝 ν)) :
    K ν ⊆ closure (Set.range fun n : ℕ => S^[n] a) := by
  let X := closure (Set.range fun n : ℕ => S^[n] a)
  have hc : IsClosed X := isClosed_closure
  have hx (n : ℕ) : (atomProb a n : Measure Word) X = 1 := by
    have hi (i : ℕ) : S^[i] a ∈ X := subset_closure (Set.mem_range_self i)
    simp [atomProb, hc.measurableSet, hi]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hc
  simp only [Function.comp_apply, hx, limsup_const] at h1
  apply Measure.support_subset_of_isClosed hc
  rw [mem_ae_iff, measure_compl hc.measurableSet (measure_ne_top _ _), measure_univ]
  exact tsub_eq_zero_of_le h1

private theorem atomProb_ext {ν ρ : Law}
    (he : ∀ f : Word → ℝ, Continuous f →
      (∫ x, f x ∂(ν : Measure Word)) = ∫ x, f x ∂(ρ : Measure Word)) : ν = ρ := by
  have ht : Tendsto (fun _ : ℕ => ν) atTop (𝓝 ρ) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    rw [← he _ f.continuous]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

private def atomAvg (f : Word → ℝ) (N : ℕ) (x : Word) :=
  (N : ℝ)⁻¹ * ∑ n ∈ range N, f (S^[n] x)

private theorem atomAvg_cont {f : Word → ℝ} (hf : Continuous f) (N : ℕ) :
    Continuous (atomAvg f N) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ => hf.comp (continuous_S.iterate i))

private theorem atomAvg_integral {ν : Law} (hν : Stationary ν) {f : Word → ℝ}
    (hf : Continuous f) (N : ℕ) (hN : 0 < N) :
    (∫ x, atomAvg f N x ∂(ν : Measure Word)) = ∫ x, f x ∂(ν : Measure Word) := by
  have hi (n : ℕ) : Integrable (fun x => f (S^[n] x)) (ν : Measure Word) :=
    (hf.comp (continuous_S.iterate n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (n : ℕ) : (∫ x, f (S^[n] x) ∂(ν : Measure Word)) =
      ∫ x, f x ∂(ν : Measure Word) := by
    rw [← integral_map (hν.iterate n).measurable.aemeasurable hf.aestronglyMeasurable,
      (hν.iterate n).map_eq]
  unfold atomAvg
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp only [he, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀
    (show (N : ℝ) ≠ 0 by positivity)]

private theorem atomAvg_on_closure (a : Word) (f : Word → ℝ) (hf : Continuous f)
    (ε c : ℝ) (N : ℕ)
    (h : ∀ b : ℕ, |(N : ℝ)⁻¹ * (∑ n ∈ range N, f (S^[b+n] a)) - c| ≤ ε) :
    ∀ x ∈ closure (Set.range fun n : ℕ => S^[n] a), |atomAvg f N x - c| ≤ ε := by
  have hc : IsClosed {x | |atomAvg f N x - c| ≤ ε} :=
    isClosed_le ((atomAvg_cont hf N).sub continuous_const).abs continuous_const
  refine closure_minimal ?_ hc
  rintro _ ⟨b,rfl⟩
  change |atomAvg f N (S^[b] a) - c| ≤ ε
  simpa only [atomAvg, ← Function.iterate_add_apply, Nat.add_comm _ b] using h b

theorem atomic_uniform_law (a : Word)
    (hu : ∀ f : Word → ℝ, Continuous f → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ,
      ∀ᶠ N : ℕ in atTop, ∀ b : ℕ,
        |(N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, f (S^[b+n] a)) - c| ≤ ε) :
    ∃ ν : Law, Stationary ν ∧ Minimal ν ∧ UniqueInvariant ν ∧
      K ν ⊆ closure (Set.range fun n : ℕ => S^[n] a) ∧
      ∀ f : Word → ℝ, Continuous f →
        Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (S^[n] a))
          atTop (𝓝 (∫ x, f x ∂(ν : Measure Word))) := by
  obtain ⟨ν, u, hmono, ht⟩ := CompactSpace.tendsto_subseq (atomProb a)
  let X := closure (Set.range fun n : ℕ => S^[n] a)
  have ha : a ∈ X := subset_closure ⟨0, rfl⟩
  have hK : K ν ⊆ X := atomProb_support a ht
  have hseq : Tendsto (fun n => u n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) hmono.tendsto_atTop
  have hclose (f : Word → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ N : ℕ in atTop, ∀ x ∈ X,
        |atomAvg f N x - ∫ z, f z ∂(ν : Measure Word)| < ε := by
    obtain ⟨c, hc⟩ := hu f hf (ε/3) (by positivity)
    have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
      (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)
    change Tendsto (fun n => ∫ x, f x ∂(atomProb a (u n) : Measure Word))
      atTop (𝓝 (∫ x, f x ∂(ν : Measure Word))) at hi
    have hlim : |(∫ x, f x ∂(ν : Measure Word)) - c| ≤ ε/3 := by
      refine le_of_tendsto ((hi.sub_const c).abs) ?_
      filter_upwards [hseq.eventually hc] with i hi'
      rw [atomProb_integral]
      exact atomAvg_on_closure a f hf _ _ _ hi' a ha
    filter_upwards [hc] with N hn x hx
    have h1 := abs_le.mp (atomAvg_on_closure a f hf _ _ _ hn x hx)
    have h2 := abs_le.mp hlim
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hgen (x : Word) (hx : x ∈ X) (f : Word → ℝ) (hf : Continuous f) :
      Tendsto (fun N => atomAvg f N x) atTop (𝓝 (∫ z, f z ∂(ν : Measure Word))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hclose f hf ε hε] with N hn
    rw [Real.dist_eq]
    exact hn x hx
  have hν : Stationary ν := by
    have he : ν.map S = ν := by
      apply atomProb_ext
      intro f hf
      rw [ProbabilityMeasure.toMeasure_map, integral_map continuous_S.measurable.aemeasurable
        hf.aestronglyMeasurable]
      have h1 := hgen a ha (f ∘ S) (hf.comp continuous_S)
      have h2 := hgen (S a) (subset_closure ⟨1, rfl⟩) f hf
      refine tendsto_nhds_unique (h1.congr' (Eventually.of_forall fun N => ?_)) h2
      unfold atomAvg
      simp only [Function.comp_apply, ← Function.iterate_succ_apply', ← Function.iterate_succ_apply]
    exact ⟨continuous_S.measurable, congrArg (fun μ : Law => (μ : Measure Word)) he⟩
  refine ⟨ν, hν, ?_, ?_, hK, hgen a ha⟩
  · intro x hx
    have ht' : Tendsto (atomProb x ∘ id) atTop (𝓝 ν) := by
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro f
      have h1 := (hgen x (hK hx) f f.continuous).comp (tendsto_add_atTop_nat 1)
      exact h1.congr' (Eventually.of_forall fun n => (atomProb_integral x n f).symm)
    exact atomProb_support x ht'
  · intro ρ hρ hr
    apply atomProb_ext
    intro f hf
    have h0 (ε : ℝ) (hε : 0 < ε) :
        |(∫ x, f x ∂(ρ : Measure Word)) - ∫ x, f x ∂(ν : Measure Word)| ≤ ε := by
      obtain ⟨N, hN, hn⟩ := ((eventually_gt_atTop 0).and (hclose f hf ε hε)).exists
      have hi : Integrable (atomAvg f N) (ρ : Measure Word) :=
        (atomAvg_cont hf N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      let c := ∫ x, f x ∂(ν : Measure Word)
      have h1 : (fun _ => c-ε) ≤ᵐ[(ρ : Measure Word)] atomAvg f N := by
        filter_upwards [hr] with x hx
        have := abs_lt.mp (hn x (hK hx))
        change c-ε ≤ _
        unfold c
        linarith
      have h2 : atomAvg f N ≤ᵐ[(ρ : Measure Word)] (fun _ => c+ε) := by
        filter_upwards [hr] with x hx
        have := abs_lt.mp (hn x (hK hx))
        change _ ≤ c+ε
        unfold c
        linarith
      have h3 := integral_mono_ae (integrable_const _) hi h1
      have h4 := integral_mono_ae hi (integrable_const _) h2
      simp only [integral_const, probReal_univ, one_smul, atomAvg_integral hρ hf N hN, c] at h3 h4
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε => by simpa using h0 ε hε) (abs_nonneg _)))

end StationaryWords.Shift
