-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

theorem S_mem_K {ν : Law} (hν : Stationary ν) {a : Word} (ha : a ∈ K ν) :
    S a ∈ K ν := by
  have hS : MeasurePreserving S (ν : Measure Word) (ν : Measure Word) := hν
  unfold K at ha ⊢
  simp only [Measure.mem_support_iff_forall, ← pos_iff_ne_zero] at ha ⊢
  have hopen (U : Set Word) (hU : IsOpen U) (hx : S a ∈ U) :
      0 < (ν : Measure Word) U := by
    have hv : a ∈ S ⁻¹' U := hx
    have ho : IsOpen (S ⁻¹' U) := hU.preimage continuous_S
    have hn : S ⁻¹' U ∈ 𝓝 a := ho.mem_nhds hv
    have hpos : 0 < (ν : Measure Word) (S ⁻¹' U) := by
      apply ha <;> assumption
    rwa [← Measure.map_apply hS.measurable hU.measurableSet, hS.map_eq] at hpos
  intro U
  first
  | exact hopen U
  | exact fun hx hU => hopen U hU hx
  | intro hU
    obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.mp hU
    exact lt_of_lt_of_le (hopen V hV hx) (measure_mono hVU)

private lemma productSign_norm (p : Word × Word) : ‖productSign p‖ = 1 := by
  have hs (b : Bool) : ‖sign b‖ = 1 := by
    cases b <;> simp [sign]
  simp only [productSign, norm_mul, hs, mul_one]

private lemma corr_shift_sub_tendsto (a z : Word) :
    Tendsto (fun n => corr (S a) (S z) n - corr a z n) atTop (𝓝 0) := by
  let p : Word × Word := (S a, S z)
  have hsum (n : ℕ) :
      birkhoffSum square productSign n (square p) -
        birkhoffSum square productSign n p =
      productSign (square^[n] p) - productSign p := by
    unfold birkhoffSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub (fun i : ℕ => productSign (square^[i] p)) n
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have hbound : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv.mul_const (2 : ℝ)
  have havg :
      Tendsto (fun n : ℕ =>
        birkhoffAverage ℝ square productSign n (square p) -
        birkhoffAverage ℝ square productSign n p) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hbound
    change ‖(n : ℝ)⁻¹ • birkhoffSum square productSign n (square p) -
      (n : ℝ)⁻¹ • birkhoffSum square productSign n p‖ ≤ (n : ℝ)⁻¹ * 2
    rw [← smul_sub, hsum n, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖productSign (square^[n] p) - productSign p‖ ≤
          ‖productSign (square^[n] p)‖ + ‖productSign p‖ := norm_sub_le _ _
      _ = 2 := by rw [productSign_norm, productSign_norm]; norm_num
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  exact havg.comp hsucc

private lemma mapClusterPt_of_sub_tendsto {u v : ℕ → ℝ} {c : ℝ}
    (hu : MapClusterPt c atTop u)
    (hd : Tendsto (fun n => v n - u n) atTop (𝓝 0)) :
    MapClusterPt c atTop v := by
  obtain ⟨φ, hφ, hlim⟩ := hu.tendsto_subseq
  have hv : Tendsto (v ∘ φ) atTop (𝓝 c) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (hd.comp hφ.tendsto_atTop).add hlim
  exact hv.mapClusterPt.of_comp hφ.tendsto_atTop

theorem matches_shift {a z : Word} (h : Matches a z) : Matches (S a) (S z) := by
  have hd := corr_shift_sub_tendsto a z
  exact ⟨mapClusterPt_of_sub_tendsto h.1 hd,
    mapClusterPt_of_sub_tendsto h.2 hd⟩

theorem exceptional_shift {ν : Law} (hν : Stationary ν)
    {a : Word} (ha : a ∈ exceptional ν) : S a ∈ exceptional ν := by
  have hS : MeasurePreserving S (ν : Measure Word) (ν : Measure Word) := hν
  let T : Word → Word := fun x i => x (-1 + i)
  have hT : Measurable T := by
    exact measurable_pi_iff.mpr fun i => measurable_pi_apply (-1 + i)
  have hTS : T ∘ S = id := by
    funext x i
    change S x (-1 + i) = x i
    simp [S_apply, ← add_assoc]
  have hST (x : Word) : S (T x) = x := by
    funext i
    rw [S_apply]
    change x (-1 + (1 + i)) = x i
    simp [← add_assoc]
  have hback : MeasurePreserving T (ν : Measure Word) (ν : Measure Word) := by
    refine ⟨hT, ?_⟩
    calc
      Measure.map T (ν : Measure Word) =
          Measure.map T (Measure.map S (ν : Measure Word)) := by
            rw [hS.map_eq]
      _ = (ν : Measure Word) := by
            rw [Measure.map_map hT hS.measurable, hTS, Measure.map_id]
  refine ⟨S_mem_K hν ha.1, ?_⟩
  have hm : ∀ᵐ z ∂(ν : Measure Word), Matches a z := ha.2
  filter_upwards [hback.quasiMeasurePreserving.ae hm] with z hz
  have hz' : Matches (S a) (S (T z)) := matches_shift hz
  rwa [hST z] at hz'

theorem exceptional_dense {ν : Law} (hν : Stationary ν) (hm : Minimal ν)
    (he : (exceptional ν).Nonempty) : closure (exceptional ν) = K ν := by
  obtain ⟨a, ha⟩ := he
  apply Subset.antisymm
  · refine closure_minimal ?_ ?_
    · intro x hx
      exact hx.1
    · unfold K
      apply Measure.isClosed_support
  · refine (hm a ha.1).trans (closure_mono ?_)
    rintro _ ⟨n, rfl⟩
    change S^[n] a ∈ exceptional ν
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact exceptional_shift hν ih

end StationaryWords.Shift
