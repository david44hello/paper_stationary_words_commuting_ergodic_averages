-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ClassVisit
public import StationaryWords.ClassFinite
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {r s : ℕ} {B : Base}

theorem negligible (w : ℕ → ℂ) (hw : DiskValued w) (z : Label)
    (h : Tendsto (freq z) atTop (𝓝 0)) :
    Converges (mean fun n => if z n then w n else 0) := by
  refine ⟨0,squeeze_zero_norm (fun N => ?_) h⟩
  rw [mean,norm_div,Complex.norm_natCast,freq_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  split <;> simp [hw i]

theorem large_or_negligible (z : Label) (hd : ∃ d, Tendsto (freq z) atTop (𝓝 d)) :
    (∃ m, z ∈ good m) ∨ Tendsto (freq z) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := hd
  have hp : 0 ≤ d := ge_of_tendsto hd (Eventually.of_forall fun n => by
    unfold freq proportion; positivity)
  rcases hp.eq_or_lt with h|h
  · exact Or.inr (by rwa [h])
  left
  obtain ⟨m,hm⟩ := exists_nat_gt (1/d)
  refine ⟨m,?_⟩
  change 1 / ((m:ℝ)+1) ≤ liminf (freq z) atTop
  rw [hd.liminf_eq,div_le_iff₀ (by positivity)]
  nlinarith [(div_lt_iff₀ h).mp hm]

def large (X : Type) (m : ℕ) : Set (X × Label) := Prod.snd ⁻¹' good m

theorem weighted_converges (hr : 0 < r) (hp : ConvergencePrinciple r)
    (hb : Words.Grids.IndicatorBirkhoff.{0}) (Y : System r s B) (P : Partitions s B)
    (f : Fin r → Y.X.Ω → ℂ) (hf : ∀ i, UnitReading (f i))
    (hfinite : ∀ m, counting Y.X.μ (refineBundle Y P) (large Y.X.Ω m) < ⊤)
    (hinv : ∀ m z, slide z ∈ good m ↔ z ∈ good m) :
    ∀ᵐ x ∂Y.X.μ, ∀ t : ℤ, Converges (weightedClass (P.part (Y.π x)) (weightAt Y f x) t) := by
  let j : Fin r := ⟨0,hr⟩
  let A := refineBundle Y P
  let T (i) := liftMap (first Y i)
  let μ := counting Y.X.μ A
  have ht (i) : MeasurePreserving (T i) μ μ :=
    count_preserving A _ (Y.preserves (.inl i)) (refinement_compatible Y P i)
  have hm (m) := finite_principle hp μ T (flagged j f) ht (lift_commute Y)
    (flagged_bounded j f hf) (large Y.X.Ω m) ((measurable_good _).preimage measurable_snd)
    (fun i => Set.ext fun p => hinv m p.2) (hfinite m)
  have he : ∀ᵐ p ∂μ,
      Converges (mean fun n => if p.2 n then weightAt Y f p.1 n else 0) := by
    have hv := freq_exists hb A _ (Y.preserves (.inl j)) (refinement_compatible Y P j)
    filter_upwards [hv,ae_all_iff.mpr hm] with p hfreq hconv
    rcases large_or_negligible p.2 hfreq with ⟨m,hlarge⟩|hzero
    · rcases p with ⟨x,z⟩
      have hc := hconv m hlarge
      simpa only [T,flagged_weight,weightAt] using hc
    exact negligible _ (fun n => weight_mem_disk Y f hf p.1 n) _ hzero
  filter_upwards [atTime_ae Y.X.μ A he] with x hx
  intro t
  have e : (fun n : ℕ => if (atTime A t x) n then weightAt Y f x n else 0) =
      fun n : ℕ => if same (P.part (Y.π x)) t n then weightAt Y f x n else 0 := by
    funext n
    change (if decide (same _ _ _) = true then _ else _) = _
    simp only [decide_eq_true_eq]
  rw [weightedClass,← e]
  exact hx t

end StationaryWords.Returns.Classes
