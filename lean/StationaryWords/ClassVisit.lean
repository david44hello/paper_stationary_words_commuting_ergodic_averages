-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ClassLift
public import StationaryWords.FiberPairs
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {r s : ℕ} {B : Base}

theorem freq_sum (z : Label) (N : ℕ) :
    freq z N = (∑ n ∈ Finset.Icc 1 N, if z n then (1:ℝ) else 0) / N := by
  simp [freq,proportion]
  congr 3 <;> ext n <;> simp

theorem measurable_freq (N : ℕ) : Measurable (fun z => freq z N) := by
  simp_rw [freq_sum]
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro n _
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
    measurable_const measurable_const

theorem measurable_good (m : ℕ) : MeasurableSet (good m) :=
  measurableSet_le measurable_const (Measurable.liminf (f:=fun n z => freq z n) measurable_freq)

theorem freq_origin (T : Y ≃ᵐ Y) (p : Y × Label) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, {z : Y × Label | z.2 0 = true}.indicator (fun _ => (1:ℝ))
      ((liftMap T)^[n] p)) / N = freq p.2 N := by
  rcases p with ⟨y,z⟩
  rw [freq_sum]
  simp [indicator,lift_iterate]

theorem freq_exists (hb : Words.Grids.IndicatorBirkhoff.{0}) (A : Bundle Y) (T : Y ≃ᵐ Y)
    (ht : MeasurePreserving T μ μ) (hc : Compatible A T μ) :
    ∀ᵐ p ∂counting μ A, ∃ d, Tendsto (freq p.2) atTop (𝓝 d) := by
  have h := hb _ _ (sigmaFinite_counting μ A) _ (count_preserving A T ht hc)
    {z | z.2 0 = true}
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
    (origin_finite μ A).ne
  filter_upwards [h] with p hp
  obtain ⟨d,hd⟩ := hp
  exact ⟨d, hd.congr' (Eventually.of_forall (freq_origin T p))⟩

theorem classFreq_eq (R : Setoid ℤ) (t : ℤ) :
    classFreq R (classAt R t) = limsup (freq (classWord R t)) atTop := by
  unfold classFreq upperFreq
  congr 1
  funext N
  have he : classVisits R (classAt R t) = fun n : ℕ => classWord R t n = true := by
    funext n
    apply propext
    simp only [classVisits,classAt,Quotient.eq,classWord,decide_eq_true_eq]
    exact ⟨R.symm,R.symm⟩
  rw [he]; rfl

def oneSlot (P : Partitions s B) (j : Fin s) : Bundle B.Ω :=
  ⟨fun b => P.part b j, P.comparisons j⟩

theorem slot_freq (hb : Words.Grids.IndicatorBirkhoff.{0}) (P : Partitions s B) :
    ∀ᵐ b ∂B.μ, HasClassFrequencies (P.part b) := by
  have hh (j : Fin s) := atTime_ae B.μ (oneSlot P j)
    (freq_exists hb _ B.S B.preserves (Eventually.of_forall fun b => P.shift b j))
  filter_upwards [ae_all_iff.mpr hh] with b h
  intro j c
  induction c using Quotient.inductionOn with
  | _ t =>
    obtain ⟨d,hd⟩ := h j t
    change Tendsto (freq (classWord (P.part b j) t)) atTop (𝓝 d) at hd
    change HasFrequency _ (classFreq (P.part b j) (classAt _ t))
    rw [classFreq_eq,hd.limsup_eq]
    have he : classVisits (P.part b j) (classAt (P.part b j) t) =
        fun n : ℕ => classWord (P.part b j) t n = true := by
      funext n
      apply propext
      simp only [classVisits,classAt,Quotient.eq,classWord,decide_eq_true_eq]
      exact ⟨(P.part b j).symm,(P.part b j).symm⟩
    change HasFrequency (classVisits _ (classAt _ t)) d
    rw [he]
    exact hd

def refineBundle (Y : System r s B) (P : Partitions s B) : Bundle Y.X.Ω where
  rel x := common (P.part (Y.π x))
  test m n := by
    change MeasurableSet {x | ∀ j, (P.part (Y.π x) j).r m n}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun j => Y.factor.measurable (P.comparisons j m n)

theorem refinement_compatible (Y : System r s B) (P : Partitions s B) (i : Fin r) :
    Compatible (refineBundle Y P) (first Y i) Y.X.μ := by
  filter_upwards [Y.intertwine (.inl i)] with x hx
  intro m n
  change (∀ j, (P.part (Y.π (Y.T (.inl i) x)) j).r m n) ↔
    (∀ j, (P.part (Y.π x) j).r (m+1) (n+1))
  rw [hx]
  exact forall_congr' (fun j => P.shift _ _ _ _)

end StationaryWords.Returns.Classes
