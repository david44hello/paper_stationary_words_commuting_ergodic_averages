-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ClassWeighted
public import StationaryWords.ClassBad
public import StationaryWords.ClassTail
public import StationaryWords.ClassTrunc
public import StationaryWords.ClassClock
public import StationaryWords.ClassRescale
@[expose] public section

noncomputable section
namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {r s : ℕ} {B : Base}

theorem all_assignments {F : Family s} (hf : HasClassFrequencies F)
    {w : ℕ → ℂ} (hw : DiskValued w) (h : ∀ t, Converges (weightedClass F w t))
    (d : ℕ → ℝ) (hd : ∀ m, Tendsto (discarded F m) atTop (𝓝 (d m)))
    (p : ℝ) (hp : ∀ ε : ℝ, 0 < ε → ∃ m, d m < p + ε) :
    ∀ a : Assignment F disk, tailDiameter (averages w a) ≤ 2*p ∧
      (p = 0 → Converges (averages w a)) := by
  intro a
  have hl : tailDiameter (averages w a) ≤ 2*p := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨m,hm⟩ := hp (ε/2) (by positivity)
    have h' := diameter_bound hw a m (truncation_converges F hf w h a m) (hd m)
    linarith only [h',hm]
  refine ⟨hl, fun he => ?_⟩
  rw [he,mul_zero] at hl
  apply (tailDiameter_zero_iff _ (bounded_range (averages_diskValued hw (Subset.refl disk) a))).mp
  exact le_antisymm hl (tailDiameter_nonneg _)

/-- The input for one or two arbitrary bounded observables, with the
other arities supplied by the convergence assumption in the paper. -/
theorem principle (h1 : ConvergencePrinciple 1) (h2 : ConvergencePrinciple 2)
    (h : Available r) : ConvergencePrinciple r := by
  rcases h with rfl|rfl|hp
  · exact h1
  · exact h2
  · exact hp

theorem family_bound (hr : 0 < r) (hp : ConvergencePrinciple r)
    (hb : Words.Grids.IndicatorBirkhoff.{0}) (hB : BaseBirkhoff)
    (Y : System r s B) (P : Partitions s B) (f : Fin r → Y.X.Ω → ℂ) (hf : ∀ i, UnitReading (f i))
    (hfinite : ∀ m, counting Y.X.μ (refineBundle Y P) (large Y.X.Ω m) < ⊤)
    (hinv : ∀ m z, slide z ∈ good m ↔ z ∈ good m)
    (hu : ∀ z : Label, limsup (freq (slide z)) atTop = limsup (freq z) atTop)
    (ha : ∀ᵐ b ∂B.μ, ∀ ε : ℝ, 0 < ε → ∃ m, forecast P m b < badProbability P b + ε)
    (hn : B.μ (badEvent P) = 0 → ∀ᵐ b ∂B.μ, badProbability P b = 0) :
    ∀ᵐ x ∂Y.X.μ, ∀ a : Assignment (P.part (Y.π x)) disk,
      let z := averages (fun n => weight (first Y) f x n) a
      tailDiameter z ≤ 2 * badProbability P (Y.π x) ∧
        (B.μ (badEvent P) = 0 → Converges z) := by
  have hzero : ∀ᵐ b ∂B.μ, B.μ (badEvent P) = 0 → badProbability P b = 0 := by
    by_cases h : B.μ (badEvent P) = 0
    · exact (hn h).mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ he => (h he).elim
  have hπ := Y.factor.quasiMeasurePreserving
  filter_upwards [weighted_converges hr hp hb Y P f hf hfinite hinv,
    hπ.ae (slot_freq hb P), hπ.ae (discarded_limit hB hu P),hπ.ae ha,hπ.ae hzero]
    with x hw hfq hd hap hz
  intro a
  have h := all_assignments hfq (fun n => weight_mem_disk Y f hf x n) hw
    (fun m => forecast P m (Y.π x)) hd _ hap a
  exact ⟨h.1,fun hnull => h.2 (hz hnull)⟩

end StationaryWords.Returns.Classes
