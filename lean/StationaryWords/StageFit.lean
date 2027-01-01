-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Step
public import StationaryWords.PieceSet
public import StationaryWords.PieceTransfer
public import StationaryWords.PieceReadable
public import StationaryWords.PieceSum
public import StationaryWords.TileStabilize
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace Staging

variable {σ : Measure Residues} {b : Schedule} {g : Waves} {ε : ℝ}

theorem fitting_bound (d : ℕ) (ε : ℝ) :
    Tendsto (fun j : ℕ => (2:ℝ)/2^(j+1) + 10*tileTolerance ε (j+1) +
      d*(3*tileTolerance ε (j+1) + 1/2^(j+1))) atTop (𝓝 0) := by
  have ht := (tileTolerance_tendsto ε).comp (tendsto_add_atTop_nat 1)
  have hx : Tendsto (fun j : ℕ => (2:ℝ)^(j+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  have hy (c : ℝ) : Tendsto (fun j : ℕ => c/2^(j+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx
  simpa only [mul_zero, add_zero, Function.comp_def] using
    (((hy 2).add (ht.const_mul 10)).add (((ht.const_mul 3).add (hy 1)).const_mul (d:ℝ)))

theorem fitting (hm : Model σ b g) (hε : 0 < ε) (a : ℕ → Reading σ b g)
    (hs : ∀ j : ℕ, Step (a j) (a (j+1)) j (tileTolerance ε (j+1)))
    {w : Word} (hw : ∀ j, wordWindow 1 (a j).m w = (a j).W)
    (ν : Law) (hν : (ν : Measure Word) =
      (law b σ).map (name b g (stabilizedSign (fun j => (a j).F)))) :
    fits ν w := by
  have := (construction.2 σ b g hm).1
  choose A xs E hA hpieces hE hμ hcov using fun j => (hs j).pieces
  let G (j : ℕ) (z : Word) := readable (xs j) (j+1) (A j) (a (j+1)).m (tileTolerance ε (j+1)) z
  let D := {z | ∀ᶠ j in atTop, G j z}
  have hd : MeasurableSet D := by
    simp only [D, eventually_atTop, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurable_readable _ _ _ _ _
  have hf : ∀ j, Measurable (a j).F := fun j => (a j).obs.1
  have hc : ChangeBounds (law b σ) (fun j => (a j).F) (tileChangeBudget ε) :=
    fun j => (hs j).changed
  have hname := measurable_sample_name b g (measurable_stabilizedSign hf)
  refine ⟨D,hd,?_,?_⟩
  · rw [hν]
    apply (ae_map_iff hname.aemeasurable hd).mpr
    have hmax := eventual_stage_error (Suspension.T_preserving b g hm.1) hf hε hc
    filter_upwards [hmax,selection_stabilizes hε hE hμ] with p he hp
    change ∀ᶠ j in atTop, G j (name b g (stabilizedSign (fun j => (a j).F)) p)
    filter_upwards [he,hp] with j hj hj'
    obtain ⟨x,hx,h⟩ := hcov j p hj'
    refine ⟨x,hx,readable_transfer (Nat.succ_pos _) (hA j) (tileTolerance_pos hε _) ?_ h⟩
    intro N
    have hread (F : State → Bool) (n : ℕ) : name b g F p ((n:ℤ)+1) =
        F ((T b g)^[n+1] p) := by
      rw [show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by simp]
      simp only [name, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    simp only [hread]
    exact hj N
  intro d hpos z hz
  have hread : ∀ᶠ j in atTop, ∀ i, G j (z i) := eventually_all.mpr hz
  have hp : ∀ᶠ j in atTop, ∃ B : ℕ, j ≤ B ∧
      pieceError hpos w z B ≤ 2/2^(j+1) + 10*tileTolerance ε (j+1) +
        d*(3*tileTolerance ε (j+1) + 1/2^(j+1)) := by
    filter_upwards [hread,eventually_ge_atTop d] with j hr hj
    obtain ⟨B,hB,_,he⟩ := piece_sum (hA j) (tileTolerance_pos hε _) (hpieces j)
      (hw (j+1)) hpos (Nat.le_succ_of_le hj) z hr
    exact ⟨B, (Nat.le_succ j).trans (Nat.lt_two_pow_self.le.trans
      ((Nat.le_mul_of_pos_right _ (hA j)).trans hB)),he⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hp
  choose f hf' hfit using fun j => hJ (j+J) (Nat.le_add_left _ _)
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono hf' (tendsto_add_atTop_nat J)
  have h0 : Tendsto (fun j => pieceError hpos w z (f j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((fitting_bound d ε).comp (tendsto_add_atTop_nat J))
      (fun _ => by unfold pieceError; positivity) hfit
  exact (show MapClusterPt 0 atTop (pieceError hpos w z) from
    MapClusterPt.of_comp ht h0.mapClusterPt).tendsto_subseq

end Staging

end StationaryWords.Shift
