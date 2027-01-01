-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.StageFit
public import StationaryWords.TileStabilize
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

namespace Staging

variable {σ : Measure Residues} {b : Schedule} {g : Waves} {ε : ℝ}

theorem tolerance_lt (ε : ℝ) (j : ℕ) : tileTolerance ε j < 1/4 := by
  unfold tileTolerance
  rw [div_lt_iff₀ (by positivity)]
  have h : (2:ℝ)^6 ≤ 2^(j+6) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [min_le_left 1 ε]

theorem iterate (hm : Model σ b g) {F₀ : State → Bool} (h₀ : OddSign (law b σ) F₀)
    (hε : 0 < ε) :
    ∃ a : ℕ → Reading σ b g, (a 0).F = F₀ ∧
      ∀ j : ℕ, Step (a j) (a (j+1)) j (tileTolerance ε (j+1)) := by
  have ex (j : ℕ) (a : Reading σ b g) :=
    next_exists hm a j (tileTolerance_pos hε (j+1)) (tolerance_lt _ _)
  choose f hf using ex
  let a : ℕ → Reading σ b g := Nat.rec (first h₀ g) f
  exact ⟨a,rfl,fun j => hf j (a j)⟩

theorem matching (hm : Model σ b g) (hε : 0 < ε) (a : ℕ → Reading σ b g)
    (hs : ∀ j : ℕ, Step (a j) (a (j+1)) j (tileTolerance ε (j+1)))
    {y : Word} (hy : ∀ j, wordWindow 1 (a j).m y = (a j).W) :
    ∀ᵐ p ∂law b σ, StageHit b g (fun j => (a j).F) ε y 1 p ∧
      StageHit b g (fun j => (a j).F) ε y (-1) p := by
  have := (construction.2 σ b g hm).1
  choose E hmE hE he using fun j => (hs j).hits
  filter_upwards [selection_stabilizes hε hmE hE] with p hp
  exact ⟨hp.mono fun j hj => he j p hj y (hy (j+1)) 1 (Or.inl rfl),
    hp.mono fun j hj => he j p hj y (hy (j+1)) (-1) (Or.inr rfl)⟩

end Staging

theorem build_stages : BuildStages := by
  intro σ b g hm F₀ h₀ ε hε
  obtain ⟨a,ha,hs⟩ := Staging.iterate hm h₀ hε
  have ht : FiniteTileSteps (fun j => (a j).tiles) (fun j => (a j).m)
      (fun j => (a j).W) (tileTolerance ε) (fun j => (a j).distribution) :=
    fun j => ⟨(hs j).family,(hs j).finite⟩
  refine ⟨fun j => (a j).F,fun j => (a j).m,fun j => (a j).tiles,fun j => (a j).W,
    ha,fun j => (a j).obs,fun j => (hs j).changed,ht.positive,ht.tendsto,
    ?_,ht.estimates,ht.nested,ht.contains,fun _ hy => Staging.matching hm hε a hs hy,
    fun _ hy => Staging.fitting hm hε a hs hy⟩
  apply ht.eventually_tiled
  intro n _
  exact (a n).tiled.mono fun _ hp => ⟨_,hp⟩

/-- Theorem 5.3, from any odd initial reading and any positive tolerance. -/
theorem support_match : SupportMatch := support_match_of_stages build_stages

theorem support_fit : MatchConstruction fits := fit_of_stages build_stages

/-- The all-points return-times counterexample in the title. -/
theorem all_points_failure : AllPointsFailure := failure_from_stages build_stages

end StationaryWords.Shift
