-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MonomialData
public import StationaryWords.FaceData
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private def faceMonoTest {k m : ℕ} (R : ℝ) (l : Monomial) (s : Fin (faceSize k m)) :
    C(Face k m R, ℂ) :=
  (monoTest R l).comp ⟨fun x => x s, continuous_apply s⟩

theorem mono_faces {k m L : ℕ} {R ε : ℝ} (l : Monomial) (a : FaceList k m)
    (ha : ListsFaces a) (P : Set Seq) :
    ∃ F : Set C(Face k m R,ℂ), IsCompact F ∧ ∀ z : Grid k m R,
      (∃ i v, i ≠ v ∧ ∃ c ∈ P, BlockError L ε (testSeq (monoTest R l) (z i))
        (fun n => c n * testSeq (monoTest R l) (z v) n)) →
      FaceApprox (monoTest R l) ε L 1 a (insert 0 P) F z := by
  refine ⟨Set.range (faceMonoTest (k := k) (m := m) R l), ?_, ?_⟩
  · exact (Set.finite_range _).isCompact
  · rintro z ⟨i, v, hiv, c, hcP, hbe⟩
    have hdiff : ∃ ℓ : Fin k, v ℓ ≠ i ℓ := by
      by_contra h
      push_neg at h
      exact hiv (funext fun ℓ => (h ℓ).symm)
    rcases hdiff with ⟨ℓ₀, hℓ₀⟩
    have hv : v ∈ Set.range (a i ℓ₀) := by
      rw [(ha i ℓ₀).2]
      exact hℓ₀
    rcases hv with ⟨s, hs⟩
    let c_map : Fin k → Fin 1 → ↥(insert (0 : Seq) P) := fun ℓ _ =>
      if ℓ = ℓ₀ then ⟨c, Set.mem_insert_of_mem _ hcP⟩ else ⟨0, Set.mem_insert _ _⟩
    let g_map : Fin k → Fin 1 → ↥(Set.range (faceMonoTest (k := k) (m := m) R l)) := fun _ _ =>
      ⟨faceMonoTest R l s, Set.mem_range_self s⟩
    refine ⟨i, c_map, g_map, ?_⟩
    convert hbe using 1
    ext n
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [Finset.sum_eq_single ℓ₀]
    · simp only [c_map, g_map, ↓reduceIte, faceMonoTest, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, together, hs, testSeq]
    · intro ℓ _ hℓ
      simp [c_map, hℓ]
    · intro h
      exact absurd (Finset.mem_univ ℓ₀) h

end StationaryWords.Words.Grids
