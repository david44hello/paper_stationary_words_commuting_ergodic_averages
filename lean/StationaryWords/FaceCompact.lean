-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FaceData
public import StationaryWords.Words

noncomputable section
namespace StationaryWords.Words.Grids

/-- Impose all block inequalities before projecting away the compact parameter
space, so a single family of witnesses works for every block. -/
public theorem approx_closed {k m : ℕ} {R : ℝ} (f : C(Word R, ℂ)) (ε : ℝ)
    (L J : ℕ) (a : FaceList k m) {P : Set Seq} {F : Set C(Face k m R, ℂ)}
    (hp : IsCompact P) (hf : IsCompact F) (i : Vertex k m) :
    IsClosed {z | ApproxAt f ε L J a P F i z} := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hp
  have : CompactSpace F := isCompact_iff_compactSpace.mp hf
  have : CompactSpace (Disk R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
  let W := (Fin k → Fin J → P) × (Fin k → Fin J → F)
  let S : Set (Grid k m R × W) := {p |
    BlockError L ε (testSeq f (p.1 i)) fun n =>
      ∑ ℓ, ∑ j, (p.2.1 ℓ j).val n * (p.2.2 ℓ j).val (together n (face a i ℓ p.1))}
  have hS : IsClosed S := by
    simp only [S, BlockError, Set.ofPred_forall]
    refine isClosed_iInter fun t => isClosed_le ?_ continuous_const
    unfold ravg
    refine Continuous.div_const (continuous_finsetSum _ fun n _ =>
      Continuous.norm (Continuous.sub ?_ ?_)) _
    · exact f.continuous.comp (continuous_pi fun r =>
        (continuous_apply (t + n + r)).comp ((continuous_apply i).comp continuous_fst))
    · refine continuous_finsetSum _ fun ℓ _ => continuous_finsetSum _ fun j _ => ?_
      have hc : Continuous (fun p : Grid k m R × W => (p.2.1 ℓ j).val) := by
        dsimp only [W]
        fun_prop
      have hg : Continuous (fun p : Grid k m R × W => (p.2.2 ℓ j).val) := by
        dsimp only [W]
        fun_prop
      have hx : Continuous (fun p : Grid k m R × W =>
          together (t + n) (face a i ℓ p.1)) :=
        continuous_pi fun h => continuous_pi fun r =>
          (continuous_apply (t + n + r)).comp
            ((continuous_apply (a i ℓ h)).comp continuous_fst)
      exact ((continuous_apply (t + n)).comp hc).mul (hg.eval hx)
  have he : {z | ApproxAt f ε L J a P F i z} = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨c, g, h⟩
      exact ⟨⟨z, c, g⟩, h, rfl⟩
    · rintro ⟨⟨z, c, g⟩, h, rfl⟩
      exact ⟨c, g, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hS

/-- Shift the multipliers along with the grid, retaining the same face functions.
The block starting at b is then the original block starting at t + b. -/
public theorem approx_shift {k m J L : ℕ} {R ε : ℝ} {f : C(Word R, ℂ)}
    {a : FaceList k m} {P : Set Seq} {F : Set C(Face k m R, ℂ)}
    {i : Vertex k m} {z : Grid k m R} (hp : shift 1 '' P = P)
    (h : ApproxAt f ε L J a P F i z) (t : ℕ) :
    ApproxAt f ε L J a P F i (together t z) := by
  obtain ⟨c, g, h⟩ := h
  have hs (x : P) : shift (t : ℤ) x.val ∈ P := by
    induction t with
    | zero =>
      unfold shift
      simpa only [Nat.cast_zero, zero_add] using x.property
    | succ t ih =>
      have hm : shift 1 (shift (t : ℤ) x.val) ∈ shift 1 '' P := ⟨_, ih, rfl⟩
      rw [hp] at hm
      unfold shift at hm ⊢
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hm
  refine ⟨fun ℓ j => ⟨shift t (c ℓ j).val, hs _⟩, g, ?_⟩
  intro b
  have hb := h ((t : ℤ) + b)
  unfold testSeq face together shift at hb ⊢
  simpa only [add_assoc] using hb

end StationaryWords.Words.Grids
