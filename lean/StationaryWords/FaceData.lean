-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {k m J L : ℕ} {R ε : ℝ}

abbrev FaceList (k m : ℕ) := Vertex k m → Fin k → Fin (faceSize k m) → Vertex k m

def face (a : FaceList k m) (i : Vertex k m) (ℓ : Fin k) (z : Grid k m R) : Face k m R :=
  fun h => z (a i ℓ h)

def ApproxAt (f : C(Word R, ℂ)) (ε : ℝ) (L J : ℕ) (a : FaceList k m)
    (P : Set Seq) (F : Set C(Face k m R, ℂ)) (i : Vertex k m) (z : Grid k m R) : Prop :=
  ∃ (c : Fin k → Fin J → P) (g : Fin k → Fin J → F),
    BlockError L ε (testSeq f (z i)) fun n =>
      ∑ ℓ, ∑ j, (c ℓ j).val n * (g ℓ j).val (together n (face a i ℓ z))

def AllTests (P : Set Seq) (x : Face k m R) : Prop :=
  ∀ (g : C(Face k m R, ℂ)) (c : Seq), c ∈ P → Converges (fun n => c n * g (together n x))

end StationaryWords.Words.Grids
