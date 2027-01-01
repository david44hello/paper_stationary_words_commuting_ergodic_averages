-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.JumpData
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Jumps

def signed {G : Type*} (p : ℕ → G) (w : ℕ → ℝ) (D : G → Bool) (n : ℕ) : ℝ :=
  sign (D (p n)) * w n

def sample {G : Type*} (p : ℕ → G) (w : ℕ → ℝ) (D : G → Bool) : ℕ → ℝ :=
  mean (signed p w D)

end StationaryWords.Walks.Jumps
