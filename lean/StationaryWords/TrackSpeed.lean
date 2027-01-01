-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma strictMono_l {b : Schedule} (hb : Interleaved b) : StrictMono b.l := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have h1 := (hb i).2.2.1
  have h2 := (hb (i + 1)).2.1
  omega

theorem tracking_speed {b : Schedule} (hb : Interleaved b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, 4*(b.l i : ℝ) / (2:ℝ)^(b.l i) ≤ δ := by
  have hl : Tendsto b.l atTop atTop := (strictMono_l hb).tendsto_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  have h4 : Tendsto (fun n : ℕ => 4 * (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h4' := hpow.const_mul (4 : ℝ)
    simpa [mul_div_assoc] using h4'
  have hcomp : Tendsto (fun i : ℕ => 4 * (b.l i : ℝ) / (2 : ℝ) ^ (b.l i)) atTop (𝓝 0) :=
    h4.comp hl
  exact (hcomp.eventually (ge_mem_nhds hδ)).mono fun i hi => hi

end StationaryWords.Shift
