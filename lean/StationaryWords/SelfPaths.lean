-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SelfPathsError
public import StationaryWords.PathLip
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open MeasureTheory Filter Topology
open scoped unitInterval

namespace SelfPaths

/-- Diagonalize in the mesh size. The next length can exceed any prescribed
cutoff because each tuple has its own strictly increasing sequence. -/
theorem path_of_partners {a z : Word}
    (matchable : ∀ d : ℕ, ∀ hd : 0 < d, ∀ e : ℕ → Bool,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => pieceError hd a (partners d z e) (φ j)) atTop (𝓝 0))
    {f : I → ℝ} (hzero : f 0 = 0) (hf : LipschitzWith 1 f) : PathLimit a z f := by
  have attain (k M : ℕ) : ∃ N > M, ∀ t : I,
      dist (pathValue a z N t) (f t) ≤ 7 / (↑(k+1:ℕ) : ℝ) := by
    let d := k+1
    have hd : 0 < d := Nat.succ_pos k
    obtain ⟨φ,hφ,herr⟩ := matchable d hd (slope f d)
    have htop := hφ.tendsto_atTop
    obtain ⟨i,hi,hN,he,hl⟩ := ((htop.eventually (eventually_gt_atTop M)).and
      ((htop.eventually (eventually_ge_atTop d)).and
        ((herr.eventually_lt_const (by positivity : 0 < 1/(d:ℝ))).and
          (htop.eventually (ideal_all hd f))))).exists
    exact ⟨φ i,hi,uniform_error hd a z hzero hf hN he.le hl⟩
  choose pick hgt hclose using attain
  let φ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (pick 0 0)
    (fun k prev => pick (k+1) prev)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => hgt (k+1) (φ k)
  have hbound (k : ℕ) : ∀ t : I, dist (pathValue a z (φ k) t) (f t) ≤
      7 / (↑(k+1:ℕ) : ℝ) := by
    cases k with
    | zero => exact hclose 0 0
    | succ k => exact hclose (k+1) (φ k)
  have ht : Tendsto (fun k : ℕ => 7 / (↑(k+1:ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (7:ℝ)).comp (tendsto_add_atTop_nat 1)
  refine ⟨φ,hφ,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with k hk t
  exact lt_of_le_of_lt (by rw [dist_comm]; exact hbound k t) hk

end SelfPaths

/-- For almost every self-partner, the uniform path limits are precisely
the 1-Lipschitz real functions on [0,1] starting at zero. -/
theorem self_paths {ν : Law}
    (hs : MeasurePreserving (fun z : Word => fun j => !(z j))
      (ν : Measure Word) (ν : Measure Word))
    {a : Word} (ha : fits ν a) :
    ∀ᵐ z ∂(ν : Measure Word), AllPaths a z := by
  obtain ⟨G,_,hG,hfit⟩ := ha
  filter_upwards [hG, hs.quasiMeasurePreserving.ae hG] with z hz hneg
  intro f
  refine ⟨limit_lipschitz, fun h => SelfPaths.path_of_partners ?_ h.1 h.2⟩
  intro d hd e
  apply hfit d hd
  intro i
  unfold SelfPaths.partners
  split
  · exact hz
  · exact hneg

end StationaryWords.Shift
