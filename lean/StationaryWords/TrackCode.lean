-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TrackClock
public import StationaryWords.Phase
public import StationaryWords.OddLaw
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical

theorem model_ergodic {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hm : Model σ b g) : Ergodic (T b g) (law b σ) := by
  obtain ⟨_,hp,_,_,he⟩ := construction.2 σ b g hm
  exact factor_ergodic he hp measurePreserving_fst (ae_of_all _ fun _ => rfl)

namespace Track

variable {σ : Measure Residues} {b : Schedule} {g : Waves} {i B : ℕ} {p q : State}

/-- Good base walks up to the time horizon. -/
def walkGood (g : Waves) (j : ℕ) (p : State) : Prop :=
  ∀ m ≤ Nat.sqrt (period (j+1)), displacement g p.1.1 m =
    totalHeight g j (p.1.1 j + m) - totalHeight g j (p.1.1 j)

theorem measurable_walk (g : Waves) (j : ℕ) : MeasurableSet {p | walkGood g j p} := by
  simp only [walkGood, ofPred_forall]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => measurableSet_eq_fun ?_ ?_
  · exact Finset.measurable_fun_sum _ fun t _ =>
      (Suspension.measurable_jump g).comp ((measurable_rotate.iterate t).comp measurable_fst.fst)
  · exact (measurable_of_countable (fun k => totalHeight g j (k+n) - totalHeight g j k)).comp
      ((measurable_pi_apply j).comp measurable_fst.fst)

theorem eventual_walk (hm : Model σ b g) :
    ∀ᵐ p ∂law b σ, ∀ᶠ j in atTop, walkGood g j p := by
  have := hm.1.1
  have := Suspension.tower_probability b σ
  rw [law_eq]
  refine (measurePreserving_fst (μ := towerLaw b σ) (ν := Walks.fair ℤ)).quasiMeasurePreserving.ae
    (p := fun x => ∀ᶠ j in atTop, ∀ m ≤ Nat.sqrt (period (j+1)),
      displacement g x.1 m = totalHeight g j (x.1 j + m) - totalHeight g j (x.1 j)) ?_
  apply (Suspension.ae_tower_iff b).mpr
  filter_upwards [short_walk hm.1 hm.2.2] with s hs
  exact fun _ _ => hs

/-- Store the initial tower level and truncated clock, a rounded phase table
and the shifted window of signs. -/
abbrev Record (b : Schedule) (i B : ℕ) :=
  (Fin 2 × Fin (period (b.r i+1))) ×
    (Fin (b.l i) → Fin (2^(2*b.l i))) × (Fin (2^b.l i + 2*B) → Bool)

def encode (b : Schedule) (g : Waves) (i B : ℕ) (p : State) : Record b i B :=
  ((⟨p.1.2 % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨p.1.1 (b.r i+1) % period (b.r i+1), Nat.mod_lt _ (odometer_period_pos _)⟩),
   phaseCode (b.l i) p.1.1, fun k =>
    p.2 ((k.val:ℤ) - B - totalHeight g (b.l i) (p.1.1 (b.l i))))

theorem size (b : Schedule) (i B : ℕ) :
    Fintype.card (Record b i B) = 2 * period (b.r i+1) * (2^(2*b.l i))^(b.l i) *
      2^(2^b.l i + 2*B) := by
  simp only [Record, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, mul_assoc]

theorem read_clock (hp : clockGood b i p) (hq : clockGood b i q)
    (he : encode b g i B p = encode b g i B q) :
    p.1.1 (b.r i+1) = q.1.1 (b.r i+1) ∧ p.1.2 = q.1.2 := by
  have h := congrArg (fun c : Record b i B => c.1.2.val) he
  have h' := congrArg (fun c : Record b i B => c.1.1.val) he
  simp only [encode, Nat.mod_eq_of_lt (hp.1.2 (b.r i+1) (by omega)).1,
    Nat.mod_eq_of_lt (hq.1.2 (b.r i+1) (by omega)).1] at h
  simp only [encode, Nat.mod_eq_of_lt (hp.2.1.trans_le (Suspension.height_le b _)),
    Nat.mod_eq_of_lt (hq.2.1.trans_le (Suspension.height_le b _))] at h'
  exact ⟨h,h'⟩

theorem read_signs (he : encode b g i B p = encode b g i B q)
    {v z : ℤ} (hv : 0 ≤ v ∧ v < (2:ℤ)^b.l i) (hz : |z| ≤ B) :
    p.2 (z + (v - totalHeight g (b.l i) (p.1.1 (b.l i)))) =
    q.2 (z + (v - totalHeight g (b.l i) (q.1.1 (b.l i)))) := by
  rw [abs_le] at hz
  have hv' : v < ((2^b.l i : ℕ):ℤ) := by exact_mod_cast hv.2
  let k : Fin (2^b.l i + 2*B) := ⟨(z + v + B).toNat, by omega⟩
  have hk : (k.val:ℤ) - B = z + v := by dsimp only [k]; omega
  have ht := congrArg (fun c : Record b i B => c.2.2 k) he
  simp only [encode, hk, add_sub_assoc] at ht
  exact ht

end Track

end StationaryWords.Shift
