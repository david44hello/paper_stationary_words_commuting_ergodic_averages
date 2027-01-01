-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TrackCode
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open scoped Classical

namespace Track

variable {σ : Measure Residues} {b : Schedule} {g : Waves} {i B d : ℕ} {p q : State}
  {G : Set State} {F : State → Fin d}

def Local (F : State → Fin d) (G : Set State) (B : ℕ) : Prop :=
  ∀ p ∈ G, ∀ q ∈ G, p.1.2 = q.1.2 → (∀ r ≤ B, p.1.1 r = q.1.1 r) →
    (∀ z : ℤ, |z| ≤ (B:ℤ) → p.2 z = q.2 z) → F p = F q

def badPhase (b : Schedule) (g : Waves) (i : ℕ) (p q : State) (m : ℕ) : Prop :=
  totalHeight g (b.l i) (p.1.1 (b.l i) + m) ≠ totalHeight g (b.l i) (q.1.1 (b.l i) + m)

theorem matched (hb : Interleaved b) (hg : Ramps g) (hB : B ≤ b.r i+1)
    (hF : Local F G B) (hp : clockGood b i p) (hq : clockGood b i q)
    (wp : walkGood g (b.l i) p) (wq : walkGood g (b.l i) q)
    (he : encode b g i B p = encode b g i B q) {n : ℕ}
    (hn : n ≤ Nat.sqrt (period (b.l i + 1)))
    (gp : (T b g)^[n] p ∈ G) (gq : (T b g)^[n] q ∈ G)
    (heq : ¬badPhase b g i p q (Suspension.Signs.moves b p.1 n)) :
    F ((T b g)^[n] p) = F ((T b g)^[n] q) := by
  obtain ⟨hs,hh⟩ := read_clock hp hq he
  obtain ⟨hm,hl,hr⟩ := clock_agree hb hp hq hs hh hn
  have hh' := not_ne_iff.mp heq
  refine hF _ gp _ gq ?_ ?_ ?_
  · simp only [Suspension.Signs.iterate_T]
    exact hl
  · intro r hk
    simp only [Suspension.Signs.iterate_T]
    exact hr r (hk.trans hB)
  intro z hz
  have he₁ : Suspension.Signs.displacement b g n p.1 =
      displacement g p.1.1 (Suspension.Signs.moves b p.1 n) :=
    (Suspension.Signs.displacement_eq hp.2.1 g n).2
  have he₂ : Suspension.Signs.displacement b g n q.1 =
      displacement g q.1.1 (Suspension.Signs.moves b q.1 n) :=
    (Suspension.Signs.displacement_eq hq.2.1 g n).2
  have hm' := (Suspension.Signs.moves_le b p.1 n).trans hn
  simp only [Suspension.Signs.iterate_T, he₁, he₂, ← hm, wp _ hm', wq _ hm', ← hh']
  exact read_signs he (height_range hg _ _) hz

def misses (U : State → State) (G : Set State) (p : State) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => U^[n] p ∉ G

def phaseFailures (b : Schedule) (g : Waves) (i : ℕ) (p q : State) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => badPhase b g i p q (Suspension.Signs.moves b p.1 n)

theorem phase_loss (hb : Interleaved b) (hg : Ramps g)
    (hp : clockGood b i p) (hq : clockGood b i q)
    (he : encode b g i B p = encode b g i B q) {N : ℕ}
    (hN : period (b.l i) ≤ N) {η : ℝ} (hη : 4*(b.l i:ℝ)/2^b.l i ≤ η) :
    ((phaseFailures b g i p q N).card : ℝ) ≤ 2 * (η * N) := by
  let A := (Finset.range N).filter fun m =>
    totalHeight g (b.l i) (p.1.1 (b.l i) + m) ≠ totalHeight g (b.l i) (q.1.1 (b.l i) + m)
  have hphase : phaseCode (b.l i) p.1.1 = phaseCode (b.l i) q.1.1 :=
    congrArg (fun c : Record b i B => c.2.1) he
  have hj : 1 ≤ b.l i := by have := hb i; omega
  have hn : (0:ℝ) < N := by exact_mod_cast (odometer_period_pos _).trans_le hN
  have hA : (A.card : ℝ) ≤ η * N :=
    (div_le_iff₀ hn).mp ((phase_estimate hg hp.1 hq.1 hj hN hphase).trans hη)
  have hc : (phaseFailures b g i p q N).card ≤ (A ×ˢ Finset.range 2).card := by
    refine Finset.card_le_card_of_injOn
      (fun n => (Suspension.Signs.moves b p.1 n, ((up b)^[n] p.1).2)) ?_ ?_
    · intro n hn
      obtain ⟨hn,he'⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Suspension.Signs.moves_le b p.1 n).trans_lt
          (Finset.mem_range.mp hn)),he'⟩,Finset.mem_range.mpr
          ((Suspension.Signs.valid_iterate hp.2.1 n).trans_le (Suspension.height_le b _))⟩
    · intro m _ n _ h
      exact (Suspension.Signs.moves_strict hp.2.1).injective
        (congrArg (fun a : ℕ × ℕ => 2*a.1 + a.2) h)
  rw [Finset.card_product, Finset.card_range, Nat.mul_comm] at hc
  exact le_trans (by exact_mod_cast hc : _ ≤ 2 * (A.card : ℝ))
    (mul_le_mul_of_nonneg_left hA (by norm_num))

end Track

end StationaryWords.Shift
