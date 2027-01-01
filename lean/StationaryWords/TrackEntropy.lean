-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TrackEntropyCover
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.TrackEntropy
open MeasureTheory Filter Topology
open scoped Classical

/-! ## Entropy of the tracked name in Theorem 5.2 -/

private theorem two_pow_le_period (j : ℕ) : 2^j ≤ period j := by
  have h : j+1 ≤ (j+1)*2^(j+4) := Nat.le_mul_of_pos_right _ (by positivity)
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.le_succ j).trans (h.trans Nat.lt_two_pow_self.le))

/-- The full interval [P², 2P²] is inside the admissible tracking window. -/
private theorem window_fits (j : ℕ) :
    (2 * period j ^ 2)^2 ≤ period (j+1) := by
  have h₂ : 2 ≤ period j := Nat.le_self_pow (by positivity) _
  have he : (j+1)*2^(j+4) + 3 ≤ (j+1+1)*2^(j+1+4) := by
    rw [show j+1+4 = j+4+1 by omega, pow_succ 2 (j+4)]
    have h : 2^2 ≤ (2 : ℕ)^(j+4) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  calc
    _ ≤ (period j * period j ^ 2)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h₂) 2
    _ = period j ^ 6 := by ring
    _ ≤ period j ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ period (j+1) := by
      unfold period
      rw [← pow_mul, show (8 : ℕ) = 2^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) he)

private theorem index_cost {d j : ℕ} (hd : d ≤ 2 ^ (4 * 2 ^ j)) :
    Real.log (d + 1 : ℝ) ≤ (5 * Real.log 2) * (2 : ℝ)^j := by
  have h : d+1 ≤ 2 ^ (5 * 2 ^ j) := by
    have hp : 0 < (2 : ℕ) ^ j := by positivity
    have hlt : (2 : ℕ)^(4 * 2^j) < 2^(5 * 2^j) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hc : (d + 1 : ℝ) ≤ (2 : ℝ) ^ (5 * 2 ^ j : ℕ) := by exact_mod_cast h
  refine (Real.log_le_log (by positivity) hc).trans_eq ?_
  rw [Real.log_pow]
  push_cast
  ring

private theorem eventual_index_bound {b : Schedule} (hb : Interleaved b) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ d : ℕ, d ≤ 2 ^ (4 * 2 ^ b.l i) →
      Real.log (d + 1 : ℝ) ≤ δ * ((period (b.l i)^2 + 1 : ℕ) : ℝ) := by
  have hmono : StrictMono b.l := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h := (hb i).2.2.1
    have h' := (hb (i+1)).2.1
    omega
  have hg := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    hmono.tendsto_atTop
  filter_upwards [hg.eventually (eventually_ge_atTop (5 * Real.log 2 / δ))] with i hi
  intro d hsize
  have h := (div_le_iff₀ hd).mp hi
  change 5 * Real.log 2 ≤ (2 : ℝ)^b.l i * δ at h
  have hper : (2 : ℝ)^b.l i ≤ (period (b.l i) : ℝ) := by
    exact_mod_cast two_pow_le_period (b.l i)
  calc
    _ ≤ _ := index_cost hsize
    _ ≤ ((2 : ℝ)^b.l i * δ) * (2 : ℝ)^b.l i :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = δ * ((2 : ℝ)^b.l i)^2 := by ring
    _ ≤ _ := by
      push_cast
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hper 2).trans (le_add_of_nonneg_right zero_le_one)) hd.le

private theorem ae_name {σ : Measure Residues} {b : Schedule} {g : Waves}
    {F : State → Bool} (hf : Measurable F) :
    AEMeasurable (name b g F) (law b σ) := by
  have hr : Measurable rotate := by
    apply Measurable.of_eval
    intro j
    exact (measurable_of_countable fun t : ℕ =>
      if j = 0 then 0 else (t+1) % period j).comp (measurable_pi_apply j)
  have hb : Measurable back := by
    apply Measurable.of_eval
    intro j
    exact (measurable_of_countable fun t : ℕ =>
      if j = 0 then 0 else (t+period j-1) % period j).comp (measurable_pi_apply j)
  have hh : Measurable (height b) := by
    unfold height
    apply Measurable.ite _ measurable_const measurable_const
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_eq_fun (measurable_pi_apply (b.r i)) measurable_const).inter
        (measurableSet_lt (measurable_pi_apply (b.r i+1)) measurable_const)
  have hu : Measurable (up b) :=
    Measurable.ite (measurableSet_lt (measurable_snd.add_const _) (hh.comp measurable_fst))
      (measurable_fst.prodMk (measurable_snd.add_const _))
      ((hr.comp measurable_fst).prodMk measurable_const)
  have hd : Measurable (down b) := by
    have h : Measurable (fun x : Base => back x.1) := hb.comp measurable_fst
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (h.prodMk ((hh.comp h).sub_const _))
      (measurable_fst.prodMk (measurable_snd.sub_const _))
  have hj : Measurable (jump g) := by
    apply Measurable.tsum
    intro j
    exact (measurable_of_countable (fun t => if j = 0 then 0 else increment g j t)).comp
      (measurable_pi_apply j)
  have hc : Measurable (clock b g) :=
    Measurable.ite (measurableSet_eq_fun (measurable_snd.add_const _) (hh.comp measurable_fst))
      (hj.comp measurable_fst) measurable_const
  have he : Measurable (fun p : Word × ℤ => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have ht : Measurable (T b g) := by
    refine (hu.comp measurable_fst).prodMk (Measurable.of_eval fun j => ?_)
    exact he.comp (measurable_snd.prodMk (measurable_const.add (hc.comp measurable_fst)))
  have htb : Measurable (Tback b g) := by
    refine (hd.comp measurable_fst).prodMk (Measurable.of_eval fun j => ?_)
    exact he.comp (measurable_snd.prodMk
      (measurable_const.sub ((hc.comp hd).comp measurable_fst)))
  apply Measurable.aemeasurable
  apply Measurable.of_eval
  intro j
  unfold name
  by_cases hj : 0 ≤ j
  · simp only [ite_eq_left hj]
    exact hf.comp (ht.iterate _)
  · simp only [ite_eq_right hj]
    exact hf.comp (htb.iterate _)

private def encode (b : Bool) : Fin 2 := if b then 1 else 0

private theorem encode_injective : Function.Injective encode := by
  intro a b
  cases a <;> cases b <;> simp [encode]

private theorem window_name (b : Schedule) (g : Waves) (F : State → Bool)
    {L : ℕ} (hL : 0 < L) (x : State) (i : Fin (L+1)) :
    window (L-1) (L+1) (name b g F x) i = F ((T b g)^[L+i.val] x) := by
  have he : L-1+1 = L := by omega
  simp only [window, Walks.block, Walks.forward, name, he, Int.natCast_nonneg, ite_true,
    Int.toNat_natCast]

private theorem distance_le (b : Schedule) (g : Waves) (F : State → Bool)
    {L : ℕ} (hL : 0 < L) (x z : State) :
    distance (window (L-1) (L+1) (name b g F x)) (window (L-1) (L+1) (name b g F z)) ≤
      ((Finset.Icc L (2*L)).filter fun n =>
        encode (F ((T b g)^[n] x)) ≠ encode (F ((T b g)^[n] z))).card := by
  refine Finset.card_le_card_of_injOn (fun i : Fin (L+1) => L+i.val) ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    rw [window_name b g F hL, window_name b g F hL] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by dsimp; omega), encode_injective.ne h⟩
  · intro i _ j _ hij
    exact Fin.ext (Nat.add_left_cancel hij)

private theorem pull_cover {σ : Measure Residues} {b : Schedule} {g : Waves}
    {F : State → Bool} {ν : Law} (hf : Measurable F)
    (hn : (ν : Measure Word) = (law b σ).map (name b g F))
    (E : Set State) {A : Set Word} (hA : MeasurableSet A)
    (hsub : E ⊆ name b g F ⁻¹' A) :
    (law b σ).real E ≤ (ν : Measure Word).real A := by
  have hmeas := ae_name (σ := σ) (b := b) (g := g) hf
  have : IsProbabilityMeasure (law b σ) := by
    apply (Measure.isProbabilityMeasure_map_iff hmeas).mp
    rw [← hn]
    infer_instance
  rw [hn, measureReal_def _ A, Measure.map_apply_of_aemeasurable hmeas hA]
  exact measureReal_mono hsub

end StationaryWords.Shift.TrackEntropy

namespace StationaryWords.Shift
open MeasureTheory Filter TrackEntropy
open scoped Classical

/-- Entropy conclusion of Theorem 5.2 from the exact tracking lemma. -/
theorem tracking_entropy (h : Tracking) {σ : Measure Residues} {b : Schedule} {g : Waves}
    (hm : Model σ b g) {F : State → Bool} (hf : Measurable F) {ν : Law}
    (hn : (ν : Measure Word) = (law b σ).map (name b g F)) (hst : Stationary ν) :
    Walks.HasEntropy ν 0 := by
  apply entropy_zero_of_covers hst
  intro δ hd hd'
  have htrack := h σ b g hm 2 (encode ∘ F) ((measurable_of_finite encode).comp hf)
    δ hd (by linarith) Set.univ (Eventually.of_forall fun _ => Set.mem_univ _)
  obtain ⟨i, htr, hsize⟩ := (htrack.and (eventual_index_bound hm.2.1 hd)).exists
  obtain ⟨D, _, hD, E, _, hE, hclose⟩ := htr
  let j := b.l i
  let L := period j ^ 2
  have hL : 0 < L := by unfold L period; positivity
  let read (x : State) := window (L-1) (L+1) (name b g F x)
  refine ⟨L+1, L-1, D.image read, Nat.succ_pos _,
    hsize _ (Finset.card_image_le.trans hD), hE.trans ?_⟩
  apply pull_cover hf hn E (measurableSet_cover _ _ _)
  intro x hx
  obtain ⟨z, hz, hmatch⟩ := hclose x hx
  refine ⟨read z, Finset.mem_image_of_mem read hz, ?_⟩
  have hcount := hmatch L (2*L) le_rfl le_rfl (window_fits j)
  rw [show 2*L - L + 1 = L+1 by omega] at hcount
  exact (Nat.cast_le.mpr (distance_le b g F hL x z)).trans hcount

end StationaryWords.Shift
