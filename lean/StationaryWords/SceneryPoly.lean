-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.SceneryBlock
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology

open Finset StationaryWords.Shift.Poly
open scoped BigOperators

variable {μ : WalkLaw}

/-- Small probability of a collision with the distinguished factor
suffices. At each new degree the error threshold can be chosen before
the number of factors and their locations. -/
theorem cancel_mono [IsProbabilityMeasure μ] (hp : CriticalPath 2 μ)
    (hs : MeasurePreserving shift (sceneryLaw μ) (sceneryLaw μ))
    {ι : Type} {l : Filter ι} {N : ι → ℕ} (ht : Tendsto N l atTop)
    {x : ι → Name} (hx : Patterns l N x ⟨sceneryLaw μ,scenery_probability _⟩)
    (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (r : ℕ) (A : List ℕ), Cylinder (mono r A) →
      overlap μ r A < η → ∀ P : ι → Polynomial ℝ, (∀ i, (P i).natDegree ≤ d) →
      ∀ᶠ i in l, ‖total (mono r A) (x i) (P i) (N i)‖ < ε := by
  have := hp.1
  induction d generalizing ε with
  | zero =>
    refine ⟨ε,he,?_⟩
    intro r A hc h P hP
    have hl := (hx.cylinder hs hc).abs
    have he' := (monomial_bound r A).trans_lt h
    filter_upwards [hl.eventually (gt_mem_nhds he')] with i hi
    rwa [total_zero_degree _ _ _ (hP i)]
  | succ d ih =>
    let δ := (ε/2)^2 / 4
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨η,hη,h⟩ := ih δ hd
    refine ⟨η/2,half_pos hη,?_⟩
    intro r A hc hv P hP
    obtain ⟨L,hL⟩ := exists_nat_gt (1/δ)
    obtain ⟨t,htc,htp⟩ := pair_control hp.2.1.toMeasurePreserving
      (spread_of_small (small_of_rate hp)) r A (half_pos hη) L
    have ht' : 1/δ < (t.card : ℝ) := hL.trans_le (Nat.cast_le.mpr htc)
    have ht0 : (0:ℝ) < t.card := (by positivity : 0 < 1/δ).trans ht'
    have hne : t.Nonempty := card_pos.mp (Nat.cast_pos.mp ht0)
    have hsize : 1 / (t.card:ℝ) < δ :=
      (div_lt_iff₀ ht0).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hd).mp ht')
    have hb : ∀ᶠ i in l, ∀ j ∈ t, ∀ k ∈ t, j ≠ k →
        ‖total (mono (j+r) (pairs r A j k)) (x i) (diff (P i) j k) (N i)‖ < δ := by
      refine t.eventually_all.mpr fun j hj => t.eventually_all.mpr fun k hk => ?_
      by_cases heq : j = k
      · exact Eventually.of_forall fun _ h => (h heq).elim
      have hpair := hc.pair j k
      rw [pair_mono] at hpair
      have hh : overlap μ (j+r) (pairs r A j k) < η := by
        linarith [htp j hj k hk heq]
      exact (h _ _ hpair hh (fun i => diff (P i) j k)
        (fun i => diff_degree (hP i) j k)).mono fun _ hi _ => hi
    let v := fun i => term (mono r A) (x i) (P i)
    have hunit : ∀ i n, ‖v i n‖ ≤ 1 := by
      intro i n
      unfold v
      rw [term_norm,Real.norm_eq_abs,mono_abs]
    filter_upwards [hb, block_error ht v hunit hne (half_pos he),
      ht.eventually (eventually_gt_atTop 0)] with i hi herr hn
    let b := 𝔼 n ∈ range (N i), 𝔼 j ∈ t, v i (n+j)
    let a := total (mono r A) (x i) (P i) (N i)
    have hb' : ‖b‖ ^ 2 ≤ δ + δ := block_average hne hd hsize hn hi
    have hsmall : ‖b‖ < ε/2 := by
      unfold δ at hb'
      nlinarith
    have he' : ‖b-a‖ ≤ ε/2 := herr
    change ‖a‖ < ε
    have ha := norm_sub_le b (b-a)
    rw [sub_sub_cancel] at ha
    linarith

theorem polynomial (hp : CriticalPath 2 μ) (he : Ergodic shift (sceneryLaw μ))
    {a : Word} (ha : Generic a (sceneryLaw μ)) : PolyCancellation a := by
  have := hp.1
  intro d ε hε
  let B := {P : Polynomial ℝ // P.natDegree ≤ d}
  let x : Name := fun k => a k.toNat
  have hx : forward x = a := by funext n; simp [forward,x]
  let l : Filter (ℕ × B) := atTop ×ˢ ⊤
  let ν : StationaryWords.Shift.Law := ⟨sceneryLaw μ, inferInstance⟩
  have hn : Tendsto Prod.fst l atTop := tendsto_fst
  have hpat : Patterns l Prod.fst (fun _ => x) ν := by
    intro m u
    simp only [avg_test,hx]
    exact (ha m u).comp hn
  obtain ⟨η,hη,h⟩ := cancel_mono hp he.toMeasurePreserving hn hpat d ε hε
  have hz : mono 0 [] = coord := by funext y; simp [mono,coord]; rfl
  have hc : Cylinder (mono 0 []) := by rw [hz]; exact sign_cyl
  have hv : overlap μ 0 [] < η := by simpa [overlap] using hη
  have hlim := h 0 [] hc hv (fun i => i.2.val) (fun i => i.2.property)
  rw [hz] at hlim
  filter_upwards [uniform_iff.mp hlim] with n hn
  intro P hP
  simpa only [total_coord,hx] using hn ⟨P,hP⟩

end StationaryWords.Walks.Scenery
