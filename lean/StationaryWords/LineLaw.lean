-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Cross
public import StationaryWords.MomentCylinder
public import StationaryWords.ParityConditioning
public import StationaryWords.ParityMoment
public import StationaryWords.FreeSites
@[expose] public section

noncomputable section
namespace StationaryWords.Fields
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
variable {k : ℕ}

open scoped Classical

/-- The conditional law is recovered on cylinder events of all the sites
after exposing the parity of every allowed corner. One site per occupied
corner is then determined by the other sites. -/
theorem conditional_of_moments {q : ℕ} {μ : Law k} [IsProbabilityMeasure μ]
    {b : Lines k} (hk : 3 ≤ k) (hq : k ≤ q)
    (hm : LineMoments q μ b) {u : Site k} (hu : Concurrent b u) :
    ConditionalGroups q μ b u := by
  intro J F hf w H hH
  obtain ⟨G,hcard,hG,hsub,hpattern⟩ := choose_free_sites hk hq b u hu J F hf
  let R : Set (Steps q → ℝ) := {z | ∀ n ∈ J, z n = parities q u w n}
  have hR : MeasurableSet R := by
    unfold R
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  let E := parities q u ⁻¹' (H ∩ R)
  have hE : MeasurableSet E := measurable_parities q u (hH.inter hR)
  have hzero : ∀ A : Sites k, A ⊆ G → A.Nonempty → (∫ y in E, X A y ∂μ) = 0 := by
    intro A ha hne
    exact parity_condition u A (parity_moment hm hk hq hu (fun t ht => hG t (ha ht))
      (hsub A ha hne)) _ (hH.inter hR)
  have e : parities q u ⁻¹' H ∩ pattern ((J.biUnion fun n => corner u n.val) ∪ F) w =
      E ∩ pattern G w := by
    ext y
    change (_ ∧ _) ↔ ((_ ∧ _) ∧ _)
    rw [hpattern]
    change (_ ∧ _ ∧ _) ↔ ((_ ∧ ∀ n ∈ J, parities q u y n = parities q u w n) ∧ _)
    tauto
  dsimp only
  rw [e, moment_cylinder E hE G hzero w, hcard]
  rfl

theorem fair_of_moments {q : ℕ} {μ : Law k} [IsProbabilityMeasure μ]
    {b : Lines k} (hm : LineMoments q μ b) (h : ¬ ∃ u, Concurrent b u)
    (A : Sites k) (ha : ∀ t ∈ A, OnLines b t) : FairOn μ A := by
  intro w
  have hzero : ∀ B : Sites k, B ⊆ A → B.Nonempty → (∫ y in Set.univ, X B y ∂μ) = 0 := by
    intro B hb hne
    rw [Measure.restrict_univ]
    by_contra hn
    obtain ⟨u, hu, _⟩ := hm B hne (fun t ht => ha t (hb ht)) hn
    exact h ⟨u,hu⟩
  have e := moment_cylinder Set.univ MeasurableSet.univ A hzero w
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (by finiteness)).mp
  simpa [Measure.real, ENNReal.toReal_pow, ENNReal.toReal_div] using e

theorem crosslaw_of_moments
    (hline : ∀ {k q : ℕ} {μ : Law k}, FromConstruction q μ → ∀ b, LineMoments q μ b) :
    claimCrosslaw := by
  intro k q μ hc b
  have hm := hline hc b
  obtain ⟨p,ν,rfl,hν,rfl⟩ := hc
  have : IsProbabilityMeasure ν := hν.1
  have : IsProbabilityMeasure (flatLaw p ν) := flatLaw_probability p ν
  exact ⟨fair_of_moments hm, fun _ hu => conditional_of_moments p.hk p.hq hm hu⟩

end StationaryWords.Fields
