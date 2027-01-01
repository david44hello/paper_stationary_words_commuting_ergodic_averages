-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.PolyInduction
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Poly
open Filter MeasureTheory Finset

variable {ν : Law}

def coord (x : Word) : ℝ := sign (x 0)

def translate (a : Word) (h : ℤ) : Word := fun k => a (h+k)

lemma translate_cont (h : ℤ) : Continuous (fun a => translate a h) :=
  continuous_pi fun _ => continuous_apply _

lemma total_coord (x : Word) (P : Polynomial ℝ) (N : ℕ) :
    total coord x P N = Walks.complexMean
      (fun n => Walks.complexWord (Walks.forward x) n * Walks.phase P n) N := by
  rw [total, expect_eq_sum_div_card, card_range, Walks.complexMean, Icc_range,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [term, coord, iter_coord, add_zero, Walks.complexWord, Walks.forward, add_comm 1]
  rfl

lemma total_translate (a : Word) (h : ℤ) (P : Polynomial ℝ) (N : ℕ) :
    total coord (translate a h) P N = PolyMean a h P N := by
  rw [total_coord]
  rfl

lemma test_translate {m : ℕ} (u : Fin m → Bool) (a : Word) (h : ℤ) (N : ℕ) :
    timeAvg (test u) (translate a h) N = Walks.mean (fun n =>
      if (fun i : Fin m => a (h+n+i.val)) = u then 1 else 0) N := by
  have he (n : ℕ) : Walks.block (Walks.forward (translate a h)) n m =
      (fun i : Fin m => a (h+n+i.val)) := by
    funext i
    simp only [Walks.block, Walks.forward, translate, Nat.cast_add, add_assoc]
  simp only [avg_test, he]

def UniformPatterns {α : Type} (x : α → Word) (ν : Law) : Prop :=
  ∀ (m : ℕ) (u : Fin m → Bool) (ε : ℝ), 0 < ε →
    ∀ᶠ N in atTop, ∀ a, |timeAvg (test u) (x a) N - Walks.patternProb ν u| < ε

lemma uniform_iff {B : Type} {p : ℕ × B → Prop} :
    (∀ᶠ i in (atTop : Filter ℕ) ×ˢ (⊤ : Filter B), p i) ↔
      ∀ᶠ n in atTop, ∀ b, p (n,b) := by
  constructor
  · intro he
    obtain ⟨A,hA,D,hD,h⟩ := eventually_prod_iff.mp he
    filter_upwards [hA] with n hn
    exact fun b => h hn (Filter.eventually_top.mp hD b)
  · intro he
    exact (tendsto_fst.eventually he).mono fun i hi => hi i.2

/-- Uniformity over arbitrary parameter sets, with no countability assumption. -/
theorem family (hs : Stationary ν) (hw : WeakMixing ν)
    (h0 : (∫ x, sign (x 0) ∂(ν : Measure Word)) = 0)
    {α : Type} {x : α → Word} (hx : UniformPatterns x ν)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ a, ∀ P : Polynomial ℝ, P.natDegree ≤ d →
      ‖total coord (x a) P N‖ < ε := by
  -- One eventual bound will hold for every parameter and every allowed polynomial.
  let B := α × {P : Polynomial ℝ // P.natDegree ≤ d}
  let l : Filter (ℕ × B) := atTop ×ˢ ⊤
  have hp : Patterns l Prod.fst (fun i => x i.2.1) ν := by
    intro m u
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    have ht : Tendsto Prod.fst l atTop := tendsto_fst
    filter_upwards [ht.eventually (hx m u δ hδ)] with i hi
    rw [Real.dist_eq]
    exact hi i.2.1
  have hc : Cylinder coord := sign_cyl
  have hh : ∀ᶠ i in (atTop : Filter ℕ) ×ˢ (⊤ : Filter B),
      ‖total coord (x i.2.1) i.2.2.val i.1‖ < ε :=
    cancellation hs hw tendsto_fst hp d hc h0 (fun i => i.2.2.val)
      (fun i => i.2.2.property) ε hε
  filter_upwards [uniform_iff.mp hh] with N hN
  exact fun a P hP => hN (a,⟨P,hP⟩)

theorem generic (hs : Stationary ν) (hw : WeakMixing ν)
    (h0 : (∫ x, sign (x 0) ∂(ν : Measure Word)) = 0)
    (a : Walks.Word) (ha : Walks.Generic a ν) : Walks.PolyCancellation a := by
  let x : Word := fun k => a k.toNat
  have hx : Walks.forward x = a := by funext n; simp [Walks.forward, x]
  have hp : UniformPatterns (fun _ : Unit => x) ν := by
    intro m u δ hδ
    filter_upwards [Metric.tendsto_nhds.mp (ha m u) δ hδ] with N hN
    intro _
    rw [avg_test, hx, ← Real.dist_eq]
    exact hN
  intro d ε hε
  filter_upwards [family hs hw h0 hp d ε hε] with N hN
  intro P hP
  simpa only [total_coord, hx] using hN () P hP

theorem uniform (hs : Stationary ν) (hw : WeakMixing ν)
    (h0 : (∫ x, sign (x 0) ∂(ν : Measure Word)) = 0)
    (a : Word) (ha : UniformGeneric a ν) : UniformPoly {a} := by
  have hp : UniformPatterns (translate a) ν := by
    intro m u δ hδ
    simp only [test_translate]
    exact ha m u δ hδ
  intro d ε hε
  filter_upwards [family hs hw h0 hp d ε hε] with N hN
  rintro b (rfl : b = a) h P hP
  rw [← total_translate]
  exact hN h P hP

end StationaryWords.Shift.Poly
