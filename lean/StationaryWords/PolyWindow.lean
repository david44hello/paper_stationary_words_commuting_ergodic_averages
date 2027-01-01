-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PolyMix
@[expose] public section

noncomputable section
namespace StationaryWords.Shift.Poly
open Filter MeasureTheory Topology Finset
open scoped BigOperators

/-- The initial window starts at zero. Time averages below start at one. -/
def view (m : ℕ) (x : Word) : Fin m → Bool := fun r => x r.val

lemma view_cont (m : ℕ) : Continuous (view m) :=
  continuous_pi fun _ => continuous_apply _

lemma iter_coord (n : ℕ) (x : Word) (k : ℤ) : S^[n] x k = x (n + k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S_apply, ih]
    push_cast
    rw [add_assoc]

lemma view_iter (m n : ℕ) (x : Word) :
    view m (S^[n] x) = Walks.block (Walks.forward x) n m := by
  funext r
  simp [view, iter_coord, Walks.block, Walks.forward]

/-- A real observable of a finite initial window. Products of nonnegative
translates stay in this class, even for overlapping windows. -/
def Cylinder (f : Word → ℝ) : Prop :=
  ∃ (m : ℕ) (g : (Fin m → Bool) → ℝ), ∀ x, f x = g (view m x)

variable {ν : Law} {f : Word → ℝ}

lemma Cylinder.cont (hf : Cylinder f) : Continuous f := by
  obtain ⟨m,g,hg⟩ := hf
  rw [show f = g ∘ view m from funext hg]
  exact (continuous_of_discreteTopology (f := g)).comp (view_cont m)

lemma Cylinder.sub (hf : Cylinder f) (c : ℝ) : Cylinder (fun x => f x - c) := by
  obtain ⟨m,g,hg⟩ := hf
  exact ⟨m, fun u => g u - c, fun x => congrArg (· - c) (hg x)⟩

lemma Cylinder.pair (hf : Cylinder f) (j k : ℕ) : Cylinder (Poly.pair f j k) := by
  obtain ⟨m,g,hg⟩ := hf
  let a : Fin m → Fin (j+k+m) := fun i => ⟨j+i.val, by omega⟩
  let b : Fin m → Fin (j+k+m) := fun i => ⟨k+i.val, by omega⟩
  refine ⟨j+k+m, fun u => g (u ∘ a) * g (u ∘ b), fun x => ?_⟩
  simp only [Poly.pair, hg, view_iter]
  rfl

lemma sign_cyl : Cylinder (fun x => sign (x 0)) :=
  ⟨1, fun u => sign (u 0), fun _ => rfl⟩

def test {m : ℕ} (u : Fin m → Bool) (x : Word) : ℝ :=
  if view m x = u then 1 else 0

lemma test_cont {m : ℕ} (u : Fin m → Bool) : Continuous (test u) :=
  Cylinder.cont ⟨m, fun v => if v = u then 1 else 0, fun _ => rfl⟩

lemma test_integral (hs : Stationary ν) {m : ℕ} (u : Fin m → Bool) :
    (∫ x, test u x ∂(ν : Measure Word)) = Walks.patternProb ν u := by
  have hm : MeasurePreserving S (ν : Measure Word) (ν : Measure Word) := hs
  have hset := (isClosed_eq (view_cont m) (continuous_const (y := u))).measurableSet
  have he : {x | Walks.block (Walks.forward x) 1 m = u} = S ⁻¹' {x | view m x = u} := by
    ext x
    rw [Set.mem_ofPred_eq, ← view_iter]
    rfl
  rw [Walks.patternProb, he, hm.measureReal_preimage hset.nullMeasurableSet,
    ← integral_indicator_one hset]
  simp only [test, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]

lemma expand (m : ℕ) (g : (Fin m → Bool) → ℝ) (x : Word) :
    g (view m x) = ∑ u, g u * test u x := by
  simp [test]

def timeAvg (f : Word → ℝ) (x : Word) (N : ℕ) : ℝ :=
  𝔼 n ∈ range N, f (S^[n+1] x)

lemma avg_expand {m : ℕ} {g : (Fin m → Bool) → ℝ} (hg : ∀ x, f x = g (view m x))
    (x : Word) (N : ℕ) :
    timeAvg f x N = ∑ u, g u * timeAvg (test u) x N := by
  simp only [timeAvg, hg, expand m g, expect_eq_sum_div_card]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sum, mul_div_assoc]

lemma integral_expand {m : ℕ} {g : (Fin m → Bool) → ℝ} (hg : ∀ x, f x = g (view m x))
    (hs : Stationary ν) :
    (∫ x, f x ∂(ν : Measure Word)) = ∑ u, g u * Walks.patternProb ν u := by
  simp only [hg, expand m g]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun u _ => by rw [integral_const_mul, test_integral hs]
  · exact fun u _ => (continuous_const.mul (test_cont u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma Icc_range (N : ℕ) : Icc 1 N = Ico 1 (N+1) := by
  ext n
  simp only [mem_Icc, mem_Ico]
  omega

lemma avg_test {m : ℕ} (u : Fin m → Bool) (x : Word) (N : ℕ) :
    timeAvg (test u) x N = Walks.mean (fun n =>
      if Walks.block (Walks.forward x) n m = u then 1 else 0) N := by
  rw [timeAvg, expect_eq_sum_div_card, card_range, Walks.mean, Icc_range,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [test, view_iter, add_comm 1]

/-- Along a filter, both the word and the interval length may vary. -/
def Patterns {ι : Type} (l : Filter ι) (N : ι → ℕ) (x : ι → Word) (ν : Law) : Prop :=
  ∀ (m : ℕ) (u : Fin m → Bool), Tendsto (fun i => timeAvg (test u) (x i) (N i))
    l (𝓝 (Walks.patternProb ν u))

lemma Patterns.cylinder {ι : Type} {l : Filter ι} {N : ι → ℕ} {x : ι → Word}
    (h : Patterns l N x ν) (hs : Stationary ν) (hf : Cylinder f) :
    Tendsto (fun i => timeAvg f (x i) (N i)) l (𝓝 (∫ y, f y ∂(ν : Measure Word))) := by
  obtain ⟨m,g,hg⟩ := hf
  simp only [avg_expand hg, integral_expand hg hs]
  exact tendsto_finsetSum _ fun u _ => (h m u).const_mul (g u)

end StationaryWords.Shift.Poly
