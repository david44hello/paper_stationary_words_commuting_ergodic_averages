-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section

namespace StationaryWords.Fields
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

abbrev Site (k : ℕ) := Fin k → ℤ
abbrev Field (k : ℕ) := Site k → Bool
abbrev Law (k : ℕ) := Measure (Field k)
abbrev Sites (k : ℕ) := Finset (Site k)

variable {k : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def layer (t : Site k) : ℤ := ∑ i, t i

def linear (t : Site k) : ℤ := ∑ i, ((i.val : ℤ) + 1) * t i

def axis (i : Fin k) (n : ℤ) : Site k := Pi.single i n

def vertex (u : Site k) (n : ℤ) (i : Fin k) : Site k := u + axis i n

def corner (u : Site k) (n : ℤ) : Sites k := Finset.univ.image (vertex u n)

def Allowed (q : ℕ) (n : ℤ) : Prop := n ≡ 1 [ZMOD (q : ℤ)]

def IsCorner (q : ℕ) (A : Sites k) : Prop :=
  ∃ u n, Allowed q n ∧ A = corner u n

def X (A : Sites k) (y : Field k) : ℝ := ∏ t ∈ A, sign (y t)

def Y (u : Site k) (n : ℤ) : Field k → ℝ := X (corner u n)

def shift (u : Site k) (y : Field k) : Field k := fun t => y (u + t)

def Stationary (μ : Law k) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ u, MeasurePreserving (shift u) μ μ

def pattern (A : Sites k) (σ : Field k) : Set (Field k) :=
  Set.pi (↑A : Set (Site k)) (fun t => {σ t})

def FairOn (μ : Law k) (A : Sites k) : Prop :=
  ∀ σ, μ (pattern A σ) = (1 / 2 : ℝ≥0∞) ^ A.card

def CornerPair (q : ℕ) (u : Site k) (n m : ℤ) (E : Sites k) : Prop :=
  Allowed q n ∧ Allowed q m ∧ n ≠ m ∧ E = corner u n ∪ corner u m

def MomentField (q : ℕ) (μ : Law k) : Prop :=
  Stationary μ ∧ (∀ A : Sites k, A.card < 2 * k → FairOn μ A) ∧
    ∀ A : Sites k, A.card = 2 * k → ¬ FairOn μ A → ∃ u n m, CornerPair q u n m A

def fair : Measure Bool := uniformOn Set.univ

instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

def iid (k : ℕ) : Law k := Measure.infinitePi (fun _ => fair)

def gram (μ : Law k) (A B : Sites k) : ℝ := ∫ y, X A y * X B y ∂μ

def gamma (μ : Law k) (n m : ℤ) : ℝ := gram μ (corner 0 n) (corner 0 m)

def Index (A : Sites k) : Prop := A.Nonempty ∧ A.card ≤ k

def Mixed (q : ℕ) (u : Site k) (n m : ℤ) (A B : Sites k) : Prop :=
  CornerPair q u n m (A ∪ B) ∧ Disjoint A B ∧ A.card = k ∧ B.card = k ∧
    A ≠ corner u n ∧ A ≠ corner u m

def SameStart (q : ℕ) (A B : Sites k) : Prop :=
  ∃ u n m, Allowed q n ∧ Allowed q m ∧ A = corner u n ∧ B = corner u m

def GramBlocks (q : ℕ) (μ : Law k) : Prop :=
  (∀ (u v : Site k) (n m : ℤ), Allowed q n → Allowed q m →
    corner u n = corner v m → u = v ∧ n = m) ∧
  (∀ u v n m, Allowed q n → Allowed q m →
    gram μ (corner u n) (corner v m) = if u = v then gamma μ n m else 0) ∧
  (∀ u n m A B, Mixed q u n m A B →
    ¬ IsCorner q A ∧ ¬ IsCorner q B ∧ gram μ A B = gamma μ n m ∧
    gram μ B A = gamma μ n m ∧
    ∀ v r s C, Mixed q v r s A C → B = C ∧ u = v ∧
      ((n = r ∧ m = s) ∨ (n = s ∧ m = r))) ∧
  (∀ A, Index A → gram μ A A = 1) ∧
  ∀ A B, Index A → Index B → A ≠ B → ¬ SameStart q A B →
    (¬ ∃ u n m, Mixed q u n m A B) → gram μ A B = 0

def GramBounds (q : ℕ) (μ : Law k) : Prop :=
  ∀ (S : Finset (Sites k)) (a : Sites k → ℂ),
    (∀ A ∈ S, Index A ∧ ¬ IsCorner q A) →
    let mass := ∑ A ∈ S, ‖a A‖ ^ 2
    let energy := ∫ y, ‖∑ A ∈ S, a A * (X A y : ℂ)‖ ^ 2 ∂μ
    (1 / (2 * (k : ℝ))) * mass ≤ energy ∧ energy ≤ (2 - 1 / (2 * (k : ℝ))) * mass

def claimCornergram : Prop :=
  ∀ (k q : ℕ), 3 ≤ k → k ≤ q → ∀ μ : Law k, MomentField q μ →
    GramBlocks q μ ∧
    (∀ n m, Allowed q n → Allowed q m → n ≠ m →
      |gamma μ n m| ≤ 1 - 1 / (2 * (k : ℝ))) ∧ GramBounds q μ

def avg (f : ℕ → ℂ) (N : ℕ) : ℂ := (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℂ)

def UnitWeights (a : ℕ → ℂ) : Prop := ∀ n, 0 < n → ‖a n‖ ≤ 1

def claimDiscard : Prop :=
  ∀ (k q : ℕ), 3 ≤ k → k ≤ q → ∀ μ : Law k, MomentField q μ →
    ∀ (A : ℕ → Sites k) (B : ℕ) (a : ℕ → ℂ), UnitWeights a →
    (∀ n, 0 < n → Index (A n) ∧ ¬ IsCorner q (A n)) →
    (∀ N F, ((Finset.Icc 1 N).filter fun n => A n = F).card ≤ B) →
    (∀ N : ℕ, 0 < N →
      (∫ y, ‖avg (fun n => a n * X (A n) y) N‖ ^ 2 ∂μ) ≤ 2 * (B : ℝ) / N) ∧
    (∀ᵐ y ∂μ, Tendsto (avg fun n => a n * X (A n) y) atTop (𝓝 0))

open scoped Classical in

def claimDiscardOutside : Prop :=
  ∀ (k q : ℕ), 3 ≤ k → k ≤ q → ∀ μ : Law k, MomentField q μ →
    ∀ (A : ℕ → Sites k) (B : ℕ) (a : ℕ → ℂ), UnitWeights a →
    (∀ n, 0 < n → (A n).card = k) →
    (∀ N F, ((Finset.Icc 1 N).filter fun n => A n = F).card ≤ B) →
    ∀ᵐ y ∂μ, Tendsto (avg fun n => if IsCorner q (A n) then 0 else a n * X (A n) y)
      atTop (𝓝 0)

structure Params (k : ℕ) where
  q : ℕ
  r : ℕ
  h : ℝ
  hk : 3 ≤ k
  hq : k ≤ q
  hr : r ∈ Set.Icc 1 q
  hh : h ∈ Set.Ico 0 (Real.log 2)

abbrev Base (k : ℕ) := Fin k → Site k → ℝ

def baseShift (u : Site k) (z : Base k) : Base k := fun i t => z i (u + t)

def cube (k R : ℕ) : Sites k :=
  Finset.Icc (fun _ => -(R : ℤ)) (fun _ => (R : ℤ))

def entropy {Ω α : Type} [MeasurableSpace Ω] [Fintype α] (ν : Measure Ω) (f : Ω → α) : ℝ :=
  ∑ a, let p := ν.real {x | f x = a}; -p * Real.log p

def entropyRate {Ω α : Type} [MeasurableSpace Ω] [Fintype α] (ν : Measure Ω)
    (f : Ω → Site k → α) : ℝ :=
  limsup (fun R : ℕ =>
    entropy ν (fun x (t : ↥(cube k R)) => f x t) / ((cube k R).card : ℝ)) atTop

def InputLaw (ν : Measure (Base k)) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ u, MeasurePreserving (baseShift u) ν ν) ∧
    (∀ᵐ z ∂ν, ∀ i t, |z i t| ≤ 1) ∧
    ∀ (d : ℕ) (f : Base k → Fin d), Measurable f →
      entropyRate ν (fun z t => f (baseShift t z)) = 0

abbrev Axes (k : ℕ) := Fin k × Site k → Bool
abbrev Pairs (k : ℕ) := Fin k × Fin k × Site k → Bool
abbrev Aux (k q : ℕ) := (ℤ → Fin q) × (ℤ → unitInterval) ×
  (ℤ × ℤ → unitInterval) × Pairs k × Field k

def auxLaw (k q : ℕ) : Measure (Aux k q) :=
  (Measure.infinitePi fun _ : ℤ => uniformOn (Set.univ : Set (Fin q))).prod
    ((Measure.infinitePi fun _ : ℤ => (volume : Measure unitInterval)).prod
      ((Measure.infinitePi fun _ : ℤ × ℤ => (volume : Measure unitInterval)).prod
        ((Measure.infinitePi fun _ : Fin k × Fin k × Site k => fair).prod (iid k))))

def axesLaw (k : ℕ) : Measure (Axes k) := Measure.infinitePi (fun _ => fair)

def axialKey (a : Fin k) (t : Site k) : Fin k × Site k := (a, Function.update t a 0)

def pairKey (q : ℕ) (a b : Fin k) (t : Site k) : Fin k × Fin k × Site k :=
  let i := min a b
  let j := max a b
  let d := t i / (q : ℤ) * q
  (i, j, t - (axis i d - axis j d))

def label (p : Params k) (c : Fin p.q) (t : Site k) : Fin k :=
  let j := (((c.val : ℤ) + linear t - 1) % p.q).toNat
  if j < p.q / k * k then
    ⟨j % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) p.hk)⟩
  else ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) p.hk) Nat.one_pos⟩

def tau (p : Params k) : ℝ := 1 - p.h / Real.log 2

def selectedValue (p : Params k) (z : Base k) (D : Axes k) (w : Aux k p.q)
    (t : Site k) (a : Fin k) : ℝ :=
  let threshold := (1 + z a (vertex t ((p.r : ℤ) - 1) a)) / 2
  let rounded : ℝ := if (w.2.2.1 (layer t, linear t) : ℝ) ≤ threshold then 1 else -1
  rounded * sign (D (axialKey a t)) *
    ∏ b ∈ Finset.univ.erase a, sign (w.2.2.2.1 (pairKey p.q a b (t - axis a 1)))

def sample (p : Params k) (z : Base k) (D : Axes k) (w : Aux k p.q) : Field k :=
  fun t =>
    if (w.2.1 (layer t) : ℝ) ≤ tau p then
      if 0 < selectedValue p z D w t (label p (w.1 (layer t)) t) then true else false
    else w.2.2.2.2 t

def flatLaw (p : Params k) (ν : Measure (Base k)) : Law k :=
  ((ν.prod (axesLaw k)).prod (auxLaw k p.q)).map
    (fun x => sample p x.1.1 x.1.2 x.2)

abbrev Source (k q : ℕ) := (Base k × Axes k) × Aux k q

def FromConstruction (q : ℕ) (μ : Law k) : Prop :=
  ∃ (p : Params k) (ν : Measure (Base k)), p.q = q ∧ InputLaw ν ∧ μ = flatLaw p ν

abbrev Lines (k : ℕ) := Fin k → Site k

def Concurrent (b : Lines k) (u : Site k) : Prop := ∀ i, ∃ n, u = vertex (b i) n i

def OnLines (b : Lines k) (t : Site k) : Prop := ∃ i n, t = vertex (b i) n i

abbrev Steps (q : ℕ) := {n : ℤ // Allowed q n}

def parities (q : ℕ) (u : Site k) (y : Field k) (n : Steps q) : ℝ := Y u n.val y

def residual (q : ℕ) (u t : Site k) : Prop :=
  ∀ n : Steps q, t ∉ corner u n.val

def ConditionalGroups (q : ℕ) (μ : Law k) (b : Lines k) (u : Site k) : Prop :=
  ∀ (S : Finset (Steps q)) (F : Sites k), (∀ t ∈ F, OnLines b t ∧ residual q u t) →
    ∀ (σ : Field k) (H : Set (Steps q → ℝ)), MeasurableSet H →
    let E := parities q u ⁻¹' H
    let A := (S.biUnion fun n => corner u n.val) ∪ F
    μ.real (E ∩ pattern A σ) =
      (1 / 2 : ℝ) ^ ((k - 1) * S.card + F.card) *
        μ.real (E ∩ {y | ∀ n ∈ S, parities q u y n = parities q u σ n})

def claimCrosslaw : Prop :=
  ∀ (k q : ℕ) (μ : Law k), FromConstruction q μ → ∀ b : Lines k,
    ((¬ ∃ u, Concurrent b u) → ∀ A : Sites k, (∀ t ∈ A, OnLines b t) → FairOn μ A) ∧
    (∀ u, Concurrent b u → ConditionalGroups q μ b u)

def ValidList (q B : ℕ) (b : Lines k) {N : ℕ} (A : Fin N → Sites k) : Prop :=
  (∀ j, Index (A j) ∧ ¬ IsCorner q (A j) ∧ ∀ t ∈ A j, OnLines b t) ∧
  ∀ t, (Finset.univ.filter fun j => t ∈ A j).card ≤ B

def WeightsOn (q : ℕ) (b : Lines k) {N : ℕ} (a : Fin N → Field k → ℂ) : Prop :=
  (∀ j y, ‖a j y‖ ≤ 1) ∧
  ((¬ ∃ u, Concurrent b u) → ∀ j, ∃ c, ∀ y, a j y = c) ∧
  (∀ u, Concurrent b u → ∀ j, Measurable[MeasurableSpace.comap (parities q u) inferInstance] (a j))

def listSum {N : ℕ} (A : Fin N → Sites k) (a : Fin N → Field k → ℂ) (y : Field k) : ℂ :=
  ∑ j, a j y * X (A j) y

def claimMissedpaths : Prop :=
  ∀ (k q : ℕ) (μ : Law k), FromConstruction q μ →
    ∀ (N B : ℕ) (b : Lines k) (A : Fin N → Sites k) (a : Fin N → Field k → ℂ),
    0 < B → ValidList q B b A → WeightsOn q b a → ∀ δ : ℝ, 0 < δ →
    let bad := {y | δ * N ≤ ‖listSum A a y‖}
    let bound := 4 * Real.exp (-(δ ^ 2 * N) / (4 * (k : ℝ) ^ 2 * B))
    μ.real bad ≤ bound ∧
      ∀ u, Concurrent b u → ∀ H : Set (Steps q → ℝ), MeasurableSet H →
        μ.real (bad ∩ (parities q u ⁻¹' H)) ≤ bound * μ.real (parities q u ⁻¹' H)

def claimSubexponentialLists : Prop :=
  ∀ (k q : ℕ) (μ : Law k), FromConstruction q μ →
    ∀ (B : ℕ) (M : ℕ → ℕ) (b : ∀ N, Fin (M N) → Lines k)
      (A : ∀ N, Fin (M N) → Fin N → Sites k)
      (a : ∀ N, Fin (M N) → Fin N → Field k → ℂ),
    0 < B → Tendsto (fun N => Real.log (M N + 1 : ℝ) / N) atTop (𝓝 0) →
    (∀ N j, ValidList q B (b N j) (A N j) ∧ WeightsOn q (b N j) (a N j)) →
    ∀ᵐ y ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ j, ‖listSum (A N j) (a N j) y‖ < ε * N

def CommonPolynomial (b : Lines k) (p : Fin k → Polynomial ℤ) : Prop :=
  ∃ (u : Site k) (P : Polynomial ℤ), ∀ i n,
    vertex (b i) ((p i).eval n) i = vertex u (P.eval n) i

def claimPolynomialTests : Prop :=
  ∀ (k q : ℕ) (μ : Law k), FromConstruction q μ →
    ∀ᵐ y ∂μ, ∀ (b : Lines k) (p : Fin k → Polynomial ℤ),
      (∀ i, 0 < (p i).natDegree) → ¬ CommonPolynomial b p →
      Tendsto (avg fun n => ∏ i, (sign (y (vertex (b i) ((p i).eval n) i)) : ℂ)) atTop (𝓝 0)

abbrev Path (k : ℕ) := ℕ → Site k

def InLayer (u : Path k) : Prop := ∀ n, 0 < n → layer (u n) = 0

def block (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))

def visits (u : Path k) (j : ℕ) (F : Sites k) : ℕ :=
  ((block j).filter fun n => u n ∈ F).card

def occupation (u : Path k) (j : ℕ) (δ : ℝ) : ℕ :=
  sInf {m | ∃ F : Sites k, F.card = m ∧ δ * 2 ^ j ≤ (visits u j F : ℝ)}

def HeavyVisits (u : Path k) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → Summable (fun j : ℕ => (1 / 2 : ℝ) ^ occupation u j δ)

def SingleIntervals (u : Path k) : Prop :=
  ∀ v, (∃ n, 0 < n ∧ u n = v) →
    ∃ l r : ℕ, 0 < l ∧ l ≤ r ∧ ∀ n, 0 < n → (u n = v ↔ l ≤ n ∧ n ≤ r)

def movingAvg (a : ℕ → ℂ) (u : Path k) (y : Field k) : ℕ → ℂ :=
  avg fun n => a n * Y (u n) n y

def Cancels (a : ℕ → ℂ) (u : Path k) (y : Field k) : Prop :=
  Tendsto (movingAvg a u y) atTop (𝓝 0)

def Diverges (u : Path k) (y : Field k) : Prop :=
  ¬ ∃ z : ℂ, Tendsto (movingAvg 1 u y) atTop (𝓝 z)

def axialProduct (D : Axes k) (u : Site k) : ℝ := ∏ i, sign (D (axialKey i u))

def originalProduct (z : Base k) (u : Site k) (n : ℤ) : ℝ :=
  ∏ i, z i (vertex u n i)

open scoped Classical in
def movingMean (p : Params k) (z : Base k) (D : Axes k) (u : Site k) (n : ℕ) : ℝ :=
  if Allowed p.q n then
    tau p * ((p.q / k : ℕ) : ℝ) / p.q * axialProduct D u *
      originalProduct z u ((n : ℤ) + p.r - 1)
  else 0

def claimMovingmean : Prop :=
  ∀ (k : ℕ) (p : Params k) (ν : Measure (Base k)), InputLaw ν →
    ∀ u : Path k, InLayer u → ∀ᵐ x ∂(ν.prod (axesLaw k)),
    ∀ S : Finset ℕ, 0 ∉ S → ∀ σ : ℕ → Bool,
      (auxLaw k p.q).real {w | ∀ n ∈ S, Y (u n) n (sample p x.1 x.2 w) = sign (σ n)} =
        ∏ n ∈ S, ((1 + sign (σ n) * movingMean p x.1 x.2 (u n) n) / 2)

def claimMovingcorner : Prop :=
  ∀ (k : ℕ) (p : Params k) (u : Path k), InLayer u →
    (HeavyVisits u → ∀ ν : Measure (Base k), InputLaw ν →
      ∀ a, UnitWeights a → ∀ᵐ y ∂(flatLaw p ν), Cancels a u y) ∧
    (SingleIntervals u → ¬ HeavyVisits u →
      ∀ᵐ y ∂(flatLaw p (Measure.dirac 1)), Diverges u y)

def EvenBlocks {α : Type} [DecidableEq α] (u : ℕ → α) : Prop :=
  ∀ j, ∀ v ∈ (block j).image u, ∀ w ∈ (block j).image u,
    ((block j).filter fun n => u n = v).card ≤ ((block j).filter fun n => u n = w).card + 1

def claimEvenBlocks : Prop :=
  ∀ (k : ℕ) (u : Path k), EvenBlocks u →
    let m := fun j => ((block j).image u).card
    (∀ j (δ : ℝ), 0 < δ → δ < 1 →
      δ * m j / 2 ≤ (occupation u j δ : ℝ) ∧ occupation u j δ ≤ ⌈δ * m j⌉₊) ∧
    (Tendsto (fun j => (m j : ℝ) / Real.log (j + 2)) atTop atTop → HeavyVisits u) ∧
    ((∃ C : ℝ, ∀ᶠ j in atTop, (m j : ℝ) ≤ C * Real.log (j + 2)) → ¬ HeavyVisits u)

abbrev Increments (k : ℕ) := ℤ → Site k

def next (c : Increments k) : Increments k := fun j => c (j + 1)

def StationaryIncrements (ρ : Measure (Increments k)) : Prop :=
  IsProbabilityMeasure ρ ∧ MeasurePreserving next ρ ρ ∧ (∀ᵐ c ∂ρ, ∀ j, layer (c j) = 0)

def walk (c : Increments k) (n : ℕ) : Site k := ∑ j ∈ Finset.range n, c j

def StationaryCancellation (μ : Law k) : Prop :=
  ∀ ρ : Measure (Increments k), StationaryIncrements ρ →
    ∀ᵐ x ∂(ρ.prod μ), Cancels 1 (walk x.1) x.2

def returns (c : Increments k) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n => walk c n = 0).card

def DyadicReturns (c : Increments k) : Prop :=
  Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * returns c (2 ^ (j + 1))

def SmallReturns (c : Increments k) : Prop :=
  Tendsto (fun N : ℕ => (returns c N : ℝ) * Real.log (Real.log N) / N) atTop (𝓝 0)

def claimLocalreturns : Prop :=
  ∀ (k q : ℕ), 3 ≤ k → k ≤ q → ∀ (μ : Law k) (ρ : Measure (Increments k)),
    StationaryIncrements ρ →
    ((MomentField q μ ∧ ((∀ᵐ c ∂ρ, DyadicReturns c) ∨
      (∀ᵐ c ∂ρ, {n : ℕ | 0 < n ∧ walk c n = 0}.Finite))) ∨
      (FromConstruction q μ ∧ ∀ᵐ c ∂ρ, SmallReturns c)) →
    ∀ a, UnitWeights a → ∀ᵐ x ∂(ρ.prod μ), Cancels a (walk x.1) x.2

abbrev Plane := ℤ × ℤ → Bool

def planeShift (a : ℤ × ℤ) (x : Plane) : Plane := fun t => x (a + t)

def CenteredMixing (π : Measure Plane) : Prop :=
  IsProbabilityMeasure π ∧ (∀ a, MeasurePreserving (planeShift a) π π) ∧
    (∫ x, sign (x 0) ∂π) = 0 ∧
    ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
      Tendsto (fun a => π.real (A ∩ (planeShift a ⁻¹' B))) cofinite (𝓝 (π.real A * π.real B))

def form (d : Fin k → ℤ) (t : Site k) : ℤ := ∑ i, d i * t i

def planeNames (d : Fin k → ℤ) (x : Fin k → Plane) : Base k :=
  fun i t => sign (x i (form d t - d i * layer t, layer t))

def planeLaw (d : Fin k → ℤ) (π : Measure Plane) : Measure (Base k) :=
  (Measure.infinitePi fun _ : Fin k => π).map (planeNames d)

def PlaneConstruction (q : ℕ) (h : ℝ) (d : Fin k → ℤ) (μ : Law k) : Prop :=
  ∃ (p : Params k) (π : Measure Plane), p.q = q ∧ p.h = h ∧ p.r = 1 ∧
    CenteredMixing π ∧ μ = flatLaw p (planeLaw d π)

def claimStationarymoves : Prop :=
  ∀ (k q : ℕ) (h : ℝ) (d : Fin k → ℤ) (μ : Law k),
    Function.Injective d → PlaneConstruction q h d μ → StationaryCancellation μ
end StationaryWords.Fields

namespace StationaryWords.Walks
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

abbrev Word := ℕ → Bool
abbrev Name := ℤ → Bool
abbrev Law := Measure Name
abbrev Increments (G : Type*) := ℤ → G
abbrev WalkLaw := Measure (Increments ℤ)

def sign (b : Bool) : ℝ := if b then 1 else -1

def forward (z : Name) : Word := fun n => z n

def complexWord (a : Word) : ℕ → ℂ := fun n => (sign (a n) : ℂ)

def shift {A : Type*} (x : ℤ → A) : ℤ → A :=
  SymbolicDynamics.FullShift.shift 1 x

def fair (I : Type*) : Measure (I → Bool) :=
  Measure.infinitePi (fun _ : I => uniformOn (Set.univ : Set Bool))

instance fair_probability (I : Type*) : IsProbabilityMeasure (fair I) := by
  unfold fair
  infer_instance

def position {G : Type*} [AddCommGroup G] (c : Increments G) (n : ℕ) : G :=
  ∑ j ∈ Finset.range n, c (j : ℤ)

def positionZ {G : Type*} [AddCommGroup G] (c : Increments G) : ℤ → G
  | .ofNat n => position c n
  | .negSucc n => -(∑ j ∈ Finset.range (n+1), c (Int.negSucc j))

def readScenery (x : Increments ℤ × (ℤ → Bool)) : Name :=
  fun t => x.2 (positionZ x.1 t)

def sceneryLaw (μ : WalkLaw) : Law :=
  (μ.prod (fair ℤ)).map readScenery

instance scenery_probability (μ : WalkLaw) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sceneryLaw μ) := by
  unfold sceneryLaw
  infer_instance

open scoped Classical in
def visits {G : Type*} [AddCommGroup G] (c : Increments G) (a : G) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n => position c n = a).card

def scaledVisits (c : Increments ℤ) (a : ℤ) (N : ℕ) : ℝ :=
  visits c a N * Real.log (Real.log N) / N

def CriticalRate (c : Increments ℤ) : Prop :=
  let lo := limsup (fun N => (scaledVisits c 0 N : EReal)) atTop
  let hi := limsup (fun N => ⨆ a : ℤ, (scaledVisits c a N : EReal)) atTop
  0 < lo ∧ lo ≤ hi ∧ hi < ⊤

def period (p j : ℕ) : ℕ := p ^ (2 ^ (2 ^ (j+4) : ℕ) : ℕ)

def periodicWindow (v : Word) (P M : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n + P ≤ M → v (n+P) = v n

def mismatches (a b : Word) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n => a n ≠ b n).card

def Approximation (p : ℕ) (μ : WalkLaw) : Prop :=
  ∃ (W : ℕ → Finset Word) (η : ℕ → ℝ),
    (∀ j, period p j ∣ period p (j+1)) ∧
    (∀ j, (W j).card ≤ 2 ^ (2^j + 2*j^2 : ℕ) ∧
      ∀ w ∈ W j, Function.Periodic w (period p j)) ∧
    (∀ j, 0 ≤ η j) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ᵐ c ∂μ, ∀ᶠ j in atTop, ∀ D : ℤ → Bool,
      let v : Word := fun n => D (position c n)
      periodicWindow v (period p j) (Nat.sqrt (period p (j+1))) ∧
      ∃ w ∈ W j, (mismatches v w (period p j) : ℝ) ≤ η j * period p j

def CriticalPath (p : ℕ) (μ : WalkLaw) : Prop :=
  IsProbabilityMeasure μ ∧ Ergodic shift μ ∧
  (∀ᵐ c ∂μ, (∀ j, c j ∈ Set.Icc (-1) 1) ∧ CriticalRate c) ∧
  Approximation p μ

def claimCriticalPath : Prop := ∃ μ, CriticalPath 2 μ

def mean (v : ℕ → ℝ) (N : ℕ) : ℝ := (∑ n ∈ Finset.Icc 1 N, v n) / N

def complexMean (v : ℕ → ℂ) (N : ℕ) : ℂ := (∑ n ∈ Finset.Icc 1 N, v n) / N

def block (a : Word) (n l : ℕ) : Fin l → Bool := fun i => a (n+i.val)

def patternProb (ν : Law) {l : ℕ} (u : Fin l → Bool) : ℝ :=
  ν.real {z | block (forward z) 1 l = u}

def Generic (a : Word) (ν : Law) : Prop :=
  ∀ l : ℕ, ∀ u : Fin l → Bool,
    Tendsto (mean fun n => if block a n l = u then 1 else 0) atTop (𝓝 (patternProb ν u))

def correlation (a : Word) (z : Name) : ℕ → ℝ :=
  mean fun n => sign (a n) * sign (z n)

def Extremes (v : ℕ → ℝ) (b : ℝ) : Prop :=
  limsup v atTop = b ∧ liminf v atTop = -b

def phase (P : Polynomial ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.ofReal (P.eval (n : ℝ)))

def PolyCancellation (a : Word) : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ P : Polynomial ℝ,
    P.natDegree ≤ d → ‖complexMean (fun n => complexWord a n * phase P n) N‖ < ε

def tested (b : ℕ → ℂ) (z : Name) : ℕ → ℂ :=
  complexMean fun n => b n * (sign (z n) : ℂ)

def UniformMeanSquare (ν : Law) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ b : ℕ → ℂ, (∀ n, 1 ≤ n → ‖b n‖ ≤ 1) →
    (∫ z, ‖tested b z N‖ ^ 2 ∂ν) < ε

def CriticalWeight (ν : Law) : Prop :=
  IsProbabilityMeasure ν ∧ Ergodic shift ν ∧
  (∃ w : Word, Generic w ν ∧ (∀ᵐ z ∂ν, Extremes (correlation w z) 1)) ∧
  UniformMeanSquare ν ∧ (∀ w, Generic w ν → PolyCancellation w)

def claimCriticalWeight : Prop :=
  ∃ μ, CriticalPath 2 μ ∧ CriticalWeight (sceneryLaw μ)

def blockEntropy (ν : Law) (l : ℕ) : ℝ :=
  ∑ u : Fin l → Bool, Real.negMulLog (patternProb ν u)

def HasEntropy (ν : Law) (h : ℝ) : Prop :=
  Tendsto (fun l : ℕ => blockEntropy ν l / l) atTop (𝓝 h)

def entropyRange := Set.Icc (0 : ℝ) (Real.log 2)

theorem halfEntropy_exists {h : ℝ} (hh : h ∈ entropyRange) :
    ∃ x ∈ Set.Icc (0 : ℝ) 2⁻¹, Real.binEntropy x = h := by
  apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    Real.binEntropy_continuous.continuousOn
  simpa [entropyRange] using hh

open scoped Classical in
def halfEntropyInverse (h : ℝ) : ℝ :=
  if hh : h ∈ entropyRange then (halfEntropy_exists hh).choose else 0

def rho (h : ℝ) : ℝ := 1 - 2 * halfEntropyInverse h

def Stationary (ν : Law) : Prop := IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν

def GenericAt (a : Word) (σ : Law) (h : ℝ) : Prop :=
  Stationary σ ∧ Generic a σ ∧ HasEntropy σ h

def progression (q r : ℕ) (a : Word) (z : Name) : ℕ → ℝ :=
  mean fun n => if n % q = r % q then sign (a n) * sign (z n) else 0

def ExtremeWord (ν : Law) (h : ℝ) (a : Word) (σ : Law) : Prop :=
  GenericAt a σ h ∧ Ergodic shift σ ∧ PolyCancellation a ∧
  ∀ᵐ z ∂ν, Extremes (correlation a z) (rho h) ∧
    ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ, Extremes (progression q r a z) (rho h / q)

def GenericEntropy (ν : Law) : Prop :=
  (∀ᵐ z ∂ν, ∀ h ∈ entropyRange, ∀ (a : Word) (σ : Law), GenericAt a σ h →
    limsup (fun N => |correlation a z N|) atTop ≤ rho h) ∧
  ∀ h ∈ entropyRange, ∃ a σ, ExtremeWord ν h a σ

def claimGenericEntropy : Prop :=
  ∃ μ, CriticalPath 2 μ ∧ CriticalWeight (sceneryLaw μ) ∧ GenericEntropy (sceneryLaw μ)

universe u v

def Commuting {X : Type*} [MeasurableSpace X] {k : ℕ} (m : Measure X)
    (S : Fin k → X ≃ᵐ X) : Prop :=
  (∀ i, MeasurePreserving (S i) m m) ∧
  ∀ i j, Function.Commute (S i) (S j)

def BoundedInputs {X : Type*} [MeasurableSpace X] {k : ℕ} (m : Measure X)
    (f : Fin k → X → ℂ) : Prop :=
  ∀ i, Measurable (f i) ∧ ∃ C : ℝ, ∀ᵐ x ∂m, ‖f i x‖ ≤ C

def trajectory {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ) (x : X) (n : ℕ) : ℂ :=
  ∏ i, f i ((S i)^[n] x)

def BoundedWord (b : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ n, 1 ≤ n → ‖b n‖ ≤ C

def Good (ν : Law) (b : ℕ → ℂ) : Prop :=
  BoundedWord b ∧ ∀ᵐ z ∂ν, ∃ L : ℂ, Tendsto (tested b z) atTop (𝓝 L)

def dOne (a b : ℕ → ℂ) : ℝ :=
  limsup (mean fun n => ‖a n - b n‖) atTop

def dPower (p : ℝ) (a b : ℕ → ℂ) : ℝ :=
  limsup (fun N => (mean (fun n => ‖a n - b n‖ ^ p) N) ^ (1 / p)) atTop

def dSup (a b : ℕ → ℂ) : ℝ := ⨆ n : ℕ, ‖a (n+1) - b (n+1)‖

def PhaseSum (b : ℕ → ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (P : Fin m → Polynomial ℝ),
    ∀ n, 1 ≤ n → b n = ∑ i, c i * phase (P i) n

def TrajectoriesSatisfy (Q : (ℕ → ℂ) → Prop) : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (m : Measure X), IsProbabilityMeasure m →
    ∀ (k : ℕ) (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ),
      Commuting m S → BoundedInputs m f → ∀ᵐ x ∂m, Q (trajectory S f x)

def GoodClass (ν : Law) : Prop :=
  TrajectoriesSatisfy.{u} (Good ν) ∧
  (∀ P, Good ν (phase P)) ∧ (∀ b, PhaseSum b → Good ν b) ∧
  ∀ b, BoundedWord b → ∀ bs : ℕ → ℕ → ℂ, (∀ j, PhaseSum (bs j)) →
    Tendsto (fun j => dOne b (bs j)) atTop (𝓝 0) → Good ν b

def Separated (a : Word) (h : ℝ) (b : ℕ → ℂ) : Prop :=
  rho h ≤ dOne (complexWord a) b ∧ rho h ≤ dSup (complexWord a) b ∧
  ∀ p : ℝ, 1 ≤ p → rho h ≤ dPower p (complexWord a) b

def DistanceWord (ν : Law) (h : ℝ) (a : Word) (σ : Law) : Prop :=
  ExtremeWord ν h a σ ∧
  (∀ b, Good ν b → Separated a h b) ∧
  (∃ w : Word, Generic w (fair ℤ) ∧ Good ν (complexWord w) ∧
    dOne (complexWord a) (complexWord w) = rho h) ∧
  (∃ b : ℕ → ℝ,
    let c : ℕ → ℂ := fun n => b n
    Good ν c ∧ dSup (complexWord a) c = rho h ∧
      ∀ p : ℝ, 1 ≤ p → dPower p (complexWord a) c = rho h) ∧
  (h < Real.log 2 → TrajectoriesSatisfy.{u} (Separated a h)) ∧
  (∀ᵐ z ∂σ, Good ν (complexWord (forward z)))

def WeightDistance (ν : Law) : Prop :=
  GoodClass.{u} ν ∧ ∀ h ∈ entropyRange, ∃ a σ, DistanceWord.{u} ν h a σ

def claimWeightDistance : Prop :=
  ∃ μ, CriticalPath 2 μ ∧ CriticalWeight (sceneryLaw μ) ∧
    GenericEntropy (sceneryLaw μ) ∧ WeightDistance.{u} (sceneryLaw μ)

def PreservingAction {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (m : Measure X) (V : G → X → X) : Prop :=
  V 0 = id ∧ (∀ g h, V (g+h) = V g ∘ V h) ∧
  ∀ g, MeasurePreserving (V g) m m

def UnitInputs {X : Type*} [MeasurableSpace X] {k : ℕ} (m : Measure X)
    (f : Fin k → X → ℝ) : Prop :=
  ∀ i, Measurable (f i) ∧ ∀ᵐ x ∂m, |f i x| ≤ 1

def ThirdLog {G : Type*} [AddCommGroup G] (c : Increments G) : Prop :=
  Tendsto (fun N : ℕ => (visits c 0 N : ℝ) * Real.log (Real.log (Real.log N)) / N)
    atTop (𝓝 0)

def jumpAverage {G X : Type*} [AddCommGroup G] [MeasurableSpace X] {k : ℕ}
    (V : G → X → X) (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ)
    (q r : ℕ) (c : Increments G) (z : X) (D : G → Bool) : ℕ → ℝ :=
  mean fun n =>
    if n % q = r % q then
      sign (D (position c n)) * ∏ i, f i ((T i)^[n] (V (position c n) z))
    else 0

def JumpGroup : Prop :=
  ∀ (G : Type v) [AddCommGroup G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (μ : Measure (Increments G)),
    IsProbabilityMeasure μ → MeasurePreserving shift μ μ → (∀ᵐ c ∂μ, ThirdLog c) →
    ∀ (X : Type u) [MeasurableSpace X] (m : Measure X), IsProbabilityMeasure m →
      ∀ (V : G → X → X) (k : ℕ), 3 ≤ k →
        ∀ (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ),
          PreservingAction m V → Commuting m T → (∀ i g, Function.Commute (T i) (V g)) →
          UnitInputs m f → ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ,
          ∀ᵐ x ∂μ.prod (m.prod (fair G)),
            Tendsto (jumpAverage V T f q r x.1 x.2.1 x.2.2) atTop (𝓝 0)

abbrev Lattice (k : ℕ) := Fin k → ℤ
abbrev Field (k : ℕ) := Lattice k → Bool

def axis {k : ℕ} (i : Fin k) : Lattice k := fun j => if j = i then 1 else 0

def layer {k : ℕ} (t : Lattice k) : ℤ := ∑ i, t i

def colorOffset {k : ℕ} (t : Lattice k) : ℤ :=
  ∑ i, ((i.val : ℤ) + 1) * t i

def slot {k q : ℕ} (hk : 0 < k) (c : Fin q) (t : Lattice k) : Fin k :=
  let p := (((c.val : ℤ) + colorOffset t - 1) % (q : ℤ)).toNat
  if p < q / k * k then ⟨p % k, Nat.mod_lt _ hk⟩ else ⟨k-1, Nat.sub_lt hk Nat.one_pos⟩

def axialKey {k : ℕ} (a : Fin k) (t : Lattice k) : Fin k × Lattice k :=
  (a, Function.update t a 0)

def pairKey {k : ℕ} (q : ℕ) (a b : Fin k) (t : Lattice k) :
    Fin k × Fin k × Lattice k :=
  let i := min a b
  let j := max a b
  let r := t i % (q : ℤ)
  (i, j, Function.update (Function.update t i r) j (t i + t j - r))

abbrev Noise (k q : ℕ) :=
  (ℤ → Fin q) × (Fin k × Lattice k → Bool) × (Fin k × Fin k × Lattice k → Bool) ×
  (ℤ × ℤ → unitInterval) × (ℤ → Bool) × Field k

def selectionProb (h₀ : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (1 - h₀ / Real.log 2)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

def noiseLaw (k q : ℕ) (h₀ : ℝ) : Measure (Noise k q) :=
  (Measure.infinitePi (fun _ : ℤ => uniformOn (Set.univ : Set (Fin q)))).prod
    ((fair (Fin k × Lattice k)).prod
      ((fair (Fin k × Fin k × Lattice k)).prod
        ((Measure.infinitePi (fun _ : ℤ × ℤ => (volume : Measure unitInterval))).prod
          ((Measure.infinitePi (fun _ : ℤ =>
            bernoulliMeasure true false (selectionProb h₀))).prod (fair (Lattice k))))))

instance noise_probability (k q : ℕ) [NeZero q] (h₀ : ℝ) :
    IsProbabilityMeasure (noiseLaw k q h₀) := by
  unfold noiseLaw
  infer_instance

def mask {k q : ℕ} (ω : Noise k q) (a : Fin k) (t : Lattice k) : ℝ :=
  sign (ω.2.1 (axialKey a t)) *
    ∏ b ∈ Finset.univ.erase a, sign (ω.2.2.1 (pairKey q a b (t - axis a)))

def flatField {k q : ℕ} {X : Type*} (hk : 0 < k) (r : ℕ)
    (T : Lattice k → X → X) (f : Fin k → X → ℝ) (x : X × Noise k q) : Field k :=
  fun t =>
    let ω := x.2
    let a := slot hk (ω.1 (layer t)) t
    let g := f a (T ((r-1) • axis a) (T t x.1))
    let U := (ω.2.2.2.1 (layer t, colorOffset t) : ℝ)
    if ω.2.2.2.2.1 (layer t) then
      if U ≤ (1 + g)/2 then (if 0 < mask ω a t then true else false)
      else (if mask ω a t < 0 then true else false)
    else ω.2.2.2.2.2 t

def flatLaw {k : ℕ} {X : Type*} [MeasurableSpace X] (hk : 0 < k) (q r : ℕ)
    (h₀ : ℝ) (m : Measure X) (T : Lattice k → X → X) (f : Fin k → X → ℝ) :
    Measure (Field k) :=
  (m.prod (noiseLaw k q h₀)).map (flatField hk r T f)

def onePointLaw {k : ℕ} (hk : 0 < k) (q : ℕ) (h₀ : ℝ) : Measure (Field k) :=
  flatLaw hk q 1 h₀ (Measure.dirac ()) (fun _ => id) (fun _ _ => 1)

def corner {k : ℕ} (y : Field k) (u : Lattice k) (n : ℕ) : ℝ :=
  ∏ i : Fin k, sign (y (u + n • axis i))

def JumpCorners : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k) (q : ℕ), k ≤ q → ∀ r ∈ Finset.Icc 1 q,
    ∀ h₀ ∈ Set.Ico (0 : ℝ) (Real.log 2),
    ∀ (X : Type u) [MeasurableSpace X] (m : Measure X), IsProbabilityMeasure m →
      ∀ (T : Lattice k → X → X) (f : Fin k → X → ℝ),
        PreservingAction m T → UnitInputs m f →
        ∀ μ : Measure (Increments (Lattice k)), IsProbabilityMeasure μ →
          MeasurePreserving shift μ μ → (∀ᵐ c ∂μ, (∀ i, layer (c i) = 0) ∧ ThirdLog c) →
          ∀ᵐ x ∂μ.prod (flatLaw (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk) q r h₀ m T f),
            Tendsto (mean fun n => corner x.2 (position x.1 n) n) atTop (𝓝 0)

def claimJumpReturns : Prop := JumpGroup.{v,u} ∧ JumpCorners.{u}
end StationaryWords.Walks

namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology

open scoped Classical
universe u

def Light {G : Type*} (p : ℕ → G) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (((Finset.Icc 1 N) \ S).card : ℝ) / N ≤ δ ∧
      ∀ a : G, (((S.filter fun n => p n = a).card : ℝ) / N) *
        Real.log (Real.log (Real.log N)) ≤ η

def cap (s : ℕ) : ℕ := 2 ^ (2 ^ (s+1) : ℕ)

def Ordered (s : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ cap s) ∧
    ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1

def Covers (s : ℕ) (u : ℕ → ℝ) (J : ℝ) : Prop :=
  ∀ P : Finset (ℕ × ℕ), Ordered s P →
    (∑ p ∈ P, if (1:ℝ)/(2*s) < |u p.2 - u p.1| then (1:ℝ) else 0) ≤ J

def JumpControl {X : Type*} [MeasurableSpace X] (m : Measure X) (u : X → ℕ → ℝ) : Prop :=
  ∃ d : ℕ, ∀ᶠ s : ℕ in atTop, ∃ J : X → ℝ, Integrable J m ∧
    (∀ᵐ x ∂m, 0 ≤ J x ∧ Covers s (u x) (J x)) ∧ (∫ x, J x ∂m) ≤ (s:ℝ)^d

def GoelJumps : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (m : Measure X), IsProbabilityMeasure m →
    ∀ k : ℕ, 3 ≤ k → ∀ (T : Fin k → X → X) (f : Fin k → X → ℝ),
      (∀ i, MeasurePreserving (T i) m m) → (∀ i j, Function.Commute (T i) (T j)) →
      UnitInputs m f → JumpControl m (fun x => mean fun n => ∏ i, f i ((T i)^[n] x))
end StationaryWords.Walks.Jumps

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

abbrev Word := ℤ → Bool

def S : Word → Word := SymbolicDynamics.FullShift.shift 1

def sign (b : Bool) : ℝ := if b then 1 else -1

def productSign (p : Word × Word) : ℝ := sign (p.1 0) * sign (p.2 0)

def square : Word × Word → Word × Word := Prod.map S S

def corr (a z : Word) (n : ℕ) : ℝ :=
  birkhoffAverage ℝ square productSign (n+1) (S a, S z)

def Matches (a z : Word) : Prop :=
  MapClusterPt (1 : ℝ) atTop (corr a z) ∧ MapClusterPt (-1 : ℝ) atTop (corr a z)

abbrev Law := ProbabilityMeasure Word

def K (ν : Law) : Set Word := (ν : Measure Word).support

def exceptional (ν : Law) : Set Word := {a | a ∈ K ν ∧ ∀ᵐ z ∂(ν : Measure Word), Matches a z}

def Stationary (ν : Law) : Prop := MeasurePreserving S ν ν

def WeakMixing (ν : Law) : Prop :=
  Ergodic square ((ν : Measure Word).prod ν)

def Minimal (ν : Law) : Prop :=
  ∀ a ∈ K ν, K ν ⊆ closure (range fun n : ℕ => S^[n] a)

def UniqueInvariant (ν : Law) : Prop :=
  ∀ ρ : Law, Stationary ρ → (∀ᵐ x ∂(ρ : Measure Word), x ∈ K ν) → ρ = ν

def TransitiveSquare (ν : Law) : Prop :=
  ∀ U V : Set (Word × Word), IsOpen U → IsOpen V →
    (U ∩ (K ν ×ˢ K ν)).Nonempty → (V ∩ (K ν ×ˢ K ν)).Nonempty →
    ∀ M : ℕ, ∃ x ∈ U ∩ (K ν ×ˢ K ν), ∃ n ≥ M, square^[n] x ∈ V ∩ (K ν ×ˢ K ν)

def orbit {X : Type*} [MeasurableSpace X] (T : X → X) (x : X) (n : ℕ) :
    ProbabilityMeasure X := ⟨empiricalMeasure T (T x) n, inferInstance⟩

variable {Y : Type*} [MeasurableSpace Y]

def joint (R : Y → Y) : Word × Y → Word × Y := Prod.map S R

def Joining (ν : Law) (R : Y → Y) (μ : ProbabilityMeasure Y)
    (θ : ProbabilityMeasure (Word × Y)) : Prop :=
  MeasurePreserving (joint R) θ θ ∧ MeasurePreserving Prod.fst (θ : Measure (Word × Y)) (ν : Measure Word) ∧
    MeasurePreserving Prod.snd (θ : Measure (Word × Y)) (μ : Measure Y)

variable [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

def limits (R : Y → Y) (a : Word) (y : Y) : Set (ProbabilityMeasure (Word × Y)) :=
  {θ | MapClusterPt θ atTop (orbit (joint R) (a, y))}

def RealizesErgodic (ν : Law) (a : Word) (R : Y → Y) (μ : ProbabilityMeasure Y) : Prop :=
  ∀ᵐ y ∂(μ : Measure Y), {θ | Joining ν R μ θ ∧ Ergodic (joint R) θ} ⊆ limits R a y ∧
    limits R a y ⊆ {θ | Joining ν R μ θ}

def SupportErgodic : Prop :=
  ∀ ν : Law, Stationary ν → WeakMixing ν → Minimal ν → UniqueInvariant ν →
    (exceptional ν).Nonempty →
    closure (exceptional ν) = K ν ∧ IsGδ (exceptional ν) ∧
    (ν : Measure Word) (exceptional ν) = 0 ∧
    (∀ a ∈ exceptional ν, ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z]
      [MeasurableSpace Z] [BorelSpace Z] (R : Z ≃ₜ Z) (μ : ProbabilityMeasure Z),
        Ergodic R μ → RealizesErgodic ν a R μ) ∧ TransitiveSquare ν
end StationaryWords.Shift

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped unitInterval
open Polynomial

def pathValue (a z : Word) (N : ℕ) (t : I) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 ⌊(t : ℝ) * N⌋₊, sign (a (j : ℤ)) * sign (z (j : ℤ))

def PathLimit (a z : Word) (f : I → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformly (fun i => pathValue a z (φ i)) f atTop

def AllPaths (a z : Word) : Prop :=
  ∀ f : I → ℝ, PathLimit a z f ↔ f 0 = 0 ∧ LipschitzWith 1 f

def stamp (n N : ℕ) : I :=
  ⟨(min n N : ℕ) / (N : ℝ), by
    constructor
    · positivity
    · by_cases h : N = 0
      · simp [h]
      rw [div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast min_le_right n N⟩

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

def TimeLimit (R : Y → Y) (a : Word) (y : Y) (ρ : ProbabilityMeasure (I × Word × Y)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f : C(I × Word × Y, ℝ),
    Tendsto (fun i => (φ i : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (φ i),
      f (stamp j (φ i), S^[j] a, R^[j] y)) atTop (𝓝 (∫ x, f x ∂(ρ : Measure (I × Word × Y))))

def JoiningPath (ν : Law) (R : Y → Y) (μ : ProbabilityMeasure Y)
    (ρ : ProbabilityMeasure (I × Word × Y)) : Prop :=
  ∃ θ : I → ProbabilityMeasure (Word × Y), Measurable θ ∧
    (∀ t, Joining ν R μ (θ t)) ∧ ∀ f : C(I × Word × Y, ℝ),
    (∫ p, f p ∂(ρ : Measure (I × Word × Y))) =
      ∫ t : I, ∫ p, f (t,p) ∂(θ t : Measure (Word × Y))

def AllJoinings (ν : Law) (a : Word) : Prop :=
  ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (R : Z ≃ₜ Z) (μ : ProbabilityMeasure Z), Ergodic R μ →
      ∀ᵐ y ∂(μ : Measure Z), limits R a y = {θ | Joining ν R μ θ}

def AllTimeLimits (ν : Law) (a : Word) : Prop :=
  (∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (R : Z ≃ₜ Z) (μ : ProbabilityMeasure Z), Ergodic R μ →
      ∀ᵐ y ∂(μ : Measure Z), ∀ ρ, TimeLimit R a y ρ ↔ JoiningPath ν R μ ρ) ∧
    ∀ᵐ z ∂(ν : Measure Word), AllPaths a z

def UniversalSet (ν : Law) (w : Word) : Prop :=
  ∃ E : Set Word, w ∈ E ∧ E ⊆ exceptional ν ∧ closure E = K ν ∧
    IsGδ E ∧ (ν : Measure Word) E = 0 ∧ ∀ a ∈ E, AllJoinings ν a ∧ AllTimeLimits ν a

def AtomicSpectrum (ν : Law) (ε : ℝ) : Prop :=
  ∃ ρ : ProbabilityMeasure Circle, (∃ D : Set Circle, D.Countable ∧
    ∀ᵐ t ∂(ρ : Measure Circle), t ∈ D) ∧
    (ρ : Measure Circle).real {(-1 : Circle)} > 1 - ε ∧
    ∀ j : ℤ, (∫ t : Circle, (t : ℂ) ^ j ∂(ρ : Measure Circle)) =
      ∫ x : Word, (sign (x 0) : ℂ) * (sign (x j) : ℂ) ∂(ν : Measure Word)

def CancelsL1 (a : Word) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (R : Z ≃ᵐ Z), MeasurePreserving R μ μ →
    ∀ g : Z → ℂ, Integrable g μ → ∀ᵐ y ∂μ,
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, (sign (a n) : ℂ) * g (R^[n] y)) atTop (𝓝 0)

def Atomic : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ ν : Law, Stationary ν ∧ Minimal ν ∧
    UniqueInvariant ν ∧ AtomicSpectrum ν ε ∧ ∃ a ∈ K ν, CancelsL1 a
end StationaryWords.Shift

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

abbrev Residues := ℕ → ℕ
abbrev Base := Residues × ℕ
abbrev State := Base × Word

def period (j : ℕ) : ℕ := 2 ^ (2 ^ ((j+1) * 2^(j+4)) : ℕ)

def coherent (s : Residues) : Prop :=
  s 0 = 0 ∧ ∀ j : ℕ, 1 ≤ j → s j < period j ∧ s (j+1) % period j = s j

def Odometer (σ : Measure Residues) : Prop :=
  IsProbabilityMeasure σ ∧ (∀ᵐ s ∂σ, coherent s) ∧
  ∀ j : ℕ, 1 ≤ j → ∀ t < period j, σ {s | s j = t} = (period j : ℝ≥0∞)⁻¹

def rotate (s : Residues) : Residues := fun j =>
  if j = 0 then 0 else (s j + 1) % period j

def back (s : Residues) : Residues := fun j =>
  if j = 0 then 0 else (s j + period j - 1) % period j

structure Schedule where
  r : ℕ → ℕ
  l : ℕ → ℕ

def Interleaved (b : Schedule) : Prop :=
  ∀ i, 1 ≤ b.r i ∧ b.r i + 1 < b.l i ∧ b.l i < b.r (i+1) ∧
    Nat.log 2 (period (b.r i + 1)) ≤ 2 ^ b.l i

def extra (s : Residues) (r : ℕ) : Prop :=
  s r = period r - 1 ∧ s (r+1) < period (r+1) / 2

def height (b : Schedule) (s : Residues) : ℕ :=
  if ∃ i, extra s (b.r i) then 2 else 1

def up (b : Schedule) (x : Base) : Base :=
  if x.2 + 1 < height b x.1 then (x.1, x.2+1) else (rotate x.1, 0)

def down (b : Schedule) (x : Base) : Base :=
  if x.2 = 0 then (back x.1, height b (back x.1) - 1) else (x.1, x.2-1)

abbrev Waves := ℕ → ℕ → ℕ

def increment (g : Waves) (j t : ℕ) : ℤ :=
  (g j ((t+1) % period j) : ℤ) - g j (t % period j)

def usable (g : Waves) (j start stop : ℕ) : ℕ :=
  ((Finset.Ico start stop).filter fun t =>
    ∀ r ∈ Finset.Ico 1 j, increment g r t = 0).card

def Ramps (g : Waves) : Prop :=
  ∀ j, 1 ≤ j → ∀ t < period j, g j t =
    if t < period j / 2 then 2 ^ (j-1) - usable g j 0 t
    else min (2 ^ (j-1)) (usable g j (period j / 2) t)

def jump (g : Waves) (s : Residues) : ℤ :=
  ∑' j : ℕ, if j = 0 then 0 else increment g j (s j)

def clock (b : Schedule) (g : Waves) (x : Base) : ℤ :=
  if x.2 + 1 = height b x.1 then jump g x.1 else 0

def T (b : Schedule) (g : Waves) (p : State) : State :=
  (up b p.1, fun j => p.2 (j + clock b g p.1))

def Tback (b : Schedule) (g : Waves) (p : State) : State :=
  (down b p.1, fun j => p.2 (j - clock b g (down b p.1)))

def law (b : Schedule) (σ : Measure Residues) : Measure State :=
  let raw := (σ.prod Measure.count).restrict {x : Base | x.2 < height b x.1}
  ((raw Set.univ)⁻¹ • raw).prod (Walks.fair ℤ)

def Model (σ : Measure Residues) (b : Schedule) (g : Waves) : Prop :=
  Odometer σ ∧ Interleaved b ∧ Ramps g

def Construction : Prop :=
  (∃ σ b g, Model σ b g) ∧ ∀ σ b g, Model σ b g →
    let μ := law b σ
    IsProbabilityMeasure μ ∧ MeasurePreserving (T b g) μ μ ∧
    MeasurePreserving (Tback b g) μ μ ∧
    (∀ᵐ p ∂μ, Tback b g (T b g p) = p ∧ T b g (Tback b g p) = p) ∧
    Ergodic (Prod.map (T b g) (T b g)) (μ.prod μ)

def Tracking : Prop :=
  ∀ σ b g, Model σ b g → ∀ (d : ℕ) (F : State → Fin d), Measurable F →
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ A : Set State, (∀ᵐ p ∂law b σ, p ∈ A) →
    ∀ᶠ i in atTop, let j := b.l i
    ∃ D : Finset State, (↑D : Set State) ⊆ A ∧ D.card ≤ 2 ^ (4 * 2 ^ j) ∧
      ∃ E : Set State, MeasurableSet E ∧ 1 - δ ≤ (law b σ).real E ∧
        ∀ x ∈ E, ∃ z ∈ D, ∀ L M : ℕ, period j ^ 2 ≤ L → 2*L ≤ M → M ^ 2 ≤ period (j+1) →
          (((Finset.Icc L M).filter fun n =>
            F ((T b g)^[n] x) ≠ F ((T b g)^[n] z)).card : ℝ) ≤ δ * (M-L+1 : ℕ)

def flip (p : State) : State := (p.1, fun j => !(p.2 j))

def OddSign (μ : Measure State) (F : State → Bool) : Prop :=
  Measurable F ∧ ∀ᵐ p ∂μ, F (flip p) = !(F p)

def name (b : Schedule) (g : Waves) (F : State → Bool) (x : State) : Word :=
  fun j => if 0 ≤ j then F ((T b g)^[j.toNat] x) else F ((Tback b g)^[(-j).toNat] x)

def UniformGeneric (a : Word) (ν : Law) : Prop :=
  ∀ l : ℕ, ∀ u : Fin l → Bool, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N in atTop, ∀ h : ℤ, |Walks.mean (fun n =>
      if (fun i : Fin l => a (h+n+i.val)) = u then 1 else 0) N -
        Walks.patternProb ν u| < ε

def PolyMean (a : Word) (h : ℤ) (P : Polynomial ℝ) (N : ℕ) : ℂ :=
  Walks.complexMean (fun n => (sign (a (h+n)) : ℂ) * Walks.phase P n) N

def UniformPoly (A : Set Word) : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    ∀ a ∈ A, ∀ h : ℤ, ∀ P : Polynomial ℝ, P.natDegree ≤ d → ‖PolyMean a h P N‖ < ε

def TypicalProducts (μ : Measure State) (U : State → State) (F : State → Bool) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (η : Measure Y) [IsProbabilityMeasure η]
    (k : ℕ) (R : Fin k → Y ≃ᵐ Y) (f : Fin k → Y → ℂ),
    (∀ i, MeasurePreserving (R i) η η) →
    (∀ i j, Function.Commute (R i) (R j)) →
    (∀ i, Measurable (f i) ∧ ∃ C, ∀ y, ‖f i y‖ ≤ C) →
    ∀ᵐ p ∂μ.prod η, Tendsto (Walks.complexMean fun n =>
      (sign (F (U^[n] p.1)) : ℂ) * ∏ i, f i ((R i)^[n] p.2)) atTop (𝓝 0)

def OddTests : Prop :=
  ∀ σ b g, Model σ b g → ∀ F, OddSign (law b σ) F →
    TypicalProducts (law b σ) (T b g) F ∧
    ∃ ν : Law, (ν : Measure Word) = (law b σ).map (name b g F) ∧
      Stationary ν ∧ WeakMixing ν ∧ Walks.HasEntropy ν 0 ∧
      (∀ a, Walks.Generic a ν → Walks.PolyCancellation a) ∧
      (∀ a, UniformGeneric a ν → UniformPoly {a}) ∧ (UniqueInvariant ν → UniformPoly (K ν))

def MatchConstruction (extraConclusion : Law → Word → Prop) : Prop :=
  ∀ σ b g, Model σ b g → ∀ F₀, OddSign (law b σ) F₀ → ∀ ε : ℝ, 0 < ε →
    ∃ F, OddSign (law b σ) F ∧ (law b σ).real {p | F p ≠ F₀ p} < ε ∧
    ∃ ν : Law, (ν : Measure Word) = (law b σ).map (name b g F) ∧
      Stationary ν ∧ Minimal ν ∧ UniqueInvariant ν ∧
      ∃ w ∈ exceptional ν, UniformGeneric w ν ∧ UniformPoly {w} ∧ extraConclusion ν w

def SupportMatch : Prop := MatchConstruction (fun _ _ => True)
def SupportAll : Prop := MatchConstruction (fun ν w => ∃ E : Set Word, w ∈ E ∧
  E ⊆ exceptional ν ∧ closure E = K ν ∧ IsGδ E ∧ (ν : Measure Word) E = 0 ∧
  ∀ a ∈ E, AllJoinings ν a)
def TimeLimits : Prop := MatchConstruction UniversalSet
end StationaryWords.Shift

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

def observation (z : Word) : ℝ := sign (z 0)

def selfAverage (a z : Word) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, observation (S^[n] a) * observation (S^[n] z)

def AllPointsFailure : Prop :=
  ∃ ν : Law, Stationary ν ∧ Minimal ν ∧ UniqueInvariant ν ∧ WeakMixing ν ∧
    Walks.HasEntropy ν 0 ∧ UniformPoly (K ν) ∧
    Continuous observation ∧ TransitiveSquare ν ∧
    ∃ E : Set Word, E.Nonempty ∧ E ⊆ K ν ∧ closure E = K ν ∧ IsGδ E ∧
      (ν : Measure Word) E = 0 ∧
      ∀ a ∈ E, ∀ᵐ z ∂(ν : Measure Word), z ∈ K ν ∧
        ¬ ∃ c : ℝ, Tendsto (selfAverage a z) atTop (𝓝 c)
end StationaryWords.Shift

namespace StationaryWords.Words
open Filter MeasureTheory
open scoped Topology ENNReal

universe u v

abbrev Seq := ℤ → ℂ
abbrev Disk (R : ℝ) := ↥(Metric.closedBall (0 : ℂ) R)
abbrev Word (R : ℝ) := ℤ → Disk R
abbrev Vertex (k m : ℕ) := Fin k → Fin m
abbrev Grid (k m : ℕ) (R : ℝ) := Vertex k m → Word R

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}

def shift {A : Type*} (t : ℤ) (z : ℤ → A) : ℤ → A := fun n => z (t + n)

def together {A I : Type*} (t : ℤ) (z : I → ℤ → A) : I → ℤ → A :=
  fun i => shift t (z i)

def raw (z : Word R) : Seq := fun n => (z n : ℂ)

def avg (x : Seq) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, x n) / N

def ravg (x : ℤ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, x n) / N

def Converges (x : Seq) : Prop := ∃ c, Tendsto (avg x) atTop (𝓝 c)

def power (T : Y ≃ᵐ Y) : ℤ → Y → Y
  | .ofNat n => (T : Y → Y)^[n]
  | .negSucc n => (T.symm : Y → Y)^[n+1]

structure System (k : ℕ) (Y : Type u) [MeasurableSpace Y] where
  μ : Measure Y
  prob : IsProbabilityMeasure μ
  T : Fin k → Y ≃ᵐ Y
  preserves : ∀ i, MeasurePreserving (T i) μ μ
  commutes : ∀ i j, Function.Commute (T i) (T j)
  g : Fin k → Y → ℂ
  meas : ∀ i, Measurable (g i)
  bounded : ∀ i, ∃ C : ℝ, ∀ y, ‖g i y‖ ≤ C

def System.product (X : System k Y) (y : Y) : Seq :=
  fun n => ∏ i, X.g i (power (X.T i) n y)

structure Model (k : ℕ) (R : ℝ) (Y : Type u) [MeasurableSpace Y] extends System k Y where
  inside : ∀ y n, toSystem.product y n ∈ Metric.closedBall (0 : ℂ) R

def Model.word (X : Model k R Y) (y : Y) : Word R :=
  fun n => ⟨X.product y n, X.inside y n⟩

def Model.imageLaw (X : Model k R Y) (B : Set Y) : Measure (Word R) :=
  (X.μ.restrict B).map X.word

def Stationary {Z : Type*} [MeasurableSpace Z] (S : Z → Z) (ν : Measure Z) : Prop :=
  IsProbabilityMeasure ν ∧ MeasurePreserving S ν ν

def WeakLimit {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (μ : ℕ → Measure Z) (ν : Measure Z) : Prop :=
  IsFiniteMeasure ν ∧ ∀ f : C(Z, ℂ),
    Tendsto (fun j => ∫ z, f z ∂μ j) atTop (𝓝 (∫ z, f z ∂ν))

def testSeq {A : Type*} [TopologicalSpace A] (f : C(ℤ → A, ℂ)) (z : ℤ → A) : Seq :=
  fun n => f (shift n z)

def Generic {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (ν : Measure (ℤ → A)) (z : ℤ → A) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ f : C(ℤ → A, ℂ),
    Tendsto (avg (testSeq f z)) atTop (𝓝 (∫ w, f w ∂ν))

def HasEmpiricalLimit (z : Word R) : Prop := ∃ ν, Generic ν z

def Model.genericOn (X : Model k R Y) (B : Set Y) (γ : Measure (Word R)) : Prop :=
  ∀ᵐ y ∂X.μ.restrict B, Generic γ (X.word y)

def orbitLaw (ρ : Measure (Word R)) (b : ℝ≥0∞) (d : ℤ) (N : ℕ) : Measure (Word R) :=
  (b * N)⁻¹ • ∑ n ∈ Finset.Icc 1 N, ρ.map (shift (d * n))

def IntegratedAlong (X : Model k R Y) (B : Set Y) (d : ℤ)
    (N : ℕ → ℕ) (γ : Measure (Word R)) : Prop :=
  MeasurableSet B ∧ 0 < X.μ B ∧ Tendsto N atTop atTop ∧
    WeakLimit (fun j => orbitLaw (X.imageLaw B) (X.μ B) d (N j)) γ

def Integrated (X : Model k R Y) (B : Set Y) (γ : Measure (Word R)) : Prop :=
  ∃ N, IntegratedAlong X B 1 N γ

def claimIntegratedLimits : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y), MeasurableSet B → 0 < X.μ B →
    (∃ γ, Integrated X B γ) ∧
    (∀ N γ, IntegratedAlong X B 1 N γ → Stationary (shift 1) γ ∧
      ∃ (j : ℕ → ℕ) (γ' : Measure (Word R)), StrictMono j ∧ IntegratedAlong X B 1 (N ∘ j) γ ∧
        IntegratedAlong X B (-1) (N ∘ j) γ' ∧ Stationary (shift 1) γ')

def evenCorner (ω : Fin k → Bool) : Bool :=
  decide ((∑ i, (ω i).toNat) % 2 = 0)

def Compatible (z : Grid k m R) : Prop :=
  ∀ (a : Fin k → (Bool ↪ Fin m)) (n : ℤ),
    (∏ ω : Fin k → Bool with evenCorner ω, raw (z (fun i => a i (ω i))) n) =
    (∏ ω : Fin k → Bool with ¬ evenCorner ω, raw (z (fun i => a i (ω i))) n)

def Repeated {I A : Type*} (z : I → A) : Prop := ∃ i j, i ≠ j ∧ z i = z j

def Coupling (γ : Measure (Word R)) (κ : Measure (Grid k m R)) : Prop :=
  Stationary (together 1) κ ∧
    (∀ i, κ.map (fun z => z i) = γ) ∧ ∀ᵐ z ∂κ, Compatible z

def ForcesRepeat (k m : ℕ) (γ : Measure (Word R)) : Prop :=
  ∀ κ : Measure (Grid k m R), Coupling γ κ → ∀ᵐ z ∂κ, Repeated z

def ImageBounds (X : Model k R Y) (B : Set Y) (γ : Measure (Word R))
    (r K : ℕ) : Prop :=
  (∀ C, MeasurableSet C → X.imageLaw B C ^ r ≤ (K : ℝ≥0∞) * X.μ B * γ C) ∧
  ((Ergodic (shift 1) γ ∨ X.genericOn B γ) →
    ∀ C, MeasurableSet C → X.imageLaw B C ^ (r - 1) ≤ (K : ℝ≥0∞) * γ C)

def claimIntlaw : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)), 1 ≤ k → 2 ≤ m →
    Integrated X B γ → ForcesRepeat k m γ →
    let r := m ^ k
    ImageBounds X B γ r (k * r * (r - 1)) ∧
    X.imageLaw B ≪ γ ∧
    (∀ᵐ y ∂X.μ.restrict B, HasEmpiricalLimit (X.word y) ∧ Converges (X.product y)) ∧
    (Ergodic (shift 1) γ → X.genericOn B γ)

def Enumerated {Z : Type*} [MeasurableSpace Z] (M : ℕ) (L : Y → Set Z) : Prop :=
  ∃ (D : Fin M → Set Y) (e : ∀ j, D j → Z),
    (∀ j, MeasurableSet (D j) ∧ Measurable (e j)) ∧
    ∀ y z, z ∈ L y ↔ ∃ (j : Fin M) (h : y ∈ D j), e j ⟨y, h⟩ = z

def Fibers (X : Model k R Y) (B : Set Y) (r : ℕ)
    (L : Fin k → ℕ → Y → Set (Word R)) : Prop :=
  (∀ i M, 1 ≤ M → Enumerated M (L i M) ∧
    ∀ y, (L i M y).Finite ∧ (L i M y).ncard ≤ M ∧
      L i M (X.T i y) = shift 1 '' L i M y) ∧
  (∀ᵐ y ∂X.μ.restrict B, ∃ i M, 1 ≤ M ∧ X.word y ∈ L i M y) ∧
  (∀ M : ℕ, 1 ≤ M →
    X.μ.real {y | y ∈ B ∧ ∀ i, X.word y ∉ L i M y} ≤
      ((r.choose 2 : ℝ) / M) ^ ((1 : ℝ) / (↑(r - 1) : ℝ)))

def ReturnDensity (X : Model k R Y) (B : Set Y) (i : Fin k) (y : Y) : Prop :=
  let visits : Set ℤ := {h | power (X.T i) h y ∈ B ∧
    X.word (power (X.T i) h y) = shift h (X.word y)}
  ∃ p : ℝ, 0 < p ∧ Tendsto (ravg (visits.indicator fun _ => 1)) atTop (𝓝 p)

def claimGridfibers : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)), 1 ≤ k → 2 ≤ m →
    Integrated X B γ → ForcesRepeat k m γ →
    let r := m ^ k
    (∃ L, Fibers X B r L) ∧
    (∀ᵐ y ∂X.μ.restrict B, ∃ i, ReturnDensity X B i y) ∧
    ImageBounds X B γ r (r.choose 2)

def claimDistinctGrids : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)), 1 ≤ k → 2 ≤ m → Integrated X B γ →
    (∀ᵐ y ∂X.μ.restrict B, ¬ Converges (X.product y)) →
    (∃ κ : Measure (Grid k m R), Coupling γ κ ∧ 0 < κ {z | Function.Injective z}) ∧
    (∃ (κ : Measure (Grid k m R)) (C : ℝ≥0∞), C < ⊤ ∧ Stationary (together 1) κ ∧
      (∀ᵐ z ∂κ, Compatible z ∧ Function.Injective z) ∧
      ∀ i, κ.map (fun z => z i) ≤ C • γ)

def M (f : C(Word R, ℂ)) (z : Word R) := avg (testSeq f z)

def osc (f : C(Word R, ℂ)) (z : Word R) : ℝ :=
  ⨅ L : ℕ, ⨆ N : Set.Ici L, ⨆ N' : Set.Ici L, ‖M f z N - M f z N'‖

def Oscillates (X : Model k R Y) (B : Set Y) (f : C(Word R, ℂ)) (δ : ℝ) : Prop :=
  0 < δ ∧ 0 < X.μ {y | y ∈ B ∧ δ < osc f (X.word y)}

def PivotWitnesses (κ : Measure (Grid k m R)) (f : C(Word R, ℂ)) (δ : ℝ)
    (G : Set (Word R)) (A : Set (Grid k m R)) : Prop :=
  ∃ (z : ℕ → Grid k m R) (t : Vertex k m → ℕ → ℤ) (w : Vertex k m → Grid k m R),
    (∀ j, z j ∈ κ.support ∩ A) ∧
    (∀ i, Tendsto (fun j => together (t i j) (z j)) atTop (𝓝 (w i)) ∧
      δ < osc f (w i i) ∧ ∀ h, h ≠ i → w i h ∈ G) ∧
    ∀ i h, i ≠ h → Tendsto (fun j => |t i j - t h j|) atTop atTop

def claimPivots : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ γ' : Measure (Word R)) (N : ℕ → ℕ) (f : C(Word R, ℂ)) (δ : ℝ),
    1 ≤ k → IntegratedAlong X B 1 N γ → IntegratedAlong X B (-1) N γ' →
    Oscillates X B f δ → ∀ m, 2 ≤ m →
    ∃ κ : Measure (Grid k m R), Coupling γ κ ∧
      ∀ G H, MeasurableSet G → MeasurableSet H → G ∈ ae γ → H ∈ ae γ' →
      ∀ A ∈ ae κ, PivotWitnesses κ f δ (G ∪ H) A

def ApproxRelation (f : C(Word R, ℂ)) (ε : ℝ) (z : Grid k m R) : Prop :=
  ∃ c : Vertex k m → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧ (∃ i, ‖c i‖ = 1) ∧
    ∀ n : ℤ, ‖∑ i, c i * f (shift n (z i))‖ ≤ ε

def claimGridrank : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)), 1 ≤ k → Integrated X B γ →
    (∀ f : C(Word R, ℂ),
      (∀ ε : ℝ, 0 < ε → ∃ m, 2 ≤ m ∧ ∀ κ : Measure (Grid k m R),
        Coupling γ κ → ∀ᵐ z ∂κ, ApproxRelation f ε z) →
        ∀ᵐ y ∂X.μ.restrict B, Converges (testSeq f (X.word y))) ∧
    ((∃ m, 2 ≤ m ∧ ∀ κ : Measure (Grid k m R),
      Coupling γ κ → ∀ᵐ z ∂κ, ¬ LinearIndependent ℂ (fun i => raw (z i))) →
      ∀ᵐ y ∂X.μ.restrict B, Converges (X.product y))

def HasDifferenceMatrix (f : C(Word R, ℂ)) (L : ℕ) (δ η : ℝ) (z : Grid k m R) : Prop :=
  ∃ (t : Vertex k m → ℤ) (N N' : Vertex k m → ℕ),
    let D : Matrix (Vertex k m) (Vertex k m) ℂ := fun i h =>
      M f (shift (t i) (z h)) (N i) - M f (shift (t i) (z h)) (N' i)
    (∀ i, L < N i ∧ L < N' i ∧ δ < ‖D i i‖) ∧ (∀ i h, i ≠ h → ‖D i h‖ < η) ∧
      (((m ^ k - 1 : ℕ) : ℝ) * η < δ → IsUnit D.det)

def claimDifferenceMatrices : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)) (f : C(Word R, ℂ)) (δ η : ℝ) (L : ℕ),
    1 ≤ k → 2 ≤ m → Integrated X B γ → Oscillates X B f δ → 0 < η →
      ∃ κ : Measure (Grid k m R), Coupling γ κ ∧ 0 < κ {z | HasDifferenceMatrix f L δ η z}

def faceSize (k m : ℕ) := (m - 1) * m ^ (k - 1)

abbrev Face (k m : ℕ) (R : ℝ) := Fin (faceSize k m) → Word R

def ListsFaces (a : Vertex k m → Fin k → Fin (faceSize k m) → Vertex k m) : Prop :=
  ∀ i ℓ, StrictMono (fun j => toLex (a i ℓ j)) ∧
    Set.range (a i ℓ) = {v | v ℓ ≠ i ℓ}

def MultiplierWW (k m : ℕ) (R : ℝ) (P : Set Seq) : Prop :=
  IsCompact P ∧ shift 1 '' P = P ∧
  ∀ η : Measure (Face k m R), Stationary (together 1) η →
    ∀ g : C(Face k m R, ℂ), ∀ᵐ x ∂η, ∀ c ∈ P,
      Converges (fun n => c n * g (together n x))

def BlockError (L : ℕ) (ε : ℝ) (x y : Seq) : Prop :=
  ∀ t : ℤ, ravg (fun n => ‖x (t + n) - y (t + n)‖) L ≤ ε

def FaceApprox (f : C(Word R, ℂ)) (ε : ℝ) (L J : ℕ)
    (a : Vertex k m → Fin k → Fin (faceSize k m) → Vertex k m)
    (P : Set Seq) (F : Set C(Face k m R, ℂ)) (z : Grid k m R) : Prop :=
  ∃ (i : Vertex k m) (c : Fin k → Fin J → P) (g : Fin k → Fin J → F),
    BlockError L ε (testSeq f (z i)) fun n =>
      ∑ ℓ, ∑ j, (c ℓ j).val n * (g ℓ j).val (together n (fun h => z (a i ℓ h)))

def FaceCriterion (k : ℕ) (γ : Measure (Word R)) (f : C(Word R, ℂ)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
  ∃ m L J : ℕ, 2 ≤ m ∧ 1 ≤ L ∧ 1 ≤ J ∧
  ∃ (a : Vertex k m → Fin k → Fin (faceSize k m) → Vertex k m)
    (P : Set Seq) (F : Set C(Face k m R, ℂ)),
    ListsFaces a ∧ MultiplierWW k m R P ∧ 0 ∈ P ∧ IsCompact F ∧
    ∀ κ : Measure (Grid k m R), Coupling γ κ → ∀ᵐ z ∂κ, FaceApprox f ε L J a P F z

def coord (R : ℝ) : C(Word R, ℂ) :=
  ⟨fun z => raw z 0, continuous_subtypeVal.comp (continuous_apply 0)⟩

def claimGridmultipliers : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)), 1 ≤ k → Integrated X B γ →
    (∀ f : C(Word R, ℂ), FaceCriterion k γ f →
      ∀ᵐ y ∂X.μ.restrict B, Converges (testSeq f (X.word y))) ∧
    (FaceCriterion k γ (coord R) → ∀ᵐ y ∂X.μ.restrict B, Converges (X.product y))

open scoped Manifold ContDiff

def BasicNil (s : ℕ) (c : Seq) : Prop :=
  ∃ (d : ℕ) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G),
    T2Space G ∧ SecondCountableTopology G ∧
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G ∧
    Subgroup.upperCentralSeries G s = ⊤ ∧
    ∃ Γ : Subgroup G, DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ) ∧
      ∃ (g x : G) (F : C(G ⧸ Γ, ℂ)), ∀ n : ℤ, c n = F ↑(g ^ n * x)

def Nilsequence (c : Seq) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ ∀ ε : ℝ, 0 < ε →
    ∃ b, BasicNil s b ∧ ∀ n, ‖c n - b n‖ < ε

def ModulatedPair (P : Set Seq) (L : ℕ) (ε : ℝ) (z : Grid k m R) : Prop :=
  ∃ i v, i ≠ v ∧ ∃ c ∈ P, BlockError L ε (raw (z i)) (fun n => c n * raw (z v) n)

def claimModulatedpairs : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)), 1 ≤ k → Integrated X B γ →
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      ∃ m L : ℕ, 2 ≤ m ∧ 1 ≤ L ∧ ∃ P : Set Seq, IsCompact P ∧ shift 1 '' P = P ∧
        (∀ c ∈ P, Nilsequence c ∧ ∀ n, ‖c n‖ = 1) ∧
        ∀ κ : Measure (Grid k m R), Coupling γ κ → ∀ᵐ z ∂κ, ModulatedPair P L ε z) →
    ∀ᵐ y ∂X.μ.restrict B, HasEmpiricalLimit (X.word y)

abbrev Signs := ℤ → Bool

def sign (b : Bool) : ℂ := if b then 1 else -1

def signs (z : Signs) : Seq := fun n => sign (z n)

@[simp] theorem norm_sign (b : Bool) : ‖sign b‖ = 1 := by
  cases b <;> simp [sign]

def signEmbedding (hR : 1 ≤ R) (z : Signs) : Word R :=
  fun n => ⟨sign (z n), by simpa [Metric.mem_closedBall] using hR⟩

def WeakMixing {Z : Type*} [MeasurableSpace Z] (S : Z → Z) (ν : Measure Z) : Prop :=
  Ergodic (Prod.map S S) (ν.prod ν)

def MixingSignLaw (ν : Measure Signs) : Prop :=
  Stationary (shift 1) ν ∧ WeakMixing (shift 1) ν ∧ ∀ a, ν ≠ Measure.dirac a

def signMean (ν : Measure Signs) : ℂ := ∫ z, signs z 0 ∂ν

def meanDistance (a b : Seq) : ℕ → ℝ := ravg (fun n => ‖a n - b n‖)

def lowerDistance (a b : Seq) : ℝ := liminf (meanDistance a b) atTop

def upperDistance (a b : Seq) : ℝ := limsup (meanDistance a b) atTop

def gap (b : Seq) (E : Set Signs) : ℝ≥0∞ :=
  ⨅ a : E, ENNReal.ofReal (upperDistance b (signs a))

def matching (ν : Measure Signs) : Set Signs :=
  {a | Generic ν a ∧ 0 < ν {z | lowerDistance (signs a) (signs z) = 0}}

def ParityDiagonal (k : ℕ) (ν : Measure Signs) : Prop :=
  ∀ κ : Measure (Vertex k 2 → Signs), Stationary (together 1) κ →
    (∀ i, κ.map (fun z => z i) = ν) →
    (∀ᵐ z ∂κ, ∀ n, (∏ i, signs (z i) n) = 1) → ∀ᵐ z ∂κ, Repeated z

def WeakLpDensity {Z : Type*} [MeasurableSpace Z] (ρ ν : Measure Z) (p : ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ, 0 < t →
    ENNReal.ofReal t ^ p * ν {z | ENNReal.ofReal t < ρ.rnDeriv ν z} ≤ C

def claimCubeexclusion : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (ν : Measure Signs) (X : Model k R Y), 1 ≤ k → Stationary (shift 1) ν →
    ParityDiagonal k ν →
    let γ := ν.map (signEmbedding hR)
    let B := {y | Generic γ (X.word y)}
    let ρ := X.imageLaw B
    let r := 2 ^ k
    (∀ C, MeasurableSet C → ρ C ^ (r - 1) ≤ ((k * r * (r - 1) : ℕ) : ℝ≥0∞) * γ C) ∧
    (∀ C, MeasurableSet C → ρ C ^ (r - 1) ≤ (r.choose 2 : ℝ≥0∞) * γ C) ∧
    ρ ≪ γ ∧ (2 ≤ k → WeakLpDensity ρ γ (((r : ℝ) - 1) / ((r : ℝ) - 2))) ∧
    (WeakMixing (shift 1) ν → (∀ a, ν ≠ Measure.dirac a) →
      ∀ᵐ y ∂X.μ, 0 < gap (X.product y) (matching ν))
end StationaryWords.Words

namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m : ℕ} {R : ℝ}

def simultaneous (T : Fin k → Y ≃ᵐ Y) (A : Set Y) (n : ℕ) : Set Y :=
  A ∩ ⋂ i, (T i)^[n] ⁻¹' A

def Recurrence : Prop :=
  ∀ (Z : Type u) [MeasurableSpace Z] (μ : Measure Z), IsProbabilityMeasure μ →
    ∀ (k : ℕ), 1 ≤ k → ∀ (T : Fin k → Z ≃ᵐ Z),
    (∀ i, MeasurePreserving (T i) μ μ) → (∀ i j, Function.Commute (T i) (T j)) →
    ∀ A : Set Z, MeasurableSet A → 0 < μ A → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop, c ≤ (∑ n ∈ Finset.Icc 1 N, μ.real (simultaneous T A n)) / N
end StationaryWords.Words.Grids

namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}

def IndicatorBirkhoff : Prop :=
  ∀ (Z : Type u) [MeasurableSpace Z] (ν : Measure Z), SigmaFinite ν →
    ∀ T : Z → Z, MeasurePreserving T ν ν → ∀ A : Set Z,
      MeasurableSet A → ν A ≠ ⊤ → ∀ᵐ z ∂ν, ∃ p : ℝ,
        Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
          A.indicator (fun _ => (1:ℝ)) (T^[n] z)) / N) atTop (𝓝 p)
end StationaryWords.Words.Grids

namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
open scoped Manifold ContDiff

def NilWW : Prop :=
  ∀ {k m : ℕ} {R : ℝ} (η : Measure (Face k m R)), Stationary (together 1) η →
    ∀ g : C(Face k m R, ℂ), ∀ᵐ x ∂η, ∀ c : Seq, Nilsequence c →
      Converges (fun n => c n * g (together n x))
end StationaryWords.Words.Grids

namespace StationaryWords.Clocks
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal BoundedContinuousFunction

universe u

structure Clock where
  X : Type
  space : MeasurableSpace X
  standard : letI := space
             StandardBorelSpace X
  μ : @Measure X space
  prob : letI := space
         IsProbabilityMeasure μ
  U : ℤ → X → X
  zero : ∀ x, U 0 x = x
  add : ∀ n m x, U (n + m) x = U n (U m x)
  preserves : letI := space
              ∀ n, MeasurePreserving (U n) μ μ
  c : X → ℤ
  measurable : letI := space
               Measurable c

attribute [instance] Clock.space Clock.standard Clock.prob

def Clock.site (C : Clock) (t : ℤ) (x : C.X) : ℤ :=
  match t with
  | .ofNat n => ∑ j ∈ Finset.range n, C.c (C.U j x)
  | .negSucc n => -(∑ j ∈ Finset.range (n + 1), C.c (C.U (-((j : ℤ) + 1)) x))

def Clock.Returns (C : Clock) (x : C.X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ C.site n x = 0

def Clock.FiniteVisits (C : Clock) (x : C.X) : Prop :=
  ∀ a : ℤ, {n : ℕ | C.site n x = a}.Finite

def claimClockparts : Prop :=
  ∀ C : Clock, ∃ E : Set C.X, MeasurableSet E ∧
    (∀ n : ℤ, C.U n ⁻¹' E =ᵐ[C.μ] E) ∧
    (∀ᵐ x ∂C.μ.restrict E, C.Returns x) ∧ (∀ᵐ x ∂C.μ.restrict Eᶜ, C.FiniteVisits x)
end StationaryWords.Clocks

namespace StationaryWords.Returns
open MeasureTheory Filter Set
open scoped Topology Classical

variable {r s : ℕ}

def mean (z : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, z n) / (N : ℂ)

def Converges (z : ℕ → ℂ) : Prop := ∃ l : ℂ, Tendsto z atTop (𝓝 l)

def tailValues (z : ℕ → ℂ) (L : ℕ) : Set ℂ := z '' Ici L

def tailDiameter (z : ℕ → ℂ) : ℝ :=
  ⨅ L : ℕ, Metric.diam (tailValues z L)

def proportion (p : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter p).card : ℝ) / N

def upperFreq (p : ℕ → Prop) : ℝ := limsup (proportion p) atTop

def lowerFreq (p : ℕ → Prop) : ℝ := liminf (proportion p) atTop

def HasFrequency (p : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (proportion p) atTop (𝓝 d)

def disk : Set ℂ := {z | ‖z‖ ≤ 1}

def signs : Set ℂ := {1, -1}

def phases : Set ℂ := {z | ‖z‖ = 1}

def DiskValued {X : Type} (f : X → ℂ) : Prop := ∀ x, ‖f x‖ ≤ 1

structure ProbabilitySpace where
  Ω : Type
  [meas : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  [nonempty : Nonempty Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]

attribute [instance] ProbabilitySpace.meas ProbabilitySpace.standard
  ProbabilitySpace.nonempty ProbabilitySpace.prob

structure Base extends ProbabilitySpace where
  S : Ω ≃ᵐ Ω
  preserves : MeasurePreserving S μ μ

def step {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) : X → X :=
  let e : Equiv.Perm X := T.toEquiv
  fun x => (e ^ n) x

abbrev Family (s : ℕ) := Fin s → Setoid ℤ

structure Partitions (s : ℕ) (B : Base) where
  part : B.Ω → Family s
  comparisons : ∀ (j : Fin s) (m n : ℤ), MeasurableSet {b | (part b j).r m n}
  shift : ∀ (b : B.Ω) (j : Fin s) (m n : ℤ),
    (part (B.S b) j).r m n ↔ (part b j).r (m+1) (n+1)

def classAt (R : Setoid ℤ) (n : ℤ) : Quotient R := Quotient.mk R n

def classVisits (R : Setoid ℤ) (c : Quotient R) (n : ℕ) : Prop := classAt R n = c

def classFreq (R : Setoid ℤ) (c : Quotient R) : ℝ := upperFreq (classVisits R c)

def HasClassFrequencies (F : Family s) : Prop :=
  ∀ j (c : Quotient (F j)), HasFrequency (classVisits (F j) c) (classFreq (F j) c)

def marked (R : Setoid ℤ) (t : ℤ) : Prop := classFreq R (classAt R t) = 0

def zeroSlots (F : Family s) (t : ℤ) : Finset (Fin s) :=
  Finset.univ.filter fun j => marked (F j) t

abbrev Assignment (F : Family s) (K : Set ℂ) := (j : Fin s) → Quotient (F j) → K

abbrev Prescription (F : Family s) (K : Set ℂ) :=
  (j : Fin s) → {c : Quotient (F j) // 0 < classFreq (F j) c} → K

variable {F : Family s} {K : Set ℂ}

def restrictPositive (a : Assignment F K) : Prescription F K := fun j c => a j c.val

def AgreePositive (a a' : Assignment F K) : Prop :=
  restrictPositive a = restrictPositive a'

def reading (a : Assignment F K) (n : ℤ) : ℂ :=
  ∏ j : Fin s, (a j (classAt (F j) n) : ℂ)

def averages (w : ℕ → ℂ) (a : Assignment F K) : ℕ → ℂ :=
  mean fun n => w n * reading a n

def diameters (F : Family s) (K : Set ℂ) (w : ℕ → ℂ) : Set ℝ :=
  range fun a : Assignment F K => tailDiameter (averages w a)

def prefixDifferences (F : Family s) (K : Set ℂ) (w : ℕ → ℂ) (N : ℕ) : Set ℝ :=
  {d | ∃ a a' : Assignment F K, AgreePositive a a' ∧ d = ‖averages w a N - averages w a' N‖}

def prefixDiameter (F : Family s) (K : Set ℂ) (w : ℕ → ℂ) (N : ℕ) : ℝ :=
  sSup (prefixDifferences F K w N)

def projections (w : ℕ → ℂ) (p : Prescription F K) (ζ : ℂ) (N : ℕ) : Set ℝ :=
  {y | ∃ a : Assignment F K, restrictPositive a = p ∧ y = (ζ * averages w a N).re}

def projectionMax (w : ℕ → ℂ) (p : Prescription F K) (ζ : ℂ) (N : ℕ) : ℝ :=
  sSup (projections w p ζ N)

def AssignmentLimitAt (F : Family s) (K : Set ℂ) (w : ℕ → ℂ) : Prop :=
  HasClassFrequencies F ∧
  (∀ N, IsGreatest (prefixDifferences F K w N) (prefixDiameter F K w N)) ∧
  (∃ d, IsGreatest (diameters F K w) d ∧ Tendsto (prefixDiameter F K w) atTop (𝓝 d)) ∧
  ∀ p : Prescription F K, ∃ a : Assignment F K, restrictPositive a = p ∧
    ∀ ζ ∈ phases, (∀ N, IsGreatest (projections w p ζ N) (projectionMax w p ζ N)) ∧
      Tendsto (projectionMax w p ζ) atTop
        (𝓝 (limsup (fun N => (ζ * averages w a N).re) atTop))

def claimAssignmentLimit : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ (B : Base) (P : Partitions s B) (K : Set ℂ),
    K.Nonempty → IsCompact K → K ⊆ disk →
    ∀ w : B.Ω → ℂ, Measurable w → DiskValued w →
    ∀ᵐ b ∂B.μ, AssignmentLimitAt (P.part b) K (fun n => w (step B.S n b))

abbrev Table (s : ℕ) := Finset (Fin s) → ℝ

def IsTable (d : Table s) : Prop := (∀ A, 0 ≤ d A) ∧ ∑ A, d A = 1

def tableAt (F : Family s) : Table s := fun A => upperFreq fun n => zeroSlots F n = A

def HasTable (F : Family s) (d : Table s) : Prop :=
  HasClassFrequencies F ∧ ∀ A, HasFrequency (fun n => zeroSlots F n = A) (d A)

def markedMass (d : Table s) : ℝ := ∑ A ∈ Finset.univ.erase ∅, d A

def signPolynomial (d : Table s) (v : Fin s → Bool) : ℝ :=
  ∑ A, d A * ∏ j ∈ A, (if v j then (1 : ℝ) else -1)

def signBound (d : Table s) : ℝ :=
  1 - Finset.univ.inf' Finset.univ_nonempty (signPolynomial d)

def massBound (s : ℕ) (d : ℝ) : ℝ := (2 : ℝ)^s / (2^s - 1) * d

def signSup (F : Family s) : ℝ := sSup (diameters F signs (fun _ => 1))

def SharpForTable (d : Table s) : Prop :=
  ∃ (B : Base) (P : Partitions s B),
    ∀ᵐ b ∂B.μ, HasTable (P.part b) d ∧ signSup (P.part b) = signBound d

def claimSharpAssignments : Prop :=
  ∀ (s : ℕ), 0 < s →
    (∀ (B : Base) (P : Partitions s B), ∀ᵐ b ∂B.μ,
      let F := P.part b
      let d := tableAt F
      HasTable F d ∧ IsTable d ∧ massBound s (markedMass d) ≤ signBound d ∧
        signBound d ≤ signSup F) ∧
    (∀ d : Table s, IsTable d → SharpForTable d) ∧
    (∀ q ∈ Icc (0 : ℝ) 1, ∃ d : Table s, IsTable d ∧ markedMass d = q ∧
      signBound d = massBound s q ∧ SharpForTable d)

def claimSignFormula : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ (F : Family s), HasClassFrequencies F → ∀ N : ℕ, 0 < N →
    let w : ℕ → ℂ := fun _ => 1
    let plus : Assignment F signs := fun _ _ => ⟨1, by simp [signs]⟩
    IsLeast {y : ℝ | ∃ a : Assignment F signs, AgreePositive a plus ∧ y = (averages w a N).re}
      (1 - prefixDiameter F signs w N)

def phasePolynomial (d : Table s) (v : Fin s → phases) : ℂ :=
  ∑ A, (d A : ℂ) * ∏ j ∈ A, (v j : ℂ)

def diskBound (d : Table s) : ℝ := Metric.diam (range (phasePolynomial d))

def claimDiskBound : Prop :=
  ∀ (s : ℕ), 0 < s →
    (∀ (B : Base) (P : Partitions s B), ∀ᵐ b ∂B.μ,
      let F := P.part b
      HasTable F (tableAt F) ∧
        diskBound (tableAt F) ≤ sSup (diameters F disk (fun _ => 1))) ∧
    (∀ d : Table s, IsTable d → ∃ (B : Base) (P : Partitions s B),
      ∀ᵐ b ∂B.μ, HasTable (P.part b) d ∧
        sSup (diameters (P.part b) disk (fun _ => 1)) = diskBound d)

def BoundedReading {X : Type} [MeasurableSpace X] (f : X → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

def UnitReading {X : Type} [MeasurableSpace X] (f : X → ℂ) : Prop :=
  Measurable f ∧ DiskValued f

def Commuting {X I : Type} [MeasurableSpace X] (T : I → X ≃ᵐ X) : Prop :=
  ∀ i j, Function.Commute (T i) (T j)

def weight {X : Type} [MeasurableSpace X] (T : Fin r → X ≃ᵐ X)
    (f : Fin r → X → ℂ) (x : X) (n : ℤ) : ℂ :=
  ∏ i, f i (step (T i) n x)

def ConvergencePrinciple (r : ℕ) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Fin r → X ≃ᵐ X) (f : Fin r → X → ℂ),
    (∀ i, MeasurePreserving (T i) μ μ) → Commuting T → (∀ i, BoundedReading (f i)) →
    ∀ᵐ x ∂μ, Converges (mean fun n => weight T f x n)

def Available (r : ℕ) : Prop := r = 1 ∨ r = 2 ∨ ConvergencePrinciple r

structure System (r s : ℕ) (B : Base) where
  X : ProbabilitySpace
  T : Fin r ⊕ Fin s → X.Ω ≃ᵐ X.Ω
  preserves : ∀ i, MeasurePreserving (T i) X.μ X.μ
  commute : Commuting T
  π : X.Ω → B.Ω
  factor : MeasurePreserving π X.μ B.μ
  intertwine : ∀ i, ∀ᵐ x ∂X.μ, π (T i x) = B.S (π x)

variable {B : Base}

def first (Y : System r s B) (i : Fin r) := Y.T (.inl i)

def extra (Y : System r s B) (j : Fin s) := Y.T (.inr j)

def productAverages (Y : System r s B) (f : Fin r → Y.X.Ω → ℂ)
    (g : Fin s → Y.X.Ω → ℂ) (x : Y.X.Ω) : ℕ → ℂ :=
  mean fun n => weight (first Y) f x n * weight (extra Y) g x n

def badEvent (P : Partitions s B) : Set B.Ω :=
  {b | ∃ j, marked (P.part b j) 0}

def badProbability (P : Partitions s B) : B.Ω → ℝ :=
  condExp (MeasurableSpace.invariants B.S) B.μ ((badEvent P).indicator (fun _ => (1 : ℝ)))

def claimPositiveClasses : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Available r →
    ∀ (B : Base) (Y : System r s B) (P : Partitions s B)
      (f : Fin r → Y.X.Ω → ℂ), (∀ i, UnitReading (f i)) →
    ∀ᵐ x ∂Y.X.μ, ∀ a : Assignment (P.part (Y.π x)) disk,
      let z := averages (fun n => weight (first Y) f x n) a
      tailDiameter z ≤ 2 * badProbability P (Y.π x) ∧
        (B.μ (badEvent P) = 0 → Converges z)

structure Clocks (s : ℕ) (B : Base) where
  G : Fin s → Type
  [group : ∀ j, Group (G j)]
  [countable : ∀ j, Countable (G j)]
  site : ∀ j, B.Ω → ℤ → G j
  measurable : ∀ j n g, MeasurableSet {b | site j b n = g}
  zero : ∀ j b, site j b 0 = 1
  cocycle : ∀ j b n t, site j b (n+t) = site j b n * site j (step B.S n b) t

attribute [instance] Clocks.group Clocks.countable

def Consistent (Y : System r s B) (C : Clocks s B) (g : Fin s → Y.X.Ω → ℂ) : Prop :=
  ∀ᵐ x ∂Y.X.μ, ∀ j m n, C.site j (Y.π x) m = C.site j (Y.π x) n →
    g j (step (extra Y j) m x) = g j (step (extra Y j) n x)

def claimPositiveReturns : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Available r →
    ∀ (B : Base) (Y : System r s B) (C : Clocks s B)
      (f : Fin r → Y.X.Ω → ℂ) (g : Fin s → Y.X.Ω → ℂ),
    (∀ i, BoundedReading (f i)) → (∀ j, BoundedReading (g j)) → Consistent Y C g →
    (∀ᵐ b ∂B.μ, ∀ j, 0 < upperFreq (fun n => C.site j b n = 1)) →
    ∀ᵐ x ∂Y.X.μ, Converges (productAverages Y f g x)
end StationaryWords.Returns

namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal

variable {s : ℕ} {B : Base}

def BaseBirkhoff : Prop :=
  ∀ (B : Base) (D : Set B.Ω), MeasurableSet D →
    ∀ᵐ b ∂B.μ, HasFrequency (fun n => B.S^[n] b ∈ D)
      (condExp (MeasurableSpace.invariants B.S) B.μ (D.indicator (fun _ => (1:ℝ))) b)
end StationaryWords.Returns.Classes

namespace StationaryWords.Fields
open Set MeasureTheory Filter Topology

theorem cornergram : claimCornergram := by sorry

theorem crosslaw : claimCrosslaw := by sorry

theorem missedpaths : claimMissedpaths := by sorry

theorem subexponential_lists : claimSubexponentialLists := by sorry

theorem polynomial_tests : claimPolynomialTests := by sorry

theorem movingcorner : claimMovingcorner := by sorry

theorem movingmean : claimMovingmean := by sorry

theorem moving_even : claimEvenBlocks := by sorry

theorem localreturns : claimLocalreturns := by sorry

end StationaryWords.Fields

namespace StationaryWords.Fields.Planes
open Set MeasureTheory Filter Topology

theorem stationary_moves (hb : Words.Grids.IndicatorBirkhoff.{0}) :
    claimStationarymoves := by sorry

end StationaryWords.Fields.Planes

namespace StationaryWords.Walks
open Set MeasureTheory Filter Topology
universe u v

theorem critical_path : claimCriticalPath := by sorry

theorem critical_weight : claimCriticalWeight := by sorry

theorem generic_entropy : claimGenericEntropy := by sorry

theorem weight_distance (hj : Jumps.GoelJumps.{u}) (hj₀ : Jumps.GoelJumps.{0}) :
    claimWeightDistance.{u} := by sorry

end StationaryWords.Walks

namespace StationaryWords.Walks.Jumps
open Set MeasureTheory Filter Topology
universe u v

theorem jump_returns (hj : GoelJumps.{max v u}) (hj' : GoelJumps.{u}) :
    claimJumpReturns.{u,v} := by sorry

end StationaryWords.Walks.Jumps

namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open StationaryWords.Walks.Jumps

theorem construction : Construction := by sorry

theorem tracking : Tracking := by sorry

theorem odd_tests (hj : GoelJumps.{0}) : OddTests := by sorry

theorem support_match : SupportMatch := by sorry

theorem support_ergodic : SupportErgodic := by sorry

theorem support_all : SupportAll := by sorry

theorem time_limits : TimeLimits := by sorry

theorem atomic : Atomic := by sorry

theorem all_points_failure : AllPointsFailure := by sorry

theorem all_points_and_paths :
    ∃ ν : Law, Stationary ν ∧ Minimal ν ∧ UniqueInvariant ν ∧ WeakMixing ν ∧
      Walks.HasEntropy ν 0 ∧ UniformPoly (K ν) ∧
      Continuous observation ∧ TransitiveSquare ν ∧
      ∃ E : Set Word, E.Nonempty ∧ E ⊆ K ν ∧ closure E = K ν ∧ IsGδ E ∧
        (ν : Measure Word) E = 0 ∧
        ∀ a ∈ E, AllJoinings ν a ∧ AllTimeLimits ν a ∧
          ∀ᵐ z ∂(ν : Measure Word), z ∈ K ν ∧ Matches a z ∧
            ¬ ∃ c : ℝ, Tendsto (selfAverage a z) atTop (𝓝 c) := by sorry

end StationaryWords.Shift

namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
universe u v

theorem intlaw (hfk : Recurrence.{u}) : claimIntlaw.{u} := by sorry

theorem gridfibers (hfk : Recurrence.{u}) (hb : IndicatorBirkhoff.{u}) :
    claimGridfibers.{u} := by sorry

theorem pivots (hfk : Recurrence.{u}) : claimPivots.{u} := by sorry

theorem gridrank (hfk : Recurrence.{u}) : claimGridrank.{u} := by sorry

theorem gridmultipliers (hfk : Recurrence.{u}) :
    claimGridmultipliers.{u} := by sorry

theorem modulatedpairs (hfk : Recurrence.{u}) (hww : NilWW) :
    claimModulatedpairs.{u} := by sorry

theorem cubeexclusion (hfk : Recurrence.{u}) (hbirk : IndicatorBirkhoff.{u}) :
    claimCubeexclusion.{u} := by sorry

end StationaryWords.Words.Grids

namespace StationaryWords.Clocks
open Set MeasureTheory Filter Topology

theorem clockparts : claimClockparts := by sorry

end StationaryWords.Clocks

namespace StationaryWords.Returns.Classes
open Set MeasureTheory Filter Topology

theorem positive_returns (hb : Words.Grids.IndicatorBirkhoff.{0}) (hB : BaseBirkhoff)
    (h1 : ConvergencePrinciple 1) (h2 : ConvergencePrinciple 2) :
    claimPositiveReturns := by sorry

theorem positive_classes (hb : Words.Grids.IndicatorBirkhoff.{0}) (hB : BaseBirkhoff)
    (h1 : ConvergencePrinciple 1) (h2 : ConvergencePrinciple 2) :
    claimPositiveClasses := by sorry

end StationaryWords.Returns.Classes
