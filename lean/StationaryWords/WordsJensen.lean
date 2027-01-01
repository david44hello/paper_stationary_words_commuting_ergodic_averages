-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
public import StationaryWords.Aligned

noncomputable section
namespace StationaryWords.Words.Grids
open MeasureTheory Filter Finset
open scoped BigOperators Classical

universe u
variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}

section Average
variable {I : Type} [Fintype I]

private lemma pow_expect_le [Nonempty I] (m : ℕ) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (𝔼 i, f i) ^ m ≤ 𝔼 i, (f i) ^ m := by
  have hsum : ∑ _i : I, (Fintype.card I : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have h := (convexOn_pow (𝕜 := ℝ) m).map_sum_le (p := f)
    (fun _ _ => by positivity) hsum (fun i _ => hf i)
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, smul_eq_mul, ← mul_sum] using h

private lemma avg_indicator {μ : Measure Y} [IsFiniteMeasure μ]
    (A : I → Set Y) (ha : ∀ i, MeasurableSet (A i)) :
    Integrable (fun y => 𝔼 i, (A i).indicator (fun _ => (1 : ℝ)) y) μ ∧
    (∫ y, 𝔼 i, (A i).indicator (fun _ => (1 : ℝ)) y ∂μ) = 𝔼 i, μ.real (A i) := by
  have hint (i : I) : Integrable ((A i).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (ha i)
  simp only [Fintype.expect_eq_sum_div_card]
  refine ⟨(integrable_finsetSum _ (fun i _ => hint i)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => hint i)]
  exact congrArg (· / (Fintype.card I : ℝ))
    (sum_congr rfl fun i _ => integral_indicator_one (ha i))

private def allHits (A : I → Set Y) (w : Fin m → I) : Set Y :=
  {y | ∀ j, y ∈ A (w j)}

omit [MeasurableSpace Y] in
/-- For fixed y, expanding the mth power sums over ordered tuples with replacement. -/
private lemma indicator_pow (A : I → Set Y) (y : Y) (m : ℕ) :
    (𝔼 i, (A i).indicator (fun _ => (1 : ℝ)) y) ^ m =
      𝔼 w : Fin m → I, (allHits A w).indicator (fun _ => (1 : ℝ)) y := by
  let f (i : I) := (A i).indicator (fun _ => (1 : ℝ)) y
  have he (w : Fin m → I) :
      (allHits A w).indicator (fun _ => (1 : ℝ)) y = ∏ j, f (w j) := by
    by_cases hy : y ∈ allHits A w
    · rw [Set.indicator_of_mem hy]
      exact (prod_eq_one fun j _ => Set.indicator_of_mem (hy j) _).symm
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨j, hj⟩ := not_forall.mp hy
      exact (prod_eq_zero (mem_univ j) (Set.indicator_of_notMem hj _)).symm
  have hsum := Fintype.sum_pow f m
  simp only [Fintype.expect_eq_sum_div_card, div_pow, he, Fintype.card_pi_const, Nat.cast_pow]
  exact congrArg (· / (Fintype.card I : ℝ) ^ m) hsum

/-- Shift invariance gives the mean of a single choice. Integral Jensen then
bounds the probability that all m independent choices succeed. -/
private lemma axis_lower {μ : Measure Y} [IsProbabilityMeasure μ] [Nonempty I]
    {B : Set Y} (hb : MeasurableSet B) (T : I → Y → Y)
    (ht : ∀ i, MeasurePreserving (T i) μ μ) (m : ℕ) :
    (μ.real B) ^ m ≤ 𝔼 w : Fin m → I, μ.real (allHits (fun i => T i ⁻¹' B) w) := by
  let A (i : I) := T i ⁻¹' B
  let f (y : Y) := 𝔼 i, (A i).indicator (fun _ => (1 : ℝ)) y
  have ha (i : I) : MeasurableSet (A i) := (ht i).measurable hb
  have hA (w : Fin m → I) : MeasurableSet (allHits A w) := by
    simp only [allHits, Set.ofPred_forall, Set.ofPred_mem_eq]
    exact MeasurableSet.iInter fun j => ha (w j)
  have hm (i : I) : μ.real (A i) = μ.real B :=
    (ht i).measureReal_preimage hb.nullMeasurableSet
  obtain ⟨hf, hmean⟩ := avg_indicator (μ := μ) A ha
  have he : (∫ y, f y ∂μ) = μ.real B := by
    simpa only [hm, Fintype.expect_const] using hmean
  have hpos (y : Y) : 0 ≤ f y :=
    expect_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hpow : (fun y => (f y) ^ m) =
      fun y => 𝔼 w : Fin m → I, (allHits A w).indicator (fun _ => (1 : ℝ)) y :=
    funext fun y => indicator_pow A y m
  have hi := avg_indicator (μ := μ) _ hA
  rw [← hpow] at hi
  calc
    _ = (∫ y, f y ∂μ) ^ m := by rw [he]
    _ ≤ ∫ y, (f y) ^ m ∂μ :=
      (convexOn_pow (𝕜 := ℝ) m).map_integral_le (continuous_id.pow m).continuousOn
        isClosed_Ici (Eventually.of_forall hpos) hf hi.1
    _ = _ := hi.2

end Average

/-- Exchange the fresh row with the old one. The exchange is its own inverse,
so a uniform draw followed by a uniform row replacement is still uniform. -/
private lemma resample [NeZero H] (a : Fin k) (F : Draw k m H → ℝ) :
    (𝔼 v : Draw k m H, 𝔼 w : Fin m → Fin H, F (Function.update v a w)) =
      𝔼 v, F v := by
  let swap (p : Draw k m H × (Fin m → Fin H)) := (Function.update p.1 a p.2, p.1 a)
  have hinv : Function.Involutive swap := by
    rintro ⟨v, w⟩
    simp [swap]
  let e : Equiv.Perm (Draw k m H × (Fin m → Fin H)) := ⟨swap, swap, hinv, hinv⟩
  calc
    _ = 𝔼 p : Draw k m H × (Fin m → Fin H), F (swap p).1 :=
      (expect_product univ univ (fun p => F (swap p).1)).symm
    _ = 𝔼 p : Draw k m H × (Fin m → Fin H), F p.1 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      simp only [Fintype.expect_const]

/-- Only rows indexed by s contribute a displacement. -/
private def active (s : Finset (Fin k)) (v : Draw k m H) : Choices k m :=
  fun a j => if a ∈ s then draw v a j else 0

private lemma position_insert {s : Finset (Fin k)} {a : Fin k} (ha : a ∉ s)
    (v : Draw k m H) (w : Fin m → Fin H) (i : Vertex k m) :
    position (active (insert a s) (Function.update v a w)) i =
      position (active s v) i + Pi.single a ((w (i a)).val : ℤ) := by
  funext b
  by_cases hb : b = a
  · subst b
    simp [position, active, ha, draw]
  · simp [position, active, hb, draw, Function.update_of_ne, Pi.single_eq_of_ne]

private lemma position_update {s : Finset (Fin k)} {a : Fin k} (ha : a ∉ s)
    (v : Draw k m H) (i : Vertex k m) (j : Fin m) :
    position (active s v) (Function.update i a j) = position (active s v) i := by
  funext b
  by_cases hb : b = a
  · subst b
    simp [position, active, ha]
  · simp [position, active, Function.update_of_ne hb]

variable {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y} {B : Set Y}

/-- Applying each fresh shift to the old event tests precisely the enlarged grid.
Changing the inactive slot of a vertex does not change its old position. -/
private lemma insert_event (h : Acts X V) {s : Finset (Fin k)} {a : Fin k} (ha : a ∉ s)
    (B : Set Y) (v : Draw k m H) (w : Fin m → Fin H) :
    event V B (active (insert a s) (Function.update v a w)) =
      allHits (fun t : Fin H => V (Pi.single a (t.val : ℤ)) ⁻¹' event V B (active s v)) w := by
  ext y
  change (∀ i, V (position (active (insert a s) (Function.update v a w)) i) y ∈ B) ↔
    ∀ j, ∀ i, V (position (active s v) i) (V (Pi.single a ((w j).val : ℤ)) y) ∈ B
  simp only [position_insert ha, h.2.2.1, Function.comp_apply]
  constructor
  · intro hy j i
    simpa only [position_update ha, Function.update_self] using hy (Function.update i a j)
  · exact fun hy i => hy (i a) i

private lemma grid_measurable (h : Acts X V) (hb : MeasurableSet B) (t : Choices k m) :
    MeasurableSet (event V B t) := by
  simp only [event, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (h.1 (position t i)).measurable hb

private lemma step_lower [NeZero H] (h : Acts X V) (hb : MeasurableSet B)
    {s : Finset (Fin k)} {a : Fin k} (ha : a ∉ s) :
    (𝔼 v : Draw k m H, X.μ.real (event V B (active s v))) ^ m ≤
      𝔼 v : Draw k m H, X.μ.real (event V B (active (insert a s) v)) := by
  have : IsProbabilityMeasure X.μ := X.prob
  let T (t : Fin H) := V (Pi.single a (t.val : ℤ))
  let F (v : Draw k m H) := X.μ.real (event V B (active (insert a s) v))
  calc
    _ ≤ 𝔼 v : Draw k m H, (X.μ.real (event V B (active s v))) ^ m :=
      pow_expect_le m _ (fun _ => measureReal_nonneg)
    _ ≤ 𝔼 v : Draw k m H, 𝔼 w : Fin m → Fin H, F (Function.update v a w) := by
      refine expect_le_expect fun v _ => ?_
      simp only [F, insert_event h ha]
      exact axis_lower (μ := X.μ) (grid_measurable h hb (active s v)) T (fun t => h.1 _) m
    _ = _ := resample a F

private lemma active_lower [NeZero m] [NeZero H] (h : Acts X V) (hb : MeasurableSet B)
    (s : Finset (Fin k)) :
    (X.μ.real B) ^ (m ^ s.card) ≤
      𝔼 v : Draw k m H, X.μ.real (event V B (active s v)) := by
  induction s using Finset.induction_on with
  | empty =>
    have he (v : Draw k m H) : event V B (active ∅ v) = B := by
      have hp (i : Vertex k m) : position (active ∅ v) i = 0 := by
        funext b
        simp [position, active]
      ext y
      simp [event, hp, h.2.1]
    simp only [he, card_empty, pow_zero, pow_one, Fintype.expect_const, le_refl]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih m).trans (step_lower h hb ha)

/-- Section 6, counting the independent choices. The probability of a successful
draw is bounded below by the single-site probability raised to the vertex count. -/
public theorem draw_lower {Y : Type*} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y} (h : Acts X V)
    {B : Set Y} (hb : MeasurableSet B) (hm : 2 ≤ m) (hh : 1 ≤ H) :
    (X.μ.real B)^(m^k) ≤
      (∑ v : Draw k m H, X.μ.real (event V B (draw v))) / Fintype.card (Draw k m H) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero H := ⟨by omega⟩
  have he (v : Draw k m H) : active univ v = draw v := by
    funext a j
    simp [active]
  simpa only [he, card_univ, Fintype.card_fin, Fintype.expect_eq_sum_div_card] using
    (active_lower (m := m) (H := H) h hb univ)

end StationaryWords.Words.Grids
