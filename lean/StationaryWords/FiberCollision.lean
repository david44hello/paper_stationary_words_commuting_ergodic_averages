-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FiberPairs

noncomputable section
namespace StationaryWords.Words.Grids
open MeasureTheory Finset
open scoped BigOperators Classical

universe u
variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}

section Counting
variable {Z : Type}

/-- Multiplicity of a label among the entries that pass the return test. -/
private def mass (P : Fin H → Prop) (f : Fin H → Z) (z : Z) : ℝ :=
  ∑ s, if P s ∧ f s = z then 1 else 0

private def pairs (P Q : Fin H → Prop) (f g : Fin H → Z) : ℝ :=
  ∑ s, ∑ t, if P s ∧ Q t ∧ f s = g t then 1 else 0

private lemma pairs_eq (P Q : Fin H → Prop) (f g : Fin H → Z)
    (S : Finset Z) (hf : ∀ s, f s ∈ S) :
    pairs P Q f g = ∑ z ∈ S, mass P f z * mass Q g z := by
  simp only [pairs, mass, sum_mul_sum]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single_of_mem (f s) (hf s)]
  · by_cases hp : P s <;> by_cases hq : Q t <;> simp [hp, hq, eq_comm]
  · intro z _ hz
    simp [Ne.symm hz]

/-- Only labels in the two finite images are needed, even when Z is uncountable. -/
private lemma pairs_le (P Q : Fin H → Prop) (f g : Fin H → Z) :
    pairs P Q f g + pairs P Q f g ≤ pairs P P f f + pairs Q Q g g := by
  let S := univ.image f ∪ univ.image g
  have hf (s) : f s ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ s))
  have hg (t) : g t ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ t))
  rw [pairs_eq P Q f g S hf, pairs_eq P P f f S hf, pairs_eq Q Q g g S hg,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  nlinarith only [sq_nonneg (mass P f z - mass Q g z)]

end Counting

/-- Exchange a fresh choice with the entry it replaces. This preserves uniform
averages on the product of the full draw space and the fresh choice space. -/
@[expose] public def replaceEntry (i : Fin k) (j : Fin m) (v : Draw k m H) (s : Fin H) : Draw k m H :=
  Function.update v i (Function.update (v i) j s)

public lemma resample_entry [NeZero H] (i : Fin k) (j : Fin m) (F : Draw k m H → ℝ) :
    (𝔼 v, 𝔼 s, F (replaceEntry i j v s)) = 𝔼 v, F v := by
  let swap (p : Draw k m H × Fin H) := (replaceEntry i j p.1 p.2, p.1 i j)
  have hinv : Function.Involutive swap := by
    rintro ⟨v, s⟩
    simp [swap, replaceEntry]
  let e : Equiv.Perm (Draw k m H × Fin H) := ⟨swap, swap, hinv, hinv⟩
  calc
    _ = 𝔼 p : Draw k m H × Fin H, F (swap p).1 :=
      (expect_product univ univ (fun p => F (swap p).1)).symm
    _ = 𝔼 p : Draw k m H × Fin H, F p.1 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      simp only [Fintype.expect_const]

section Translates
variable (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y) (C : Set Y) (i : Fin k)

/-- The vector u records the displacement already fixed before choosing s. -/
private def site (u : Fin k → ℤ) (s : ℕ) (y : Y) : Y :=
  (X.T i)^[s] (V u y)

private def label (u : Fin k → ℤ) (s : ℕ) (y : Y) : Word R :=
  shift (-((s : ℤ) + ∑ j, u j)) (X.word (site X V i u s y))

private def pairEvent (u w : Fin k → ℤ) (s t : ℕ) : Set Y :=
  {y | site X V i u s y ∈ C ∧ site X V i w t y ∈ C ∧
    label X V i u s y = label X V i w t y}

private def pairCount (u w : Fin k → ℤ) (H : ℕ) (y : Y) : ℝ :=
  ∑ s : Fin H, ∑ t : Fin H, (pairEvent X V C i u w s t).indicator (fun _ => (1 : ℝ)) y

private lemma pairCount_le (u w : Fin k → ℤ) (H : ℕ) (y : Y) :
    pairCount X V C i u w H y + pairCount X V C i u w H y ≤
      pairCount X V C i u u H y + pairCount X V C i w w H y := by
  let P (d : Fin k → ℤ) (s : Fin H) := site X V i d s y ∈ C
  let f (d : Fin k → ℤ) (s : Fin H) := label X V i d s y
  have he (p q : Fin k → ℤ) :
      pairCount X V C i p q H y = pairs (P p) (P q) (f p) (f q) := by
    unfold pairCount pairs
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    split_ifs with h
    · exact Set.indicator_of_mem (show y ∈ pairEvent X V C i p q s t from h) _
    · exact Set.indicator_of_notMem (show y ∉ pairEvent X V C i p q s t from h) _
  simp only [he]
  exact pairs_le (P u) (P w) (f u) (f w)

/-- A common translation of both lists changes the base point and shifts both
words by the same amount. The latter cancels in the equality test. -/
private lemma pairEvent_self (u : Fin k → ℤ) (s t : ℕ) :
    pairEvent X V C i u u s t = V u ⁻¹' cross X C i s t := by
  let d := ∑ j, u j
  have hinj : Function.Injective (shift (A := Disk R) (-d)) := by
    intro f g h
    funext n
    simpa [shift] using congrFun h (d + n)
  have he (n : ℕ) (z : Word R) :
      shift (-((n : ℤ) + ∑ j, u j)) z = shift (-d) (shift (-(n : ℤ)) z) := by
    funext j
    simp only [shift, d]
    congr 1
    omega
  ext y
  simp only [pairEvent, label, he, hinj.eq_iff, site, cross, Set.mem_ofPred_eq,
    Set.mem_preimage]

end Translates

variable {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y} {C : Set Y}

private lemma measurable_pairEvent (hV : Acts X V) (hC : MeasurableSet C) (i : Fin k)
    (u w : Fin k → ℤ) (s t : ℕ) : MeasurableSet (pairEvent X V C i u w s t) := by
  have hs (d : Fin k → ℤ) (n : ℕ) : Measurable (site X V i d n) :=
    ((X.T i).measurable.iterate n).comp (hV.1 d).measurable
  have hl (d : Fin k → ℤ) (n : ℕ) : Measurable (label X V i d n) :=
    (measurable_shift _).comp (X.measurable_word.comp (hs d n))
  exact (hs u s hC).inter ((hs w t hC).inter (measurableSet_eq_fun (hl u s) (hl w t)))

private lemma measure_pairEvent_self (hV : Acts X V) (hC : MeasurableSet C) (i : Fin k)
    (u : Fin k → ℤ) (s t : ℕ) :
    X.μ.real (pairEvent X V C i u u s t) = X.μ.real (cross X C i s t) := by
  have hm : MeasurableSet (cross X C i s t) := by
    simpa only [pairEvent_self, hV.2.1, Set.preimage_id] using
      measurable_pairEvent hV hC i 0 0 s t
  rw [pairEvent_self]
  exact (hV.1 u).measureReal_preimage hm.nullMeasurableSet

private lemma integral_pairCount (hV : Acts X V) (hC : MeasurableSet C) (i : Fin k)
    (u w : Fin k → ℤ) (H : ℕ) :
    Integrable (pairCount X V C i u w H) X.μ ∧
    (∫ y, pairCount X V C i u w H y ∂X.μ) =
      ∑ s : Fin H, ∑ t : Fin H, X.μ.real (pairEvent X V C i u w s t) := by
  let _ := X.prob
  let F (s t : Fin H) := (pairEvent X V C i u w s t).indicator (fun _ => (1 : ℝ))
  have hint (s t : Fin H) : Integrable (F s t) X.μ :=
    (integrable_const _).indicator (measurable_pairEvent hV hC i u w s t)
  have hrow (s : Fin H) : Integrable (fun y => ∑ t, F s t y) X.μ :=
    integrable_finsetSum _ fun t _ => hint s t
  refine ⟨integrable_finsetSum _ (fun s _ => hrow s), ?_⟩
  unfold pairCount
  rw [integral_finsetSum _ (fun s _ => hrow s)]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ (fun t _ => hint s t)]
  exact sum_congr rfl fun t _ => integral_indicator_one (measurable_pairEvent hV hC i u w s t)

private lemma translated_bound (hV : Acts X V) (hC : MeasurableSet C) (i : Fin k)
    (u w : Fin k → ℤ) (H : ℕ) :
    (∑ s : Fin H, ∑ t : Fin H, X.μ.real (pairEvent X V C i u w s t)) ≤
      ∑ s : Fin H, ∑ t : Fin H, X.μ.real (cross X C i s t) := by
  obtain ⟨huw, euw⟩ := integral_pairCount hV hC i u w H
  obtain ⟨huu, euu⟩ := integral_pairCount hV hC i u u H
  obtain ⟨hww, eww⟩ := integral_pairCount hV hC i w w H
  have h := integral_mono (huw.add huw) (huu.add hww) (pairCount_le X V C i u w H)
  simp only [Pi.add_apply] at h
  rw [integral_add huw huw, integral_add huu hww, euw, euu, eww] at h
  simp only [measure_pairEvent_self hV hC] at h
  exact le_of_not_gt fun hgt => (not_lt_of_ge h) (add_lt_add hgt hgt)

private def offset (i : Fin k) (v : Draw k m H) (a : Vertex k m) : Fin k → ℤ :=
  Function.update (position (draw v) a) i 0

private lemma position_entry {i : Fin k} {v v' : Draw k m H}
    (hrow : ∀ j, j ≠ i → v' j = v j) (a : Vertex k m) {s : Fin H} (hs : v' i (a i) = s) :
    position (draw v') a = Pi.single i (s.val : ℤ) + offset i v a := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [position, draw, offset, hs]
  · simp [position, draw, offset, hj, hrow j hj, Pi.single_eq_of_ne]

/-- The distinct slots allow the two fresh choices to address their respective
vertices independently. The remaining entries determine the two offsets. -/
private lemma collision_replace (hV : Acts X V) {a b : Vertex k m} {i : Fin k}
    (hi : a i ≠ b i) (v : Draw k m H) (s t : Fin H) :
    collision X V C a b (replaceEntry i (b i) (replaceEntry i (a i) v s) t) =
      pairEvent X V C i (offset i v a) (offset i v b) s t := by
  let v' := replaceEntry i (b i) (replaceEntry i (a i) v s) t
  have hrow (j : Fin k) (hj : j ≠ i) : v' j = v j := by
    simp [v', replaceEntry, hj]
  have ha := position_entry hrow a (s := s) (by simp [v', replaceEntry, hi])
  have hb := position_entry hrow b (s := t) (by simp [v', replaceEntry])
  have hsum (n : ℤ) : (∑ j, (Pi.single i n : Fin k → ℤ) j) = n := by
    rw [sum_eq_single_of_mem i (mem_univ i), Pi.single_eq_same]
    exact fun j _ hj => Pi.single_eq_of_ne hj _
  change collision X V C a b v' = _
  simp only [collision, aligned, total, ha, hb, Pi.add_apply, sum_add_distrib, hsum,
    hV.2.2.1, hV.2.2.2, Function.comp_apply]
  rfl

/-- Theorem 6.2, finite estimate for one pair of vertices differing in direction i.
The mean collision probability is bounded by the one-direction self-collision average. -/
public theorem collision_bound {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y} (hV : Acts X V)
    {C : Set Y} (hC : MeasurableSet C) (hh : 1 ≤ H)
    {a b : Vertex k m} {i : Fin k} (hi : a i ≠ b i) :
    (∑ v : Draw k m H, X.μ.real (collision X V C a b v)) / Fintype.card (Draw k m H) ≤
      square X C i H := by
  have : NeZero H := ⟨by omega⟩
  let F (v : Draw k m H) := X.μ.real (collision X V C a b v)
  calc
    _ = 𝔼 v, F v := (Fintype.expect_eq_sum_div_card F).symm
    _ = 𝔼 v, 𝔼 s, 𝔼 t, F (replaceEntry i (b i) (replaceEntry i (a i) v s) t) := by
      rw [resample_entry i (a i) (fun v => 𝔼 t, F (replaceEntry i (b i) v t)),
        resample_entry]
    _ ≤ 𝔼 _v : Draw k m H, square X C i H := by
      refine expect_le_expect fun v _ => ?_
      simp only [F, collision_replace hV hi, Fintype.expect_eq_sum_div_card,
        Fintype.card_fin, ← sum_div, div_div, square, sq]
      exact div_le_div_of_nonneg_right
        (translated_bound hV hC i (offset i v a) (offset i v b) H) (by positivity)
    _ = _ := Fintype.expect_const _

end StationaryWords.Words.Grids
