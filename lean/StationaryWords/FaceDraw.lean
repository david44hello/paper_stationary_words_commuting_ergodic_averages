-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FaceData
public import StationaryWords.GridData
public import StationaryWords.FiberCollision
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

open scoped BigOperators
variable {Y : Type u} [MeasurableSpace Y] {k m H : ℕ} {R : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y}

def center (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y)
    (i : Vertex k m) (v : Draw k m H) (y : Y) : Grid k m R :=
  together (total (draw v) i) (aligned X V (draw v) y)

theorem measurable_center (h : Acts X V) (i : Vertex k m) (v : Draw k m H) :
    Measurable (center X V i v) :=
  (continuous_together _).measurable.comp (measurable_aligned h _)

theorem continuous_face (a : FaceList k m) (i : Vertex k m) (ℓ : Fin k) :
    Continuous (face (R := R) a i ℓ) := continuous_pi fun _ => continuous_apply _

def drawLaw (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y)
    (i : Vertex k m) (H : ℕ) : Measure (Grid k m R) :=
  (Fintype.card (Draw k m H) : ℝ≥0∞)⁻¹ • ∑ v : Draw k m H, X.μ.map (center X V i v)

theorem drawLaw_probability (h : Acts X V) (i : Vertex k m) (H : ℕ) [NeZero H] :
    IsProbabilityMeasure (drawLaw X V i H) := by
  have := X.prob
  have hne : Fintype.card (Draw k m H) ≠ 0 := Fintype.card_ne_zero
  constructor
  simp only [drawLaw,smul_apply,smul_eq_mul,sum_apply,
    Measure.map_apply (measurable_center h i _) MeasurableSet.univ,
    preimage_univ,measure_univ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

theorem drawLaw_real (h : Acts X V) (i : Vertex k m) (H : ℕ) {E : Set (Grid k m R)}
    (he : MeasurableSet E) :
    (drawLaw X V i H).real E =
      (∑ v : Draw k m H, X.μ.real (center X V i v ⁻¹' E)) / Fintype.card (Draw k m H) := by
  have := X.prob
  simp only [Measure.real,drawLaw,smul_apply,smul_eq_mul,sum_apply,
    Measure.map_apply (measurable_center h i _) he, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul]
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]

theorem drawLaw_integral (h : Acts X V) (i : Vertex k m) (H : ℕ)
    (f : C(Grid k m R,ℝ)) :
    (∫ z, f z ∂drawLaw X V i H) =
      𝔼 v : Draw k m H, ∫ y, f (center X V i v y) ∂X.μ := by
  have := X.prob
  rw [drawLaw,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul,integral_finsetSum_measure]
  · congr 1
    exact Finset.sum_congr rfl fun v _ =>
      integral_map (measurable_center h i v).aemeasurable f.continuous.aestronglyMeasurable
  intro v _
  exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem off_position (v : Draw k m H) (i j : Vertex k m) (ℓ : Fin k)
    (hj : j ℓ ≠ i ℓ) (s : Fin H) :
    position (draw (replaceEntry ℓ (i ℓ) v s)) j = position (draw v) j := by
  funext t
  by_cases ht : t = ℓ
  · subst t; simp [position,draw,replaceEntry,hj]
  simp [position,draw,replaceEntry,ht]

private theorem center_offset (v : Draw k m H) (i : Vertex k m) (ℓ : Fin k)
    (s : Fin H) :
    total (draw (replaceEntry ℓ (i ℓ) v s)) i =
      (s.val : ℤ) + ∑ t ∈ Finset.univ.erase ℓ, position (draw v) i t := by
  rw [total,← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
  congr 1
  · simp [position,draw,replaceEntry]
  exact Finset.sum_congr rfl fun t ht => by
    simp [position,draw,replaceEntry,(Finset.mem_erase.mp ht).1]

/-- Resampling the distinguished entry translates the entire opposite
face by the new time. No word in the face reads that entry. -/
theorem resample_face {a : FaceList k m} (ha : ListsFaces a)
    (X : Model k R Y) (V : (Fin k → ℤ) → Y → Y)
    (v : Draw k m H) (i : Vertex k m) (ℓ : Fin k) (s : Fin H) (y : Y) :
    face a i ℓ (center X V i (replaceEntry ℓ (i ℓ) v s) y) =
      together s.val (together (∑ t ∈ Finset.univ.erase ℓ, position (draw v) i t)
        (face a i ℓ (aligned X V (draw v) y))) := by
  funext h n
  have hv : a i ℓ h ℓ ≠ i ℓ :=
    (show a i ℓ h ∈ {j | j ℓ ≠ i ℓ} from (ha i ℓ).2 ▸ mem_range_self h)
  have hp := off_position v i _ ℓ hv s
  simp only [face,center,together,aligned,shift,center_offset]
  simp only [total,hp]
  congr 1
  abel

end StationaryWords.Words.Grids
