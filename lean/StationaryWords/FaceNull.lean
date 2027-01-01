-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FaceStationary
public import StationaryWords.FaceCompact
public import StationaryWords.FaceTests
public import StationaryWords.GridRealize
public import StationaryWords.PivotSelect
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

variable {Y : Type u} [MeasurableSpace Y] {k m J L : ℕ} {R ε : ℝ}
    {X : Model k R Y} {V : (Fin k → ℤ) → Y → Y} {a : FaceList k m}
    {P : Set Seq} {F : Set C(Face k m R,ℂ)} {f : C(Word R,ℂ)}
    {B : Set Y} {C : Set (Word R)} {κ : Measure (Grid k m R)}

/-- Any closed obstruction ruled out by simultaneous good face tests
has asymptotically zero mass for a fixed reset vertex. -/
theorem centered_null (h : Acts X V) (ha : ListsFaces a) (hp : MultiplierWW k m R P)
    (i : Vertex k m) {E : Set (Grid k m R)} (hc : IsClosed E)
    (he : ∀ z ∈ E, (∀ ℓ, AllTests P (face a i ℓ z)) → False) :
    Tendsto (fun H : ℕ => (drawLaw X V i (H+1)).real E) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hr => Eventually.of_forall fun _ =>
    hr.trans_le measureReal_nonneg, fun r hr => ?_⟩
  by_contra hbad
  rw [not_eventually,frequently_atTop] at hbad
  choose φ hφ hfail using hbad
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨ρ,ψ,hψ,hρ⟩ := CompactSpace.tendsto_subseq (centeredLaw h i ∘ φ)
  have hall (ℓ : Fin k) :
      ∀ᵐ z ∂(ρ : Measure (Grid k m R)), AllTests P (face a i ℓ z) :=
    ae_of_ae_map (continuous_face a i ℓ).measurable.aemeasurable
      (all_tests hp (stationary_face h ha (ht.comp hψ.tendsto_atTop) hρ ℓ))
  have hnull : (ρ : Measure (Grid k m R)) E = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_all_iff.mpr hall] with z hz
    exact fun hE => he z hE hz
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hc
  rw [hnull] at hu
  obtain ⟨j,hj⟩ := (eventually_lt_of_limsup_lt
    (hu.trans_lt (ENNReal.ofReal_pos.mpr hr))).exists
  exact hfail (ψ j) (ENNReal.toReal_lt_of_lt_ofReal hj)

def obstruction (C : Set (Word R)) (f : C(Word R,ℂ)) (ε : ℝ) (L J : ℕ)
    (a : FaceList k m) (P : Set Seq) (F : Set C(Face k m R,ℂ)) (i : Vertex k m) :=
  {z : Grid k m R | z i ∈ C ∧ ApproxAt f ε L J a P F i z}

theorem obstruction_closed (hc : IsCompact C) (hp : IsCompact P) (hf : IsCompact F)
    (i : Vertex k m) : IsClosed (obstruction C f ε L J a P F i) :=
  (hc.isClosed.preimage (continuous_apply i)).inter (approx_closed f ε L J a hp hf i)

private theorem supports_approx (hc : ∀ᵐ z ∂κ, FaceApprox f ε L J a P F z)
    (hp : IsCompact P) (hf : IsCompact F) {z : Grid k m R} (hz : z ∈ κ.support) :
    ∃ i, ApproxAt f ε L J a P F i z := by
  have hcl : IsClosed {z | ∃ i, ApproxAt f ε L J a P F i z} := by
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite (approx_closed f ε L J a hp hf)
  exact Measure.support_subset_of_isClosed hcl hc hz

private theorem one_draw (h : Acts X V) (hB : MeasurableSet B) (hr : Realizations X V B κ)
    (hp : MultiplierWW k m R P) (hf : IsCompact F)
    (hc : ∀ᵐ z ∂κ, FaceApprox f ε L J a P F z) (C : Set (Word R))
    {H : ℕ} (v : Draw k m H) :
    X.μ.real (event V (starts X B C) (draw v)) ≤
      ∑ i, X.μ.real (center X V i v ⁻¹' obstruction C f ε L J a P F i) := by
  have := X.prob
  have hsub : event V (starts X B C) (draw v) ≤ᵐ[X.μ]
      ⋃ i ∈ Finset.univ, center X V i v ⁻¹' obstruction C f ε L J a P F i := by
    filter_upwards [(ae_restrict_iff' (measurable_event h hB _)).mp (hr (draw v))] with y hy
    intro he
    obtain ⟨i,hi⟩ := supports_approx hc hp.1 hf (hy fun i => (he i).2)
    have hpos : 0 ≤ total (draw v) i := (draw_range v i).1
    have happ := approx_shift hp.2.1 hi (total (draw v) i).toNat
    rw [Int.toNat_of_nonneg hpos] at happ
    refine mem_biUnion (Finset.mem_univ i) ⟨?_,happ⟩
    have hz (z : Word R) : shift 0 z = z := by funext n; simp [shift]
    rw [center,reset_word,sub_self,hz]
    exact (he i).1
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    (measureReal_biUnion_finset_le _ _)

theorem obstruction_mass (h : Acts X V) (hB : MeasurableSet B) (hr : Realizations X V B κ)
    (hm : 2 ≤ m) (hp : MultiplierWW k m R P) (hf : IsCompact F)
    (hc : ∀ᵐ z ∂κ, FaceApprox f ε L J a P F z) (hC : IsCompact C)
    (H : ℕ) : X.μ.real (starts X B C)^(m^k) ≤
      ∑ i, (drawLaw X V i (H+1)).real (obstruction C f ε L J a P F i) := by
  refine (draw_lower h (starts_measurable X hB hC) hm (Nat.succ_pos H)).trans ?_
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Draw k m (H+1))))
    (fun v _ => one_draw h hB hr hp hf hc C v)
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans_eq ?_
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ =>
    (drawLaw_real h i _ (obstruction_closed hC hp.1 hf i).measurableSet).symm

end StationaryWords.Words.Grids
