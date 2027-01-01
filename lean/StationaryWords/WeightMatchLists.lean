-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.WeightMatchDistance
public import StationaryWords.WeightMatchThresholds
public import StationaryWords.WeightMatchCover
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.WeightMatch
open MeasureTheory Filter Topology Finset
open scoped Classical

/-! A deterministic list of good periodic words at every stage. -/

variable {ν : Law}

private def negPat {l : ℕ} (u : Fin l → Bool) : Fin l → Bool := fun i => !(u i)

private lemma neg_block {l : ℕ} (v : Word) (n : ℕ) (u : Fin l → Bool) :
    block (opposite v) n l = u ↔ block v n l = negPat u := by
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  change (!(v (n+i.val))) = u i ↔ v (n+i.val) = !(u i)
  cases v (n+i.val) <;> cases u i <;> decide

private lemma neg_prob (hs : MeasurePreserving flip ν ν) {l : ℕ} (u : Fin l → Bool) :
    patternProb ν (negPat u) = patternProb ν u := by
  have hm : Measurable (fun z : Name => block (forward z) 1 l) :=
    Measurable.of_eval fun i => measurable_pi_apply ((1+i.val : ℕ) : ℤ)
  have he : {z | block (forward z) 1 l = negPat u} =
      flip ⁻¹' {z | block (forward z) 1 l = u} := by
    ext z
    exact (neg_block (forward z) 1 u).symm
  unfold patternProb Measure.real
  rw [he]
  exact congrArg ENNReal.toReal
    (hs.measure_preimage (hm (measurableSet_singleton u)).nullMeasurableSet)

private lemma neg_dist [IsProbabilityMeasure ν] (hs : MeasurePreserving flip ν ν)
    (v : Word) {p : ℕ} (hp : 0 < p) :
    distance ν p (opposite v) ≤ distance ν p v := by
  refine (dist_sum hp _).tsum_le_tsum ?_ (dist_sum hp _)
  intro l
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro u
  have he : discrepancy ν p (opposite v) l u = discrepancy ν p v l (negPat u) := by
    simp only [discrepancy, freq, mean, hit, neg_block, neg_prob hs]
  rw [he]
  exact norm_le_pi_norm _ _

/-- Almost surely, for all sufficiently large j, a listed word has first-period
mismatch fraction at most η j. Each listed word has distance at most b j + 2 η j. -/
structure Lists (ν : Law) where
  D : ℕ → Finset Word
  η : ℕ → ℝ
  b : ℕ → ℝ
  η_nonneg : ∀ j, 0 ≤ η j
  η_limit : Tendsto η atTop (𝓝 0)
  b_nonneg : ∀ j, 0 ≤ b j
  b_decreasing : Antitone b
  b_limit : Tendsto b atTop (𝓝 0)
  size : ∀ j, (D j).card ≤ cap j
  periodic : ∀ j, ∀ v ∈ D j, Function.Periodic v (P j)
  closed : ∀ j, ∀ v ∈ D j, opposite v ∈ D j
  quality : ∀ j, ∀ v ∈ D j, distance ν (P j) v ≤ b j + 2 * η j
  cover : ∀ᵐ z ∂ν, ∀ᶠ j in atTop, Covered (D j) (η j) j z

theorem make_lists {μ : WalkLaw} (hp : CriticalPath 2 μ)
    (hw : Ergodic shift (sceneryLaw μ)) : Nonempty (Lists (sceneryLaw μ)) := by
  have : IsProbabilityMeasure μ := hp.1
  let ν := sceneryLaw μ
  obtain ⟨W,η,hW,hη,ht,hc⟩ := raw_cover hp.2.2.2
  have ha : ∀ᵐ z ∂ν, Tendsto
      (fun j => distance ν (P j) (repeatWord (P j) (forward z))) atTop (𝓝 0) :=
    (typical hw).mono fun _ hz => repeat_limit hz
  obtain ⟨b,hb,hdec,hl,hgood⟩ := thresholds (repeat_measurable ν) ha
  let G (j : ℕ) := (W j).filter (fun v => distance ν (P j) v ≤ b j + 2 * η j)
  let D (j : ℕ) := G j ∪ (G j).image opposite
  refine ⟨⟨D,η,b,hη,ht,hb,hdec,hl,?_,?_,?_,?_,?_⟩⟩
  · intro j
    have hcard := (card_filter_le (W j) (fun v => distance ν (P j) v ≤ b j + 2 * η j)).trans
      (hW j).1
    change (G j).card ≤ _ at hcard
    unfold cap
    rw [Nat.add_assoc 1, pow_add, pow_one, two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hcard (card_image_le.trans hcard))
  · intro j v hv
    rcases mem_union.mp hv with h | h
    · exact (hW j).2 v (mem_filter.mp h).1
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact opposite_periodic ((hW j).2 w (mem_filter.mp hw).1)
  · intro j v hv
    rcases mem_union.mp hv with h | h
    · exact mem_union.mpr (.inr (mem_image_of_mem _ h))
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      rw [show opposite (opposite w) = w by funext; simp [opposite]]
      exact mem_union.mpr (.inl hw)
  · intro j v hv
    rcases mem_union.mp hv with h | h
    · exact (mem_filter.mp h).2
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact (neg_dist (scenery_flip μ) w (P_pos j)).trans (mem_filter.mp hw).2
  · filter_upwards [hc, hgood] with z hz hz'
    filter_upwards [hz,hz'] with j hj hj'
    obtain ⟨v,hv,hclose⟩ := hj.period
    have hd := dist_change (ν := ν) (P_pos j) (repeat_periodic _ _) ((hW j).2 v hv)
      (hη j) hclose
    have hg : v ∈ G j := mem_filter.mpr ⟨hv,hd.trans (add_le_add_left hj' _)⟩
    refine ⟨hj.1,⟨v,mem_union.mpr (.inl hg)⟩,?_⟩
    rw [← err_sum] at hclose ⊢
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hclose
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
    simp only [errBit, repeat_first _ _ hn hn']

theorem Lists.nonempty [IsProbabilityMeasure ν] (L : Lists ν) :
    ∀ᶠ j in atTop, (L.D j).Nonempty := by
  obtain ⟨z,hz⟩ := L.cover.exists
  filter_upwards [hz] with j hj
  obtain ⟨v,_⟩ := hj.2
  exact ⟨v.val, v.property⟩

end StationaryWords.Walks.WeightMatch
