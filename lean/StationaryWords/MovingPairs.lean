-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Layers

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

private theorem moving_axis_off {k : ℕ} {i j : Fin k} (h : i ≠ j) (n : ℤ) :
    axis j n i = 0 := by
  simp [axis, Pi.single, h]

private theorem moving_axis_sub {k : ℕ} (i : Fin k) (n : ℤ) :
    axis i (n - 1) = axis i n - axis i 1 := by
  funext j
  rw [Pi.sub_apply]
  by_cases h : j = i
  · subst j
    simp [axis]
  · simp only [moving_axis_off h, sub_zero]

private theorem moving_pair_indices {k q : ℕ} {a b c d : Fin k} {s t : Site k}
    (he : pairKey q a b s = pairKey q c d t) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hm : min a b = min c d := congrArg Prod.fst he
  have hM : max a b = max c d :=
    congrArg (fun x : Fin k × Fin k × Site k => x.2.1) he
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hm
    rw [max_eq_right hab] at hM
    rcases le_total c d with hcd | hdc
    · exact Or.inl ⟨hm.trans (min_eq_left hcd), hM.trans (max_eq_right hcd)⟩
    · exact Or.inr ⟨hm.trans (min_eq_right hdc), hM.trans (max_eq_left hdc)⟩
  · rw [min_eq_right hba] at hm
    rw [max_eq_left hba] at hM
    rcases le_total c d with hcd | hdc
    · exact Or.inr ⟨hM.trans (max_eq_right hcd), hm.trans (min_eq_left hcd)⟩
    · exact Or.inl ⟨hM.trans (max_eq_left hdc), hm.trans (min_eq_right hdc)⟩

private theorem moving_key_off {k : ℕ} (q : ℕ) (t : Site k) {i a b : Fin k}
    (hia : i ≠ a) (hib : i ≠ b) :
    (pairKey q a b (t - axis a 1)).2.2 i = t i := by
  rcases le_total a b with hab | hba
  · simp only [pairKey, min_eq_left hab, max_eq_right hab, Pi.sub_apply,
      moving_axis_off hia, moving_axis_off hib, sub_zero]
  · simp only [pairKey, min_eq_right hba, max_eq_left hba, Pi.sub_apply,
      moving_axis_off hia, moving_axis_off hib, sub_zero]

private theorem moving_prod_neg_at {ι : Type} [DecidableEq ι] {S : Finset ι}
    {f g : ι → ℝ} (i : ι) (hi : i ∈ S) (hneg : g i = -f i)
    (hrest : ∀ j ∈ S, j ≠ i → g j = f j) :
    (∏ j ∈ S, g j) = -(∏ j ∈ S, f j) := by
  have he : (∏ j ∈ S.erase i, g j) = ∏ j ∈ S.erase i, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hrest j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  rw [← Finset.mul_prod_erase S g hi, ← Finset.mul_prod_erase S f hi,
    he, hneg, neg_mul]

private theorem moving_prod_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (S : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x => ∏ i ∈ S, g i x) := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact measurable_const
  | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hg i).mul ih

private def movingFactor {k : ℕ} (q : ℕ) (a : Site k → Fin k)
    (E : Pairs k) (t : Site k) : ℝ :=
  ∏ b ∈ Finset.univ.erase (a t),
    sign (E (pairKey q (a t) b (t - axis (a t) 1)))

private theorem moving_integral_repeat {k : ℕ} (q : ℕ) (A : Sites k)
    (a : Site k → Fin k)
    (hm : (∫ E : Pairs k, ∏ t ∈ A, movingFactor q a E t
      ∂Measure.infinitePi (fun _ => fair)) ≠ 0) :
    PairRepeats q A a := by
  intro t ht b hb
  by_contra hn
  let key := pairKey q (a t) b (t - axis (a t) 1)
  let flip : Pairs k → Pairs k :=
    fun E v => if v = key then !(E v) else E v
  let μ : Measure (Pairs k) := Measure.infinitePi (fun _ => fair)
  let f : Pairs k → ℝ := fun E => ∏ s ∈ A, movingFactor q a E s
  have hp : MeasurePreserving flip μ μ := layer_flip_preserving key
  have hf : Measurable f := by
    refine moving_prod_measurable A
      (fun s (E : Pairs k) => movingFactor q a E s) ?_
    intro s
    refine moving_prod_measurable (Finset.univ.erase (a s))
      (fun d (E : Pairs k) =>
        sign (E (pairKey q (a s) d (s - axis (a s) 1)))) ?_
    intro d
    exact measurable_sign.comp
      (measurable_pi_apply (pairKey q (a s) d (s - axis (a s) 1)))
  have hflip (E : Pairs k) : f (flip E) = -f E := by
    refine moving_prod_neg_at (f := movingFactor q a E)
      (g := movingFactor q a (flip E)) t ht ?_ ?_
    · unfold movingFactor
      refine moving_prod_neg_at b
        (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩) ?_ ?_
      · change sign (flip E key) = -sign (E key)
        have he : flip E key = !(E key) := by simp [flip]
        rw [he]
        cases E key <;> simp [sign]
      · intro d _ hdb
        have hne : pairKey q (a t) d (t - axis (a t) 1) ≠ key := by
          intro he
          change pairKey q (a t) d (t - axis (a t) 1) =
            pairKey q (a t) b (t - axis (a t) 1) at he
          rcases moving_pair_indices he with ⟨_, hd⟩ | ⟨hab, _⟩
          · exact hdb hd
          · exact hb hab.symm
        simp only [flip, ite_eq_right hne]
    · intro s hs hst
      unfold movingFactor
      apply Finset.prod_congr rfl
      intro d hd
      have hne : pairKey q (a s) d (s - axis (a s) 1) ≠ key := by
        intro he
        exact hn ⟨s, hs, hst, d, (Finset.mem_erase.mp hd).1, he⟩
      simp only [flip, ite_eq_right hne]
  have hz : (∫ E, f E ∂μ) = -(∫ E, f E ∂μ) := by
    calc
      (∫ E, f E ∂μ) = ∫ E, f E ∂(μ.map flip) := by rw [hp.map_eq]
      _ = ∫ E, f (flip E) ∂μ :=
        integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable
      _ = ∫ E, -f E ∂μ := by simp only [hflip]
      _ = _ := by rw [integral_neg]
  apply hm
  change (∫ E, f E ∂μ) = 0
  linarith only [hz]

private theorem moving_residue {k q : ℕ} {u : Site k} {n : ℤ}
    {a : Site k → Fin k} (hk : 3 ≤ k) (hq : 0 < q) (hn : n ≠ 0)
    (h : PairRepeats q (corner u n) a) : Allowed q n := by
  let i : Fin k := ⟨0, by omega⟩
  have ht : vertex u n i ∈ corner u n := by
    unfold corner
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have he : slice (corner u n) (layer (vertex u n i)) = corner u n := by
    ext s
    simp only [slice, Finset.mem_filter]
    exact ⟨fun hs => hs.1, fun hs =>
      ⟨hs, (layer_of_mem_corner hs).trans (layer_vertex u n i).symm⟩⟩
  have hc : (slice (corner u n) (layer (vertex u n i))).card = k := by
    rw [he, corner_card u hn]
  have hc' := h.slice_corner hk hq ht hc
  rw [he] at hc'
  obtain ⟨v, m, ham, hem⟩ := hc'
  have hnm := (corner_unique hk hn hem).2
  rw [hnm]
  exact ham

private theorem moving_labels {k q : ℕ} {u : Site k} {n : ℤ}
    {a : Site k → Fin k} (hk : 3 ≤ k) (hn : n ≠ 0)
    (h : PairRepeats q (corner u n) a) :
    ∀ i, a (vertex u n i) = i := by
  intro i
  by_contra hi
  have hia : i ≠ a (vertex u n i) := fun he => hi he.symm
  obtain ⟨j, l, hij, hil, hjl⟩ := two_other_indices hk i
  have hex : ∃ b : Fin k, b ≠ a (vertex u n i) ∧ i ≠ b := by
    by_cases hj : j = a (vertex u n i)
    · exact ⟨l, fun hl => hjl (hj.trans hl.symm), hil⟩
    · exact ⟨j, hj, hij⟩
  obtain ⟨b, hb, hib⟩ := hex
  have ht : vertex u n i ∈ corner u n := by
    unfold corner
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨s, hs, hst, d, _, he⟩ := h _ ht b hb
  have his : i ≠ a s ∧ i ≠ d := by
    rcases moving_pair_indices he with ⟨hsa, hdb⟩ | ⟨hsb, hda⟩
    · rw [hsa, hdb]
      exact ⟨hia, hib⟩
    · rw [hsb, hda]
      exact ⟨hib, hia⟩
  have hcoord : s i = vertex u n i i := by
    calc
      s i = (pairKey q (a s) d (s - axis (a s) 1)).2.2 i :=
        (moving_key_off q s his.1 his.2).symm
      _ = (pairKey q (a (vertex u n i)) b
          (vertex u n i - axis (a (vertex u n i)) 1)).2.2 i := by rw [he]
      _ = vertex u n i i := moving_key_off q _ hia hib
  unfold corner at hs
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
  have hir : i ≠ r := by
    intro hir
    subst r
    exact hst rfl
  have hself : axis i n i = n := by simp [axis]
  simp only [vertex, Pi.add_apply, moving_axis_off hir, hself, add_zero] at hcoord
  exact hn (by omega)

private theorem moving_key_lt {k q : ℕ} (u : Site k) {n : ℤ}
    (hq : 0 < q) (ha : Allowed q n) {i j : Fin k} (hij : i < j) :
    pairKey q i j (vertex u n i - axis i 1) =
      pairKey q j i (vertex u n j - axis j 1) := by
  rw [pairKey_swap q j i]
  apply (pairKey_eq_iff hq hij _ _).2
  have hd : (q : ℤ) ∣ n - 1 := by
    rw [← Int.modEq_iff_dvd]
    exact Int.ModEq.symm ha
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [mul_comm z, ← hz, moving_axis_sub i n, moving_axis_sub j n]
  unfold vertex
  abel

private theorem moving_symm_prod {ι : Type} [DecidableEq ι]
    (f : ι → ι → ℝ) (hsym : ∀ i j, i ≠ j → f i j = f j i)
    (hsq : ∀ i j, f i j * f i j = 1) (S : Finset ι) :
    (∏ i ∈ S, ∏ j ∈ S.erase i, f i j) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.erase_insert hi]
      have hprod :
          (∏ j ∈ s, ∏ b ∈ (insert i s).erase j, f j b) =
            ∏ j ∈ s, (f i j * ∏ b ∈ s.erase j, f j b) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hij : i ≠ j := by
          intro he
          apply hi
          rw [he]
          exact hj
        have he : (insert i s).erase j = insert i (s.erase j) := by
          ext x
          by_cases hx : x = i
          · subst x
            simp [hij]
          · simp [hx]
        have hne : i ∉ s.erase j :=
          fun h => hi (Finset.mem_erase.mp h).2
        rw [he, Finset.prod_insert hne, hsym j i hij.symm]
      rw [hprod, Finset.prod_mul_distrib, ih, mul_one,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun j _ => hsq i j)

private theorem moving_matched {k q : ℕ} (u : Site k) {n : ℤ}
    (hn : n ≠ 0) (a : Site k → Fin k) (hq : 0 < q)
    (ha : Allowed q n) (hl : ∀ i, a (vertex u n i) = i) (E : Pairs k) :
    (∏ t ∈ corner u n, movingFactor q a E t) = 1 := by
  let f : Fin k → Fin k → ℝ :=
    fun i j => sign (E (pairKey q i j (vertex u n i - axis i 1)))
  have hsym : ∀ i j, i ≠ j → f i j = f j i := by
    intro i j hij
    unfold f
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [moving_key_lt u hq ha hlt]
    · rw [moving_key_lt u hq ha hgt]
  have hsq : ∀ i j, f i j * f i j = 1 := by
    intro i j
    unfold f sign
    split <;> norm_num
  unfold corner
  rw [Finset.prod_image (vertex_injective u hn).injOn]
  simp only [movingFactor, hl]
  exact moving_symm_prod f hsym hsq Finset.univ

theorem moving_pairs {k : ℕ} (p : Params k) (u : Site k) (n : ℤ)
    (hn : n ≠ 0) (a : Site k → Fin k) :
    (∫ E : Pairs k, ∏ t ∈ corner u n, ∏ b ∈ Finset.univ.erase (a t),
      sign (E (pairKey p.q (a t) b (t - axis (a t) 1)))
      ∂Measure.infinitePi (fun _ => fair)) =
      if Allowed p.q n ∧ ∀ i, a (vertex u n i) = i then 1 else 0 := by
  have hq : 0 < p.q := by
    have hk := p.hk
    have hq' := p.hq
    omega
  by_cases h : Allowed p.q n ∧ ∀ i, a (vertex u n i) = i
  · rw [ite_eq_left h]
    change (∫ E : Pairs k, ∏ t ∈ corner u n, movingFactor p.q a E t
      ∂Measure.infinitePi (fun _ => fair)) = 1
    simp only [moving_matched u hn a hq h.1 h.2]
    simp
  · rw [ite_eq_right h]
    by_contra hm
    have hr := moving_integral_repeat p.q (corner u n) a hm
    exact h ⟨moving_residue p.hk hq hn hr, moving_labels p.hk hn hr⟩

end StationaryWords.Fields
