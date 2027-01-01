-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Tower
public import StationaryWords.Walks
public import StationaryWords.Paths
public import StationaryWords.Shift
public import StationaryWords.External.Paglino.Birkhoff
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma tracking_ne_open {α : Type*} [TopologicalSpace α] [T2Space α]
    (f : State → α) (hf : Continuous f) :
    IsOpen {x : State × State | f x.1 ≠ f x.2} := by
  have h : IsClosed {x : State × State | f x.1 = f x.2} :=
    isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)
  exact h.isOpen_compl

private lemma tracking_compact_separation (C : Set (State × State))
    (hC : IsCompact C) (hne : ∀ x ∈ C, x.1 ≠ x.2) :
    ∃ B : ℕ, ∀ p q : State, (p, q) ∈ C →
      p.1.2 = q.1.2 → (∀ r ≤ B, p.1.1 r = q.1.1 r) →
      (∀ z : ℤ, |z| ≤ (B : ℤ) → p.2 z = q.2 z) → False := by
  let U : ℕ → Set (State × State) := fun n =>
    {x | x.1.1.2 ≠ x.2.1.2 ∨ x.1.1.1 n ≠ x.2.1.1 n ∨
      x.1.2 (n : ℤ) ≠ x.2.2 (n : ℤ) ∨
      x.1.2 (-(n : ℤ)) ≠ x.2.2 (-(n : ℤ))}
  have hU (n : ℕ) : IsOpen (U n) := by
    exact (tracking_ne_open (fun p => p.1.2) (by fun_prop)).union
      ((tracking_ne_open (fun p => p.1.1 n) (by fun_prop)).union
        ((tracking_ne_open (fun p => p.2 (n : ℤ)) (by fun_prop)).union
          (tracking_ne_open (fun p => p.2 (-(n : ℤ))) (by fun_prop))))
  have hcover : C ⊆ ⋃ n, U n := by
    intro x hx
    by_contra h
    have hnot (n : ℕ) : x ∉ U n :=
      fun hn => h (mem_iUnion.mpr ⟨n, hn⟩)
    apply hne x hx
    apply Prod.ext
    · apply Prod.ext
      · funext n
        by_contra hn
        exact hnot n (Or.inr (Or.inl hn))
      · by_contra hh
        exact hnot 0 (Or.inl hh)
    · funext z
      cases z with
      | ofNat n =>
        by_contra hz
        exact hnot n (Or.inr (Or.inr (Or.inl hz)))
      | negSucc n =>
        by_contra hz
        exact hnot (n + 1) (Or.inr (Or.inr (Or.inr hz)))
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover U hU hcover
  refine ⟨s.sup id, ?_⟩
  intro p q hpq hh hr hw
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hs hpq)
  obtain ⟨hns, hbad⟩ := mem_iUnion.mp hn
  have hle : n ≤ s.sup id := Finset.le_sup (f := id) hns
  have habs : |(n : ℤ)| ≤ ((s.sup id : ℕ) : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg n)]
    exact_mod_cast hle
  rcases hbad with h | h | h | h
  · exact h hh
  · exact h (hr n hle)
  · exact h (hw (n : ℤ) habs)
  · exact h (hw (-(n : ℤ)) (by rw [abs_neg]; exact habs))

private lemma tracking_coordinate_bound {μ : Measure State} [IsProbabilityMeasure μ]
    (f : State → ℕ) (hf : Continuous f) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ b : ℕ, μ {p | b < f p} < η := by
  let S : ℕ → Set State := fun b => {p | b < f p}
  have hm (b : ℕ) : MeasurableSet (S b) := by
    exact (isOpen_lt (show Continuous (fun _ : State => b) from continuous_const)
      hf).measurableSet
  have ha : Antitone S := by
    intro i j hij p hp
    exact lt_of_le_of_lt hij hp
  have hlim : Tendsto (fun n => μ (S n)) atTop (𝓝 (μ (⋂ n, S n))) := by
    apply tendsto_measure_iInter_atTop
    all_goals
      first
      | exact ha
      | exact hm
      | exact fun n => (hm n).nullMeasurableSet
      | exact ⟨0, measure_ne_top μ _⟩
      | exact measure_ne_top μ _
  have hempty : (⋂ n, S n) = ∅ := by
    refine le_antisymm ?_ (empty_subset _)
    intro p hp
    exact (lt_irrefl (f p)) (mem_iInter.mp hp (f p))
  rw [hempty, measure_empty] at hlim
  exact (hlim.eventually (gt_mem_nhds hη)).exists

private lemma tracking_exists_isCompact_sdiff_lt {μ : Measure State}
    [IsProbabilityMeasure μ] {A : Set State} (hA : MeasurableSet A)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K : Set State, K ⊆ A ∧ IsCompact K ∧ μ (A \ K) < η := by
  have hbudget : ∃ e : ℕ → ℝ≥0∞, (∀ n, 0 < e n) ∧ (∑' n, e n) < η := by
    obtain ⟨a, ha, hsum⟩ :=
      ENNReal.exists_pos_sum_of_countable hη.ne' ℕ
    refine ⟨fun n => (a n : ℝ≥0∞), ?_, hsum⟩
    intro n
    exact ENNReal.coe_pos.mpr (ha n)
  obtain ⟨e, he, hesum⟩ := hbudget
  have hclosed : ∃ L : Set State, L ⊆ A ∧ IsClosed L ∧ μ (A \ L) < e 0 := by
    letI := TopologicalSpace.metrizableSpaceMetric State
    have hfin : μ A ≠ ⊤ := measure_ne_top μ _
    apply hA.exists_isClosed_sdiff_lt
    all_goals
      first
      | exact hfin
      | exact (he 0).ne'
      | exact he 0
      | exact lt_top_iff_ne_top.mpr hfin
  obtain ⟨L, hLA, hLc, hLerr⟩ := hclosed
  obtain ⟨m, hm⟩ :=
    tracking_coordinate_bound (μ := μ) (fun p => p.1.2) (by fun_prop) (he 1)
  have hex (n : ℕ) :
      ∃ b : ℕ, μ {p : State | b < p.1.1 n} < e (n + 2) :=
    tracking_coordinate_bound (μ := μ) (fun p => p.1.1 n)
      (by fun_prop) (he (n + 2))
  choose b hb using hex
  let R : Set Residues := Set.pi Set.univ (fun n => Set.Iic (b n))
  let H : Set State := (R ×ˢ Set.Iic m) ×ˢ (Set.univ : Set Word)
  have hR : IsCompact R := by
    unfold R
    exact isCompact_univ_pi fun n => (Set.finite_Iic (b n)).isCompact
  have hH : IsCompact H :=
    (hR.prod (Set.finite_Iic m).isCompact).prod isCompact_univ
  refine ⟨H ∩ L, fun _ hp => hLA hp.2, hH.inter_right hLc, ?_⟩
  let D : ℕ → Set State := fun
    | 0 => A \ L
    | 1 => {p | m < p.1.2}
    | n + 2 => {p | b n < p.1.1 n}
  have hD (n : ℕ) : μ (D n) ≤ e n := by
    match n with
    | 0 => exact hLerr.le
    | 1 => exact hm.le
    | n + 2 => exact (hb n).le
  have hcover : A \ (H ∩ L) ⊆ ⋃ n, D n := by
    intro p hp
    by_contra hn
    have hout (n : ℕ) : p ∉ D n :=
      fun h => hn (mem_iUnion.mpr ⟨n, h⟩)
    apply hp.2
    refine ⟨⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
    · intro n _
      change p.1.1 n ≤ b n
      exact le_of_not_gt (hout (n + 2))
    · change p.1.2 ≤ m
      exact le_of_not_gt (hout 1)
    · by_contra h
      exact hout 0 ⟨hp.1, h⟩
  calc
    μ (A \ (H ∩ L)) ≤ μ (⋃ n, D n) := measure_mono hcover
    _ ≤ ∑' n, μ (D n) := measure_iUnion_le D
    _ ≤ ∑' n, e n := ENNReal.tsum_le_tsum hD
    _ < η := hesum

private lemma tracking_compact_fibers {μ : Measure State} [IsProbabilityMeasure μ]
    {d : ℕ} {F : State → Fin d} (hF : Measurable F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Fin d → Set State, (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ F ⁻¹' {i}) ∧ μ.real (⋃ i, K i)ᶜ < δ := by
  let ε : ℝ := δ / ((d : ℝ) + 1)
  have hε : 0 < ε := by
    unfold ε
    positivity
  have he : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hex (i : Fin d) :
      ∃ K : Set State, K ⊆ F ⁻¹' {i} ∧ IsCompact K ∧
        μ ((F ⁻¹' {i}) \ K) < ENNReal.ofReal ε := by
    have hi : MeasurableSet (F ⁻¹' {i}) := hF (measurableSet_singleton i)
    exact tracking_exists_isCompact_sdiff_lt (μ := μ) hi he
  choose K hsub hcomp herr using hex
  refine ⟨K, hcomp, hsub, ?_⟩
  let D : Fin d → Set State := fun i => (F ⁻¹' {i}) \ K i
  have hcover : (⋃ i, K i)ᶜ ⊆ ⋃ i, D i := by
    intro p hp
    refine mem_iUnion.mpr ⟨F p, ?_⟩
    exact ⟨rfl, fun hk => hp (mem_iUnion.mpr ⟨F p, hk⟩)⟩
  have hsum : μ (⋃ i, K i)ᶜ ≤ (d : ℝ≥0∞) * ENNReal.ofReal ε := by
    calc
      μ (⋃ i, K i)ᶜ ≤ μ (⋃ i, D i) := measure_mono hcover
      _ ≤ ∑' i, μ (D i) := measure_iUnion_le D
      _ = ∑ i, μ (D i) := tsum_fintype _
      _ ≤ ∑ _i : Fin d, ENNReal.ofReal ε :=
        Finset.sum_le_sum (fun i _ => (herr i).le)
      _ = (d : ℝ≥0∞) * ENNReal.ofReal ε := by
        simp [nsmul_eq_mul]
  have hfinite : (d : ℝ≥0∞) * ENNReal.ofReal ε ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  calc
    μ.real (⋃ i, K i)ᶜ ≤ ((d : ℝ≥0∞) * ENNReal.ofReal ε).toReal :=
      ENNReal.toReal_mono hfinite hsum
    _ = (d : ℝ) * ε := by
      simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]
    _ < ((d : ℝ) + 1) * ε :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hε
    _ = δ := by
      rw [mul_comm]
      exact div_mul_cancel₀ δ (by positivity : (d : ℝ) + 1 ≠ 0)

theorem tracking_local {μ : Measure State} [IsProbabilityMeasure μ] {d : ℕ}
    {F : State → Fin d} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G : Set State) (B : ℕ), MeasurableSet G ∧ μ.real Gᶜ < δ ∧
      ∀ p ∈ G, ∀ q ∈ G, p.1.2 = q.1.2 → (∀ r ≤ B, p.1.1 r = q.1.1 r) →
        (∀ z : ℤ, |z| ≤ (B:ℤ) → p.2 z = q.2 z) → F p = F q := by
  obtain ⟨K, hcomp, hsub, hloss⟩ :=
    tracking_compact_fibers (μ := μ) hF hδ
  let G : Set State := ⋃ i, K i
  have hG : IsCompact G := isCompact_iUnion hcomp
  have hmem (p : State) (hp : p ∈ G) : p ∈ K (F p) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hfi : F p = i := hsub i hi
    rw [hfi]
    exact hi
  let C : Set (State × State) :=
    ⋃ ij : {ij : Fin d × Fin d // ij.1 ≠ ij.2},
      K ij.1.1 ×ˢ K ij.1.2
  have hC : IsCompact C := by
    unfold C
    exact isCompact_iUnion fun ij => (hcomp ij.1.1).prod (hcomp ij.1.2)
  have hne : ∀ x ∈ C, x.1 ≠ x.2 := by
    intro x hx heq
    obtain ⟨ij, hij⟩ := mem_iUnion.mp hx
    have hleft : F x.1 = ij.1.1 := hsub ij.1.1 hij.1
    have hright : F x.2 = ij.1.2 := hsub ij.1.2 hij.2
    exact ij.2 (hleft.symm.trans ((congrArg F heq).trans hright))
  obtain ⟨B, hB⟩ := tracking_compact_separation C hC hne
  refine ⟨G, B, hG.measurableSet, hloss, ?_⟩
  intro p hp q hq hh hr hw
  by_contra hpq
  refine hB p q ?_ hh hr hw
  exact mem_iUnion.mpr ⟨⟨(F p, F q), hpq⟩, hmem p hp, hmem q hq⟩

end StationaryWords.Shift
