-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words

@[expose] public section
noncomputable section

namespace StationaryWords.Words

open Filter MeasureTheory
open scoped Topology ENNReal

universe u

/-- Pointwise ergodic theorem, exactly as needed for either stationary sign of time.
Both conull sets used in 6.3 use positive test averages. -/
def claimStationaryTests : Prop :=
  ∀ {R : ℝ} (ν : Measure (Word R)) (f : C(Word R, ℂ)), Stationary (shift 1) ν →
    ∃ G : Set (Word R), MeasurableSet G ∧ G ∈ ae ν ∧
      ∀ z ∈ G, Converges (testSeq f z)


variable {R : ℝ} {k m : ℕ} {Y : Type u} [MeasurableSpace Y]

/-- Only a common pair of lengths and stationary limits is needed once γ is given. -/
def claimCompanionLaw : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] {k : ℕ} {R : ℝ} (X : Model k R Y)
    (B : Set Y) (γ : Measure (Word R)), 1 ≤ k → Integrated X B γ →
    Stationary (shift 1) γ ∧ ∃ (N : ℕ → ℕ) (γ' : Measure (Word R)),
      IntegratedAlong X B 1 N γ ∧ IntegratedAlong X B (-1) N γ' ∧ Stationary (shift 1) γ'

theorem companionLaw_of_integratedLimits (limits : claimIntegratedLimits.{u}) :
    claimCompanionLaw.{u} := by
  rintro Y _ k R X B γ _ ⟨N, hN⟩
  obtain ⟨hstat, j, γ', _, hfwd, hback, hstat'⟩ := (limits X B hN.1 hN.2.1).2 N γ hN
  exact ⟨hstat, N ∘ j, γ', hfwd, hback, hstat'⟩

/-- It suffices to supply almost sure convergence, even on an incomplete space. -/
theorem stationaryTests_of_ae
    (h : ∀ {R : ℝ} (ν : Measure (Word R)) (f : C(Word R, ℂ)), Stationary (shift 1) ν →
      ∀ᵐ z ∂ν, Converges (testSeq f z)) : claimStationaryTests := by
  intro R ν f hν
  obtain ⟨E, hsub, hm, he⟩ := exists_measurable_superset_of_null (ae_iff.mp (h ν f hν))
  refine ⟨Eᶜ, hm.compl, ?_, ?_⟩
  · rw [mem_ae_iff, compl_compl]
    exact he
  · intro z hz
    by_contra hn
    exact hz (hsub hn)

namespace Rank

lemma avg_le (x : Seq) (b : ℝ) (hb : 0 ≤ b) (hx : ∀ n, ‖x n‖ ≤ b) (N : ℕ) :
    ‖avg x N‖ ≤ b := by
  by_cases h : N = 0
  · simpa [avg, h] using hb
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < N)]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖x n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, b := Finset.sum_le_sum fun n _ => hx n
    _ = _ := by simp [Nat.card_Icc, mul_comm]

def tail (f : C(Word R, ℂ)) (z : Word R) (L : ℕ) : ℝ :=
  ⨆ N : Set.Ici L, ⨆ N' : Set.Ici L, ‖M f z N - M f z N'‖

lemma tail_nonneg (f : C(Word R, ℂ)) (z : Word R) (L : ℕ) : 0 ≤ tail f z L := by
  exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

lemma le_tail (f : C(Word R, ℂ)) (z : Word R) {L N N' : ℕ} (h : L ≤ N) (h' : L ≤ N') :
    ‖M f z N - M f z N'‖ ≤ tail f z L := by
  have hM (n : ℕ) : ‖M f z n‖ ≤ ‖f‖ :=
    avg_le _ _ (norm_nonneg f) (fun t => f.norm_coe_le_norm (shift t z)) n
  have bound (i j : ℕ) : ‖M f z i - M f z j‖ ≤ ‖f‖ + ‖f‖ :=
    (norm_sub_le _ _).trans (add_le_add (hM i) (hM j))
  unfold tail
  apply le_ciSup_of_le _ (⟨N, h⟩ : Set.Ici L)
  · exact le_ciSup_of_le ⟨‖f‖ + ‖f‖, by rintro _ ⟨j, rfl⟩; exact bound _ _⟩
      (⟨N', h'⟩ : Set.Ici L) le_rfl
  · refine ⟨‖f‖ + ‖f‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ciSup_le fun _ => bound _ _

lemma converges_of_osc_nonpos (f : C(Word R, ℂ)) (z : Word R) (h : osc f z ≤ 0) :
    Converges (testSeq f z) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hL : ∃ L, tail f z L < ε := by
    by_contra! h'
    have : ε ≤ osc f z := le_ciInf h'
    exact hε.not_ge (this.trans h)
  obtain ⟨L, hL⟩ := hL
  refine ⟨L, fun n hn n' hn' => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (le_tail f z hn hn') hL

/-- Even for an arbitrary base sigma algebra no measurable selection of starts is needed. -/
theorem oscillation_witness (X : Model k R Y) (B : Set Y) (hB : MeasurableSet B)
    (f : C(Word R, ℂ)) (h : ¬ ∀ᵐ y ∂X.μ.restrict B, Converges (testSeq f (X.word y))) :
    ∃ δ, Oscillates X B f δ := by
  by_contra hδ
  have hnull (n : ℕ) : ∀ᵐ y ∂X.μ, y ∈ B → osc f (X.word y) ≤ 1 / ((n : ℝ) + 1) := by
    rw [ae_iff]
    simp only [not_imp, not_le]
    exact nonpos_iff_eq_zero.mp (le_of_not_gt fun hpos => hδ ⟨_, by exact ⟨by positivity, hpos⟩⟩)
  apply h
  rw [ae_restrict_iff' hB]
  filter_upwards [ae_all_iff.mpr hnull] with y hy hyB
  apply converges_of_osc_nonpos
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact hn.not_ge (hy n hyB)

lemma dependence_coord (z : Grid k m R) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ¬ LinearIndependent ℂ (fun i => raw (z i))) :
    ApproxRelation (coord R) ε z := by
  obtain ⟨c, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun a => ‖c a‖) ⟨i, Finset.mem_univ _⟩
  have hj' : 0 < ‖c j‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi) (hj i (Finset.mem_univ i))
  refine ⟨fun a => c a / c j, ?_, ⟨j, ?_⟩, ?_⟩
  · intro a
    rw [norm_div, div_le_one hj']
    exact hj a (Finset.mem_univ a)
  · rw [norm_div, div_self hj'.ne']
  · intro n
    have hz : (∑ a, c a * raw (z a) n) = 0 := by
      simpa [Finset.sum_apply] using congrFun hsum n
    change ‖∑ a, c a / c j * raw (z a) (n + 0)‖ ≤ ε
    simp only [add_zero, div_mul_eq_mul_div, ← Finset.sum_div, hz, zero_div, norm_zero]
    exact hε

/-- Pass a single normalized coefficient vector to all shifted limits simultaneously. -/
theorem common_relation (f : C(Word R, ℂ)) (ε : ℝ) (z : ℕ → Grid k m R)
    (t : Vertex k m → ℕ → ℤ) (w : Vertex k m → Grid k m R)
    (hz : ∀ j, ApproxRelation f ε (z j))
    (hw : ∀ i, Tendsto (fun j => together (t i j) (z j)) atTop (𝓝 (w i))) :
    ∃ c : Vertex k m → ℂ, (∃ i, ‖c i‖ = 1) ∧
      ∀ i n, ‖∑ h, c h * f (shift n (w i h))‖ ≤ ε := by
  unfold ApproxRelation at hz
  choose c hc using hz
  let b : ℕ → Vertex k m → Disk 1 := fun j h =>
    ⟨c j h, by simpa [Metric.mem_closedBall] using (hc j).1 h⟩
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq b
  refine ⟨fun h => (a h : ℂ), ?_, ?_⟩
  · by_contra! h
    have he : ∀ᶠ j in atTop, ∀ i, ‖c (φ j) i‖ ≠ 1 := by
      apply eventually_all.mpr
      intro i
      have hlim : Tendsto (fun j => ‖c (φ j) i‖) atTop (𝓝 ‖(a i : ℂ)‖) :=
        (continuous_subtypeVal.continuousAt.tendsto.comp (tendsto_pi_nhds.mp ha i)).norm
      exact hlim.eventually (isOpen_ne.mem_nhds (h i))
    obtain ⟨j, hj⟩ := he.exists
    obtain ⟨i, hi⟩ := (hc (φ j)).2.1
    exact hj i hi
  · intro i n
    let g : (Vertex k m → Disk 1) × Grid k m R → ℝ :=
      fun p => ‖∑ h, (p.1 h : ℂ) * f (shift n (p.2 h))‖
    have hg : Continuous g := by
      unfold g shift
      fun_prop
    have hlim := (hg.tendsto (a, w i)).comp (ha.prodMk_nhds ((hw i).comp hφ.tendsto_atTop))
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro j
    have hs (h : Vertex k m) :
        shift n (together (t i (φ j)) (z (φ j)) h) =
          shift (t i (φ j) + n) (z (φ j) h) := by
      funext l
      simp [together, shift, add_assoc]
    change ‖∑ h, c (φ j) h * f (shift n (together (t i (φ j)) (z (φ j)) h))‖ ≤ ε
    simp only [hs]
    exact (hc (φ j)).2.2 _

lemma relation_avg (f : C(Word R, ℂ)) (ε : ℝ) (hε : 0 ≤ ε)
    (z : Grid k m R) (c : Vertex k m → ℂ)
    (h : ∀ n, ‖∑ j, c j * f (shift n (z j))‖ ≤ ε) (N : ℕ) :
    ‖∑ j, c j * M f (z j) N‖ ≤ ε := by
  have h' := avg_le (fun n => ∑ j, c j * f (shift n (z j))) ε hε h N
  simp only [M, avg, testSeq, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  exact h'

lemma other_terms_cauchy (f : C(Word R, ℂ)) (z : Grid k m R)
    (c : Vertex k m → ℂ) (i : Vertex k m)
    (h : ∀ j, j ≠ i → Converges (testSeq f (z j))) :
    CauchySeq (fun N => ∑ j ∈ Finset.univ.erase i, c j * M f (z j) N) := by
  have hl (j : Vertex k m) : ∃ a : ℂ, j ≠ i → Tendsto (M f (z j)) atTop (𝓝 a) := by
    by_cases hj : j = i
    · exact ⟨0, fun hne => (hne hj).elim⟩
    obtain ⟨a, ha⟩ := h j hj
    exact ⟨a, fun _ => ha⟩
  choose a ha using hl
  have ht : Tendsto (fun N => ∑ j ∈ Finset.univ.erase i, c j * M f (z j) N) atTop
      (𝓝 (∑ j ∈ Finset.univ.erase i, c j * a j)) :=
    tendsto_finsetSum _ fun j hj => tendsto_const_nhds.mul (ha j (Finset.mem_erase.mp hj).1)
  exact ht.cauchySeq

/-- The contribution of the convergent coordinates disappears in tail differences.
At a unit coefficient this leaves only the two errors of size ε. -/
theorem pivot_bound (f : C(Word R, ℂ)) (z : Grid k m R) (c : Vertex k m → ℂ)
    (i : Vertex k m) (hi : ‖c i‖ = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hrel : ∀ n, ‖∑ j, c j * f (shift n (z j))‖ ≤ ε)
    (hconv : ∀ j, j ≠ i → Converges (testSeq f (z j))) :
    osc f (z i) ≤ 2 * ε := by
  let u (N : ℕ) := ∑ j ∈ Finset.univ.erase i, c j * M f (z j) N
  let v (N : ℕ) := ∑ j, c j * M f (z j) N
  have hv (N : ℕ) : ‖v N‖ ≤ ε := relation_avg f ε hε z c hrel N
  have hv' (N : ℕ) : v N = c i * M f (z i) N + u N :=
    (Finset.add_sum_erase _ (fun j => c j * M f (z j) N) (Finset.mem_univ i)).symm
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨L, hL⟩ := Metric.cauchySeq_iff.mp (other_terms_cauchy f z c i hconv) η hη
  have hb : BddBelow (Set.range (tail f (z i))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact tail_nonneg _ _ _
  apply le_trans (ciInf_le hb L)
  apply ciSup_le
  intro N
  apply ciSup_le
  intro N'
  have he : c i * (M f (z i) N - M f (z i) N') = v N - v N' - (u N - u N') := by
    rw [hv', hv']
    ring
  have hu : ‖u N - u N'‖ < η := by
    rw [← dist_eq_norm]
    exact hL N N.property N' N'.property
  calc
    _ = ‖c i * (M f (z i) N - M f (z i) N')‖ := by rw [norm_mul, hi, one_mul]
    _ = ‖v N - v N' - (u N - u N')‖ := by rw [he]
    _ ≤ ‖v N - v N'‖ + ‖u N - u N'‖ := norm_sub_le _ _
    _ ≤ 2 * ε + η := by
      rw [two_mul]
      exact add_le_add ((norm_sub_le _ _).trans (add_le_add (hv _) (hv _))) hu.le

/-- The pivot configuration contradicts a common approximate relation on a conull set. -/
theorem exclude_pivot (f : C(Word R, ℂ)) {δ ε : ℝ} (hε : 0 < ε) (hlt : 2 * ε < δ)
    (κ : Measure (Grid k m R)) (G : Set (Word R))
    (hG : ∀ z ∈ G, Converges (testSeq f z))
    (hp : PivotWitnesses κ f δ G {z | ApproxRelation f ε z}) : False := by
  obtain ⟨z, t, w, hz, hw, _⟩ := hp
  obtain ⟨c, ⟨i, hi⟩, hrel⟩ :=
    common_relation f ε z t w (fun j => (hz j).2) (fun j => (hw j).1)
  have hb := pivot_bound f (w i) c i hi ε hε.le (hrel i)
    (fun j hj => hG _ ((hw i).2.2 j hj))
  exact (hw i).2.1.not_ge (hb.trans hlt.le)

/-- Test-function part of 6.4. The inputs are explicit statements on the same
disk, systems and measures as in the printed result. -/
theorem test_convergence
    (limits : claimCompanionLaw.{u}) (tests : claimStationaryTests) (pivots : claimPivots.{u})
    (X : Model k R Y) (B : Set Y) (γ : Measure (Word R)) (hk : 1 ≤ k)
    (hγ : Integrated X B γ) (f : C(Word R, ℂ))
    (h : ∀ ε : ℝ, 0 < ε → ∃ m, 2 ≤ m ∧ ∀ κ : Measure (Grid k m R),
      Coupling γ κ → ∀ᵐ z ∂κ, ApproxRelation f ε z) :
    ∀ᵐ y ∂X.μ.restrict B, Converges (testSeq f (X.word y)) := by
  obtain ⟨hstat, N, γ', hfwd, hback, hstat'⟩ := limits X B γ hk hγ
  by_contra hbad
  obtain ⟨δ, hδ⟩ := oscillation_witness X B hfwd.1 f hbad
  have hε : 0 < δ / 4 := div_pos hδ.1 (by norm_num)
  obtain ⟨m, hm, hall⟩ := h _ hε
  obtain ⟨κ, hκ, hp⟩ := pivots X B γ γ' N f δ hk hfwd hback hδ m hm
  obtain ⟨G, hG, ha, hg⟩ := tests γ f hstat
  obtain ⟨H, hH, hb, hh⟩ := tests γ' f hstat'
  have hw := hp G H hG hH ha hb {z | ApproxRelation f (δ / 4) z} (hall κ hκ)
  exact exclude_pivot f hε (by linarith [hδ.1]) κ (G ∪ H)
    (fun z hz => hz.elim (hg z) (hh z)) hw

end Rank

/-- Theorem 6.4 from Theorem 6.3, the integrated-law limits and pointwise ergodicity.
Companion and BoundedBirkhoff discharge the two analytic inputs in gridrank_from_pivots. -/
theorem gridrank_of_companion (limits : claimCompanionLaw.{u}) (tests : claimStationaryTests)
    (pivots : claimPivots.{u}) : claimGridrank.{u} := by
  intro Y _ k R X B γ hk hγ
  have ht := Rank.test_convergence limits tests pivots X B γ hk hγ
  refine ⟨ht, ?_⟩
  rintro ⟨m, hm, hdep⟩
  have hcoord := ht (coord R) (fun ε hε => ⟨m, hm, fun κ hκ =>
    (hdep κ hκ).mono fun z hz => Rank.dependence_coord z ε hε.le hz⟩)
  simpa only [coord_product] using hcoord

/-- Assembly using the integrated-law statement from the start of Section 6. -/
theorem gridrank_of_pivots (limits : claimIntegratedLimits.{u}) (tests : claimStationaryTests)
    (pivots : claimPivots.{u}) : claimGridrank.{u} :=
  gridrank_of_companion (companionLaw_of_integratedLimits limits) tests pivots

end StationaryWords.Words
