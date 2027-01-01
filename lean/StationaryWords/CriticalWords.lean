-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.CriticalPhase
public import StationaryWords.CriticalProcess
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Critical
open MeasureTheory Filter Topology
open scoped Classical

/-! A deterministic codebook for Lemma 4.1. A key names an inhabited
phase cell. Each table is a free choice of one bit per possible height. -/

private abbrev Code (j : ℕ) := Fin j → Fin (2^(2*j))

private def InhabitedCell (j : ℕ) (k : Code j) : Prop :=
  ∃ s, coherent s ∧ phaseCode j s = k

private abbrev Key (j : ℕ) := {k : Code j // InhabitedCell j k}
private abbrev Table (j : ℕ) := Fin (2^j) → Bool

private def representative {j : ℕ} (k : Key j) : Residues :=
  Classical.choose k.property

private theorem representative_spec {j : ℕ} (k : Key j) :
    coherent (representative k) ∧ phaseCode j (representative k) = k.val :=
  Classical.choose_spec k.property

private def index (j : ℕ) (z : ℤ) : Fin (2^j) :=
  ⟨z.toNat % 2^j, Nat.mod_lt _ (by positivity)⟩

private lemma read_index {g : Waves} (hg : Ramps g) (j t : ℕ) :
    ((index j (totalHeight g j t)).val : ℤ) = totalHeight g j t := by
  obtain ⟨hlo,hhi⟩ := height_range hg j t
  have h : (totalHeight g j t).toNat < 2^j := by
    have h' : totalHeight g j t < ((2^j : ℕ) : ℤ) := by exact_mod_cast hhi
    omega
  simp only [index, Nat.mod_eq_of_lt h, Int.toNat_of_nonneg hlo]

private def coded (g : Waves) (j : ℕ) (p : Table j × Key j) : Word :=
  fun n => p.1 (index j (totalHeight g j (representative p.2 j + n)))

private def words (g : Waves) (j : ℕ) : Finset Word :=
  Finset.univ.image (coded g j)

private theorem words_spec (g : Waves) (j : ℕ) :
    (words g j).card ≤ 2 ^ (2^j + 2*j^2 : ℕ) ∧
      ∀ w ∈ words g j, Function.Periodic w (period j) := by
  constructor
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod]
    have hk : Fintype.card (Key j) ≤ Fintype.card (Code j) :=
      Fintype.card_subtype_le _
    refine (Nat.mul_le_mul_left _ hk).trans ?_
    simp only [Table, Code, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, sq, mul_assoc]
  · intro w hw
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
    intro n
    unfold coded
    rw [← Nat.add_assoc, height_periodic (dvd_refl _)]

private def error (j : ℕ) : ℝ := 8 * (j:ℝ) / (2:ℝ)^j

private theorem error_limit : Tendsto error atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (j:ℝ)^1 / (2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  unfold error
  simpa [mul_div_assoc] using h.const_mul (8:ℝ)

-- Count on the prefix [0,P] to include the endpoint P observed by
-- mismatches. The extra sample costs at most a factor of two.
private theorem phase_error {g : Waves} (hg : Ramps g)
    {s t : Residues} (hs : coherent s) (ht : coherent t) {j : ℕ} (hj : 1 ≤ j)
    (he : phaseCode j s = phaseCode j t) (v w : Word)
    (hw : ∀ n ∈ Finset.Icc 1 (period j),
      totalHeight g j (s j+n) = totalHeight g j (t j+n) → v n = w n) :
    (mismatches v w (period j) : ℝ) ≤ error j * period j := by
  have h := phase_estimate hg hs ht hj (Nat.le_succ (period j)) he
  have h' := (div_le_iff₀ (by positivity : (0:ℝ) < ↑(period j+1 : ℕ))).mp h
  have hp : (↑(period j + 1 : ℕ) : ℝ) ≤ 2 * period j := by
    have := odometer_period_pos j
    exact_mod_cast (by omega : period j + 1 ≤ 2 * period j)
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (h'.trans ?_)
  · intro n hn
    obtain ⟨hn, hne⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2),
        fun h => hne (hw n hn h)⟩
  · refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    unfold error
    exact le_of_eq (by ring)

private theorem fits_words {g : Waves} (hg : Ramps g) {c : Increments ℤ} {j : ℕ}
    (hj : 1 ≤ j) (h : Fits g c j) (D : ℤ → Bool) :
    let v : Word := fun n => D (position c n)
    periodicWindow v (period j) (Nat.sqrt (period (j+1))) ∧
    ∃ w ∈ words g j, (mismatches v w (period j) : ℝ) ≤ error j * period j := by
  obtain ⟨a, ⟨s,hs,rfl⟩, ha⟩ := h
  let k : Key j := ⟨phaseCode j s, s, hs, rfl⟩
  let d : Table j := fun i => D ((i.val : ℤ) - totalHeight g j (s j))
  dsimp only
  constructor
  · intro n _ hn
    dsimp only
    rw [ha _ hn, ha n (by omega), ← Nat.add_assoc, height_periodic (dvd_refl _)]
  · refine ⟨coded g j (d,k), Finset.mem_image.mpr ⟨(d,k), Finset.mem_univ _, rfl⟩, ?_⟩
    obtain ⟨ht,he⟩ := representative_spec k
    refine phase_error hg hs ht hj he.symm _ _ ?_
    intro n hn hsame
    have htime := (Finset.mem_Icc.mp hn).2.trans (period_growth j)
    change D (position c n) =
      D (((index j (totalHeight g j (representative k j + n))).val : ℤ) - totalHeight g j (s j))
    rw [ha n htime, hsame, read_index hg]

theorem approximation_of_fits {g : Waves} (hg : Ramps g) {μ : WalkLaw}
    (h : ∀ᵐ c ∂μ, ∀ᶠ j in atTop, Fits g c j) : Approximation 2 μ := by
  refine ⟨words g, error, fun j => nested_periods (Nat.le_succ j), words_spec g,
    fun j => by unfold error; positivity, error_limit, ?_⟩
  filter_upwards [h] with c hc
  filter_upwards [hc, eventually_ge_atTop 1] with j hj hj'
  exact fits_words hg hj' hj

end StationaryWords.Walks.Critical
