-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Moving

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology ComplexConjugate

variable {k q : ℕ}

namespace LocalReturns
/-! The shift by n moves the origin to the current walk position.
Positive times are used for returns and time zero is permitted as the
origin of a forward count. -/

@[fun_prop] theorem measurable_walk (n : ℕ) :
    Measurable (fun c : Increments k => walk c n) := by
  unfold walk
  fun_prop

@[fun_prop] theorem measurable_returns (N : ℕ) :
    Measurable (fun c : Increments k => returns c N) := by
  have he (c : Increments k) : returns c N =
      ∑ n ∈ Finset.Icc 1 N, if walk c n = 0 then (1 : ℕ) else 0 := by
    simp [returns]
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun n _ =>
    Measurable.ite ((measurable_walk n) (measurableSet_singleton _))
      measurable_const measurable_const

theorem walk_inLayer (c : Increments k) (hc : ∀ j, layer (c j) = 0) :
    InLayer (walk c) := by
  intro n _
  simp only [walk, layer, Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => hc _

theorem next_iterate (c : Increments k) (n : ℕ) (j : ℤ) :
    (next^[n] c) j = c (j + n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', next, ih]
    congr 1
    omega

theorem walk_add (c : Increments k) (n a : ℕ) :
    walk c (n + a) = walk c n + walk (next^[n] c) a := by
  simp only [walk, Finset.sum_range_add, next_iterate, Nat.cast_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]

theorem returns_iff (c : Increments k) (n m : ℕ) (h : n ≤ m) :
    walk (next^[n] c) (m - n) = 0 ↔ walk c m = walk c n := by
  have he := walk_add c n (m-n)
  rw [Nat.add_sub_of_le h] at he
  rw [he, add_eq_left]

theorem block_pos {j n : ℕ} (hn : n ∈ block j) : 0 < n :=
  lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hn).1

/-- A finite set in a block all of whose visits after n are to the
same position. The extra one allows the visit at n itself. -/
theorem forward_bound (c : Increments k) (j n : ℕ) (hn : n ∈ block j)
    (S : Finset ℕ) (hS : S ⊆ block j)
    (h : ∀ m ∈ S, n ≤ m ∧ walk c m = walk c n) :
    S.card ≤ 1 + returns (next^[n] c) (2 ^ j) := by
  let A := (Finset.Icc 1 (2 ^ j)).filter fun a => walk (next^[n] c) a = 0
  calc
    S.card ≤ (insert 0 A).card := by
      refine Finset.card_le_card_of_injOn (fun m => m - n) ?_ ?_
      · intro m hm
        obtain ⟨hle, he⟩ := h m hm
        by_cases hnm : m = n
        · simp [hnm]
        have hleft := (Finset.mem_Ico.mp hn).1
        have hright := (Finset.mem_Ico.mp (hS hm)).2
        rw [pow_succ] at hright
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr (by change 1 ≤ m - n ∧ m - n ≤ 2 ^ j; omega),
           (returns_iff c n m hle).mpr he⟩))
      · intro m hm b hb he
        change m - n = b - n at he
        have := (h m hm).1
        have := (h b hb).1
        omega
    _ ≤ A.card + 1 := Finset.card_insert_le _ _
    _ = 1 + returns (next^[n] c) (2 ^ j) := Nat.add_comm _ _

theorem finite_dyadic (c : Increments k)
    (hf : {n : ℕ | 0 < n ∧ walk c n = 0}.Finite) : DyadicReturns c := by
  let F := hf.toFinset
  have hb (N) : returns c N ≤ F.card := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hN, he⟩ := Finset.mem_filter.mp hn
    exact hf.mem_toFinset.mpr ⟨(Finset.mem_Icc.mp hN).1, he⟩
  unfold DyadicReturns
  have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun j => mul_le_mul_of_nonneg_left (by exact_mod_cast hb (2 ^ (j+1))) (by positivity))
    (((summable_nat_add_iff 1).mpr hs).mul_right (F.card : ℝ))

theorem measurable_moving (n : ℕ) :
    Measurable (fun x : Increments k × Field k => Y (walk x.1 n) n x.2) := by
  have h : Measurable (fun t : Field k × Site k => Y t.2 n t.1) :=
    measurable_from_prod_countable_left (fun v => measurable_X (corner v n))
  exact h.comp (measurable_snd.prodMk ((measurable_walk n).comp measurable_fst))

theorem cancels_prod {ρ : Measure (Increments k)} {μ : Law k} [IsProbabilityMeasure μ]
    (a : ℕ → ℂ) (h : ∀ᵐ c ∂ρ, ∀ᵐ y ∂μ, Cancels a (walk c) y) :
    ∀ᵐ x ∂ρ.prod μ, Cancels a (walk x.1) x.2 := by
  apply (Measure.ae_prod_iff_ae_ae _).mpr h
  apply measurableSet_tendsto (l := atTop) (𝓝 0)
    (f := fun N (x : Increments k × Field k) => movingAvg a (walk x.1) x.2 N)
  intro N
  unfold movingAvg avg
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_moving i))

/-- Maximal ergodic inequality for the number of exceptional origins
in a prefix. The shift need only preserve the probability measure. -/
private theorem maximal {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {T : Ω → Ω} (ht : MeasurePreserving T ρ ρ)
    (A : Set Ω) (hA : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ρ.real {x | ¬ ∀ N : ℕ,
      (((Finset.range N).filter fun i => T^[i] x ∉ A).card : ℝ) ≤ ε * N} ≤ ρ.real Aᶜ / ε := by
  let f := Aᶜ.indicator (fun _ => (1 : ℝ))
  let g := f - fun _ => ε
  let E := {x | 0 < birkhoffSumSup T g x}
  have hf : Integrable f ρ := (integrable_const _).indicator hA.compl
  have hmax : 0 ≤ ∫ x in E, f x - ε ∂ρ :=
    setIntegral_birkhoffSumSup_nonneg ρ ht (hf.sub (integrable_const _))
  rw [integral_sub hf.integrableOn (integrable_const ε), setIntegral_const, smul_eq_mul,
    sub_nonneg] at hmax
  have hle : ρ.real E * ε ≤ ρ.real Aᶜ := by
    refine hmax.trans ((setIntegral_le_integral hf ?_).trans ?_)
    · filter_upwards with x
      simp only [f, Set.indicator, Pi.zero_apply]
      split <;> norm_num
    · simp only [f, integral_indicator_const _ hA.compl, smul_eq_mul, mul_one, le_refl]
  refine (measureReal_mono ?_).trans ((le_div_iff₀ he).mpr hle)
  intro x hx
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨N, hN⟩ := hx
  change 0 < birkhoffSumSup T g x
  rw [birkhoffSumSup]
  refine lt_iSup_iff.mpr ⟨N, EReal.coe_pos.mpr ?_⟩
  rw [show g = f - (fun _ => ε) from rfl, birkhoffSum_sub_apply, sub_pos]
  have heq : birkhoffSum T f N x =
      (((Finset.range N).filter fun i => T^[i] x ∉ A).card : ℝ) := by
    rw [birkhoffSum, ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : T^[i] x ∈ A <;> simp [f, hi]
  rw [heq]
  simpa only [birkhoffSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hN

/-- A single cutoff controls every prefix, with the cutoff allowed to
depend on the path and tolerance. Apply the maximal inequality to an
increasing exhaustion by good sets, then take countably many tolerances. -/
theorem uniform_good {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {T : Ω → Ω} (ht : MeasurePreserving T ρ ρ)
    (G : ℕ → Set Ω) (hm : ∀ K, MeasurableSet (G K)) (hmono : Monotone G)
    (hfull : ∀ᵐ x ∂ρ, ∃ K, x ∈ G K) :
    ∀ᵐ x ∂ρ, ∀ ε : ℝ, 0 < ε → ∃ K, ∀ N : ℕ,
      (((Finset.range N).filter fun n => T^[n] x ∉ G K).card : ℝ) ≤ ε * N := by
  let A (K : ℕ) := (G K)ᶜ
  have hA : ρ (⋂ K, A K) = 0 := by
    rw [ae_iff] at hfull
    convert hfull using 2
    ext x
    simp [A]
  have htA : Tendsto (fun K => ρ.real (A K)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ρ) (s := A)
      (fun K => (hm K).compl.nullMeasurableSet)
      (fun _ _ h => Set.compl_subset_compl.mpr (hmono h)) ⟨0, measure_ne_top _ _⟩
    rw [hA] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hε (ε : ℝ) (he : 0 < ε) :
      ∀ᵐ x ∂ρ, ∃ K, ∀ N : ℕ,
        (((Finset.range N).filter fun n => T^[n] x ∉ G K).card : ℝ) ≤ ε * N := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    have hl := htA.div_const ε
    rw [zero_div] at hl
    apply ge_of_tendsto hl
    filter_upwards with K
    refine (measureReal_mono ?_).trans (maximal ht _ (hm K) he)
    exact fun x hx h => hx ⟨K, h⟩
  have hc := ae_all_iff.mpr (fun m : ℕ => hε (1 / (m + 1)) (by positivity))
  filter_upwards [hc] with x hx
  intro ε he
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt he
  obtain ⟨K, hK⟩ := hx m
  exact ⟨K, fun N => (hK N).trans (mul_le_mul_of_nonneg_right hm'.le (by positivity))⟩

end LocalReturns

end StationaryWords.Fields
