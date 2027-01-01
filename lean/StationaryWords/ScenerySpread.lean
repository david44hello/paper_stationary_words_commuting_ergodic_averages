-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.ScenerySmall
@[expose] public section

noncomputable section
namespace StationaryWords.Walks.Scenery
open Set MeasureTheory Filter Topology

variable {μ : WalkLaw}

private lemma translate_average {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (ht : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n) atTop (𝓝 0))
    (s : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (n+s)) atTop (𝓝 0) := by
  have h := (ht.comp (tendsto_add_atTop_nat s)).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => hf _)) ?_ h
  filter_upwards [eventually_gt_atTop s] with N hN
  have hsub : ∑ n ∈ Finset.range N, f (n+s) ≤ ∑ n ∈ Finset.range (N+s), f n := by
    rw [Nat.add_comm N s, Finset.sum_range_add]
    simp only [Nat.add_comm s]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hf _)
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  simp only [Function.comp_apply, ← div_eq_inv_mul, Nat.cast_add, ← mul_div_assoc]
  rw [div_le_div_iff₀ hn (by positivity)]
  calc
    _ ≤ (∑ n ∈ Finset.range (N+s), f n) * ((N:ℝ) + N) :=
      mul_le_mul hsub (add_le_add le_rfl (Nat.cast_le.mpr hN.le)) (by positivity)
        (Finset.sum_nonneg fun _ _ => hf _)
    _ = _ := by ring

private lemma finite_choice {α : Type} (t : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ i n, 0 ≤ f i n)
    (ht : ∀ i, Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, f i n)
      atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∃ n, ∀ i ∈ t, f i n < δ := by
  have h := tendsto_finsetSum t (fun i _ => ht i)
  simp only [Finset.sum_const_zero, ← Finset.mul_sum] at h
  obtain ⟨N,hN,he⟩ := ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hd))).exists
  rw [Finset.sum_comm, ← div_eq_inv_mul, div_lt_iff₀ (by positivity)] at he
  by_contra! ha
  apply he.not_ge
  calc
    _ = ∑ _n ∈ Finset.range N, δ := by simp [mul_comm]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun n _ => ?_
      obtain ⟨i,hi,hδ⟩ := ha n
      exact hδ.trans (Finset.single_le_sum (f := fun k => f k n) (fun k _ => hf k n) hi)

theorem spread_of_small [IsProbabilityMeasure μ] (h : small μ) : spread μ := by
  intro m δ hδ L
  induction L with
  | zero => exact ⟨∅,Nat.zero_le _,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ L ih =>
    obtain ⟨t,ht,hs⟩ := ih
    let D := t ×ˢ (Finset.range (m+1) ×ˢ Finset.range (m+1))
    let f (i : ℕ × ℕ × ℕ) (n : ℕ) :=
      μ.real {c | position c (n+i.2.1) = position c (i.1+i.2.2)}
    have hv (i : ℕ × ℕ × ℕ) : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, f i n) atTop (𝓝 0) :=
      translate_average (fun _ => measureReal_nonneg) (h (i.1+i.2.2)) i.2.1
    obtain ⟨n,hn⟩ := finite_choice D f (fun _ _ => measureReal_nonneg) hv (lt_min hδ one_pos)
    have aux (j) (hj : j ∈ t) (r s : ℕ) (hr : r ≤ m) (hss : s ≤ m) :
        μ.real {c | position c (n+r) = position c (j+s)} < min δ 1 :=
      hn (j,r,s) (Finset.mem_product.mpr ⟨hj,Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), Finset.mem_range.mpr (Nat.lt_succ_of_le hss)⟩⟩)
    have hnt : n ∉ t := by
      intro hmem
      have hl := (lt_min_iff.mp (aux n hmem 0 0 (Nat.zero_le _) (Nat.zero_le _))).2
      simp at hl
    refine ⟨insert n t, by rw [Finset.card_insert_of_notMem hnt]; omega, ?_⟩
    intro j hj k hk hjk r hr s hs'
    by_cases h1 : j = n
    · subst j
      have hk' := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)
      exact (lt_min_iff.mp (aux k hk' r s hr hs')).1
    have hj' := (Finset.mem_insert.mp hj).resolve_left h1
    by_cases h2 : k = n
    · subst k
      simpa only [eq_comm] using (lt_min_iff.mp (aux j hj' s r hs' hr)).1
    exact hs j hj' k ((Finset.mem_insert.mp hk).resolve_left h2) hjk r hr s hs'

end StationaryWords.Walks.Scenery
