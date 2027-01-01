-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.AtomicRecurrence
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset

theorem atomic_locality (f : Word → ℝ) (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℕ, ∀ x y : Word, (∀ i : ℤ, - (r : ℤ) ≤ i → i ≤ r → x i = y i) →
      |f x - f y| < ε := by
  let T (r : ℕ) : Set (Word × Word) :=
    {z | ε ≤ |f z.1 - f z.2|} ∩
    ⋂ i : ℤ, ⋂ (_ : - (r : ℤ) ≤ i), ⋂ (_ : i ≤ r), {z | z.1 i = z.2 i}
  have hc (r : ℕ) : IsClosed (T r) := by
    apply IsClosed.inter
    · exact isClosed_le continuous_const ((hf.comp continuous_fst).sub
        (hf.comp continuous_snd)).abs
    · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply i).comp continuous_fst)
          ((continuous_apply i).comp continuous_snd)
  have hd (r : ℕ) : T (r+1) ⊆ T r := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    simp only [Set.mem_iInter]
    have h := hz.2
    simp only [Set.mem_iInter] at h
    exact fun i hi hi' => h i (by omega) (by omega)
  by_contra! h
  have hn (r : ℕ) : (T r).Nonempty := by
    obtain ⟨x, y, hxy, hε⟩ := h r
    refine ⟨(x,y), hε, ?_⟩
    simp only [Set.mem_iInter]
    exact hxy
  obtain ⟨⟨x,y⟩, hxy⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hd hn (hc 0).isCompact hc
  have hxy' : x = y := by
    funext i
    have h1 := (Set.mem_iInter.mp hxy i.natAbs).2
    simp only [Set.mem_iInter] at h1
    exact h1 i (by omega) (by omega)
  have h0 : ε ≤ |f x - f y| := (Set.mem_iInter.mp hxy 0).1
  rw [hxy', sub_self, abs_zero] at h0
  exact he.not_ge h0

theorem atomic_window (f : Word → ℝ) (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x y : Word, (∀ i : ℕ, i < m →
      x ((i+1 : ℕ) : ℤ) = y ((i+1 : ℕ) : ℤ)) →
      |(∑ n ∈ Finset.range m, f (S^[n] x)) - ∑ n ∈ Finset.range m, f (S^[n] y)| ≤ ε*m := by
  obtain ⟨r, hr⟩ := atomic_locality f hf (ε/2) (half_pos he)
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let d := r+1
  have ht : ∀ᶠ m : ℕ in atTop, 2 * d * (2 * B) / (ε/2) ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ht, eventually_ge_atTop (2*d)] with m hm hm' x y hxy
  let g (n : ℕ) := f (S^[n] x) - f (S^[n] y)
  have hg (n : ℕ) : ‖g n‖ ≤ 2*B :=
    (norm_sub_le _ _).trans ((add_le_add (hb _ trivial) (hb _ trivial)).trans (by linarith))
  have hsum (b : ℕ) : ‖∑ i ∈ range d, g (b+i)‖ ≤ (d : ℝ) * (2*B) := by
    simpa [nsmul_eq_mul] using norm_sum_le_of_le (range d) (f := fun i => g (b+i))
      (n := fun _ => 2*B) (fun i _ => hg _)
  have hsum' : ‖∑ i ∈ range d, g i‖ ≤ (d : ℝ) * (2*B) := by simpa using hsum 0
  have hmid : ‖∑ i ∈ range (m-2*d), g (d+i)‖ ≤ (m : ℝ) * (ε/2) := by
    refine (norm_sum_le_of_le _ (n := fun _ => ε/2) ?_).trans ?_
    · intro i hi
      rw [Real.norm_eq_abs]
      refine (hr _ _ ?_).le
      intro k hk hk'
      rw [atomic_iterate, atomic_iterate]
      have hi' := mem_range.mp hi
      let j := ((d+i : ℕ) + k - 1 : ℤ).toNat
      have hd : d = r+1 := rfl
      have hj : j < m := by unfold j; omega
      rw [show ((d+i : ℕ) : ℤ) + k = ((j+1 : ℕ) : ℤ) by unfold j; omega]
      exact hxy j hj
    · rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m (2*d)) (by positivity)
  rw [← sum_sub_distrib, ← Real.norm_eq_abs]
  change ‖∑ i ∈ range m, g i‖ ≤ _
  have hsplit : (∑ i ∈ range m, g i) =
      (∑ i ∈ range d, g i) + (∑ i ∈ range (m-2*d), g (d+i)) +
        ∑ i ∈ range d, g (d+(m-2*d)+i) := by
    rw [← sum_range_add, ← sum_range_add, show d+(m-2*d)+d=m by omega]
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hsum' hmid)) (hsum _)).trans ?_)
  linarith [(div_le_iff₀ (half_pos he)).mp hm]

end StationaryWords.Shift
