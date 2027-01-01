-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Paths
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

theorem atomic_support_point (a : Word) (ν : Law) (hν : Stationary ν)
    (hK : K ν ⊆ closure (Set.range fun n : ℕ => S^[n] a))
    (hr : ∀ j : ℕ, ∃ M : ℕ, ∀ b : ℕ, ∃ k ≤ M,
      ∀ i : ℕ, i < j → (S^[b+k] a) ((i+1 : ℕ) : ℤ) = a ((i+1 : ℕ) : ℤ)) :
    ∃ z ∈ K ν, ∀ i : ℕ, z ((i+1 : ℕ) : ℤ) = a ((i+1 : ℕ) : ℤ) := by
  have hclosed : IsClosed (K ν) := by
    unfold K
    exact (ν : Measure Word).isClosed_support
  have hsupport : ∀ᵐ x ∂(ν : Measure Word), x ∈ K ν := by
    unfold K
    exact (ν : Measure Word).support_mem_ae
  unfold Stationary at hν
  have hfull : ∀ᵐ x ∂(ν : Measure Word), ∀ n : ℕ, S^[n] x ∈ K ν := by
    refine ae_all_iff.mpr fun n => ?_
    exact (hν.iterate n).quasiMeasurePreserving.ae hsupport
  obtain ⟨x, hx⟩ := hfull.exists
  let C : ℕ → Set Word := fun j =>
    {z | ∀ i : ℕ, i < j → z ((i+1 : ℕ) : ℤ) = a ((i+1 : ℕ) : ℤ)}
  have hC (j : ℕ) : IsClosed (C j) := by
    have he : C j = ⋂ i : ℕ, ⋂ (_ : i < j),
        {z : Word | z ((i+1 : ℕ) : ℤ) = a ((i+1 : ℕ) : ℤ)} := by
      ext z
      simp only [C, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [he]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    have hev : Continuous (fun z : Word => z ((i+1 : ℕ) : ℤ)) :=
      continuous_apply _
    exact isClosed_eq hev continuous_const
  have hmatch (j : ℕ) : ∃ z ∈ K ν, z ∈ C j := by
    obtain ⟨M, hM⟩ := hr j
    let U : Set Word := ⋃ k : Fin (M + 1), (S^[k.val]) ⁻¹' C j
    have hU : IsClosed U := by
      unfold U
      exact isClosed_iUnion_of_finite fun k =>
        (hC j).preimage (continuous_S.iterate k.val)
    have hsub : Set.range (fun n : ℕ => S^[n] a) ⊆ U := by
      rintro _ ⟨b, rfl⟩
      obtain ⟨k, hk, hka⟩ := hM b
      refine Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
      change S^[k] (S^[b] a) ∈ C j
      rw [← Function.iterate_add_apply, Nat.add_comm k b]
      exact hka
    have hxK : x ∈ K ν := hx 0
    have hxU : x ∈ U := closure_minimal hsub hU (hK hxK)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxU
    exact ⟨S^[k.val] x, hx k.val, hk⟩
  choose u hu hv using hmatch
  have hcompact : IsCompact (K ν) := hclosed.isCompact
  obtain ⟨z, hz, φ, hφ, ht⟩ := hcompact.tendsto_subseq hu
  refine ⟨z, hz, fun i => ?_⟩
  have hzi : z ∈ C (i + 1) := by
    apply (hC (i + 1)).mem_of_tendsto ht
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    change u (φ n) ∈ C (i + 1)
    intro l hl
    exact hv (φ n) l (lt_of_lt_of_le hl (hn.trans (hφ.id_le n)))
  exact hzi i (Nat.lt_succ_self i)

end StationaryWords.Shift
