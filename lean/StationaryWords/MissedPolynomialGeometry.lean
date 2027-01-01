-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory Filter
open scoped ENNReal Topology

private lemma missed_vertex_diag {k : ℕ} (u : Site k) (m : ℤ) (i : Fin k) :
    vertex u m i i = u i + m := by
  simp [vertex, axis]

private lemma missed_vertex_off {k : ℕ} (u : Site k) (m : ℤ)
    {i j : Fin k} (h : i ≠ j) :
    vertex u m j i = u i := by
  simp [vertex, axis, Pi.single_eq_of_ne h]

private lemma missed_eval_rigid (P Q : Polynomial ℤ) :
    ∀ᶠ n : ℕ in atTop, P.eval (n : ℤ) = Q.eval (n : ℤ) → P = Q := by
  by_cases h : P = Q
  · exact Filter.Eventually.of_forall fun _ _ => h
  have hne : P - Q ≠ 0 := sub_ne_zero.mpr h
  let S := (P - Q).roots.toFinset
  filter_upwards [eventually_gt_atTop (S.sup Int.toNat)] with n hn
  intro he
  have hr : (n : ℤ) ∈ S := by
    change (n : ℤ) ∈ (P - Q).roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    change (P - Q).eval (n : ℤ) = 0
    rw [Polynomial.eval_sub, he, sub_self]
  have hle : (n : ℤ).toNat ≤ S.sup Int.toNat :=
    Finset.le_sup (f := Int.toNat) hr
  exact (not_le_of_gt hn (by simpa using hle)).elim

private lemma missed_align {k : ℕ} (hk : 3 ≤ k) (v : Fin k → Site k)
    (hsep : ∀ i j, i ≠ j → v i i ≠ v j i)
    (w : Site k) (m : ℤ) (hm : m ≠ 0)
    (he : Finset.univ.image v = corner w m) :
    ∀ i, v i = vertex w m i := by
  unfold corner at he
  intro i
  have hi : v i i ≠ w i := by
    intro hi
    have hv : ∀ a : Fin k, i ≠ a → vertex w m a = v i := by
      intro a ha
      have ht : vertex w m a ∈ Finset.univ.image v := by
        rw [he]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht
      have hij : i = j := by
        by_contra hij
        apply hsep i j hij
        rw [hj, missed_vertex_off w m ha, hi]
      subst j
      exact hj.symm
    obtain ⟨a, c, ha, hc, hac⟩ := two_other_indices hk i
    exact hac (vertex_injective w hm ((hv a ha).trans (hv c hc).symm))
  have ht : v i ∈ Finset.univ.image (vertex w m) := by
    rw [← he]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ht
  by_cases h : i = a
  · subst a
    exact ha.symm
  · exact (hi (by rw [← ha, missed_vertex_off w m h])).elim

theorem missed_polynomial_geometry {k q : ℕ} (hk : 3 ≤ k) (hq : k ≤ q)
    (b : Lines k) (p : Fin k → Polynomial ℤ) (hp : ∀ i, 0 < (p i).natDegree)
    (hne : ¬ CommonPolynomial b p) :
    let v := fun (n : ℕ) (i : Fin k) => vertex (b i) ((p i).eval n) i
    ∃ L : ℕ, ∀ n : ℕ, L < n →
      Function.Injective (v n) ∧ ¬ IsCorner q (Finset.univ.image (v n)) := by
  intro v
  have hother : ∀ i : Fin k, ∃ j : Fin k, i ≠ j := by
    intro i
    obtain ⟨j, _, hij, _, _⟩ := two_other_indices hk i
    exact ⟨j, hij⟩
  choose j hj using hother
  let u : Site k := fun i => b (j i) i
  let R : Fin k → Polynomial ℤ := fun i => p i + Polynomial.C (b i i - u i)
  let a : Fin k := ⟨0, by omega⟩
  have hsep : ∀ᶠ n : ℕ in atTop, ∀ i l : Fin k, i ≠ l → v n i i ≠ v n l i := by
    refine Filter.eventually_all.mpr ?_
    intro i
    refine Filter.eventually_all.mpr ?_
    intro l
    filter_upwards [missed_eval_rigid (p i) (Polynomial.C (b l i - b i i))] with n hn
    intro hil he
    change vertex (b i) ((p i).eval (n : ℤ)) i i =
      vertex (b l) ((p l).eval (n : ℤ)) l i at he
    rw [missed_vertex_diag, missed_vertex_off _ _ hil] at he
    have hpC : p i = Polynomial.C (b l i - b i i) := by
      apply hn
      rw [Polynomial.eval_C]
      omega
    have hd := hp i
    rw [hpC, Polynomial.natDegree_C] at hd
    exact (Nat.lt_irrefl 0) hd
  have hrigid : ∀ᶠ n : ℕ in atTop, ∀ i : Fin k,
      (R i).eval (n : ℤ) = (R a).eval (n : ℤ) → R i = R a :=
    Filter.eventually_all.mpr fun i => missed_eval_rigid (R i) (R a)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hsep.and hrigid)
  refine ⟨L, ?_⟩
  intro n hn
  obtain ⟨hs, hr⟩ := hL n hn.le
  constructor
  · intro i l he
    by_contra hil
    exact hs i l hil (congrFun he i)
  · rintro ⟨w, m, hm, he⟩
    have hmatch := missed_align hk (v n) hs w m (allowed_ne_zero (hk.trans hq) hm) he
    have huw : u = w := by
      funext i
      have h := congrFun (hmatch (j i)) i
      change vertex (b (j i)) ((p (j i)).eval (n : ℤ)) (j i) i =
        vertex w m (j i) i at h
      rw [missed_vertex_off _ _ (hj i), missed_vertex_off _ _ (hj i)] at h
      exact h
    subst w
    have heval : ∀ i : Fin k, (R i).eval (n : ℤ) = m := by
      intro i
      have hd := congrFun (hmatch i) i
      change vertex (b i) ((p i).eval (n : ℤ)) i i = vertex u m i i at hd
      rw [missed_vertex_diag, missed_vertex_diag] at hd
      simp only [R, Polynomial.eval_add, Polynomial.eval_C]
      omega
    apply hne
    refine ⟨u, R a, ?_⟩
    intro i t
    have hR : R i = R a := hr i ((heval i).trans (heval a).symm)
    rw [← hR]
    funext l
    by_cases hli : l = i
    · subst l
      rw [missed_vertex_diag, missed_vertex_diag]
      simp only [R, Polynomial.eval_add, Polynomial.eval_C]
      omega
    · rw [missed_vertex_off _ _ hli, missed_vertex_off _ _ hli]
      have hf := congrFun (hmatch i) l
      change vertex (b i) ((p i).eval (n : ℤ)) i l = vertex u m i l at hf
      rw [missed_vertex_off _ _ hli, missed_vertex_off _ _ hli] at hf
      exact hf

end StationaryWords.Fields
