-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Layers

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

private theorem moving_split_visits {k : ℕ} (u : Path k) (j : ℕ)
    (F : Sites k) (p : ℕ) (hp : 0 < p) :
    ∃ G : Sites k, G.card ≤ ⌈(F.card : ℝ) / p⌉₊ ∧
      visits u j F ≤ p * visits u j G := by
  let e := Fintype.equivFin ↥F
  let idx : Site k → ℕ := fun v =>
    if hv : v ∈ F then (e ⟨v, hv⟩).val else 0
  have hidx (v : Site k) (hv : v ∈ F) :
      idx v = (e ⟨v, hv⟩).val := by
    simp only [idx, dite_eq_left hv]
  have hlt (v : Site k) (hv : v ∈ F) : idx v < F.card := by
    rw [hidx v hv]
    simpa only [Fintype.card_coe] using (e ⟨v, hv⟩).isLt
  have hinj (v w : Site k) (hv : v ∈ F) (hw : w ∈ F)
      (he : idx v = idx w) : v = w := by
    rw [hidx v hv, hidx w hw] at he
    have hsub : (⟨v, hv⟩ : ↥F) = ⟨w, hw⟩ := e.injective (Fin.ext he)
    exact congrArg Subtype.val hsub
  let G : ℕ → Sites k := fun r => F.filter fun v => idx v % p = r
  let N := ⌈(F.card : ℝ) / p⌉₊
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hN : F.card ≤ N * p := by
    have h : (F.card : ℝ) ≤ (N : ℝ) * p := by
      apply (div_le_iff₀ hpR).mp
      exact Nat.le_ceil _
    exact_mod_cast h
  have hsize (r : ℕ) : (G r).card ≤ N := by
    calc
      (G r).card ≤ (Finset.range N).card := by
        refine Finset.card_le_card_of_injOn (fun v => idx v / p) ?_ ?_
        · intro v hv
          change v ∈ G r at hv
          have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
          apply Finset.mem_range.mpr
          change idx v / p < N
          by_contra! h
          have hle : F.card ≤ idx v :=
            (hN.trans (Nat.mul_le_mul_right p h)).trans
              (Nat.div_mul_le_self (idx v) p)
          exact (hlt v hvF).not_ge hle
        · intro v hv w hw he
          change v ∈ G r at hv
          change w ∈ G r at hw
          change idx v / p = idx w / p at he
          have hv' := Finset.mem_filter.mp hv
          have hw' := Finset.mem_filter.mp hw
          apply hinj v w hv'.1 hw'.1
          calc
            idx v = idx v % p + p * (idx v / p) :=
              (Nat.mod_add_div (idx v) p).symm
            _ = idx w % p + p * (idx w / p) := by
              rw [hv'.2, hw'.2, he]
            _ = idx w := Nat.mod_add_div (idx w) p
      _ = N := Finset.card_range N
  have count (S : Sites k) :
      visits u j S = ∑ n ∈ block j, if u n ∈ S then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp [visits]
  have hsum : (∑ r ∈ Finset.range p, visits u j (G r)) = visits u j F := by
    simp only [count]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro n hn
    by_cases hv : u n ∈ F
    · rw [Finset.sum_eq_single (idx (u n) % p)]
      · simp [G, hv]
      · intro r hr hne
        simp [G, hv, Ne.symm hne]
      · intro h
        exact (h (Finset.mem_range.mpr (Nat.mod_lt _ hp))).elim
    · simp [G, hv]
  obtain ⟨r, hr, hmax⟩ :=
    Finset.exists_max_image (Finset.range p) (fun i => visits u j (G i))
      ⟨0, Finset.mem_range.mpr hp⟩
  refine ⟨G r, hsize r, ?_⟩
  calc
    visits u j F = ∑ i ∈ Finset.range p, visits u j (G i) := hsum.symm
    _ ≤ ∑ _i ∈ Finset.range p, visits u j (G r) := Finset.sum_le_sum hmax
    _ = p * visits u j (G r) := by simp

private theorem moving_occupation_div {k : ℕ} (u : Path k) (j : ℕ)
    {δ : ℝ} (hδ : δ ≤ 1) (p : ℕ) (hp : 0 < p) :
    occupation u j (δ / p) ≤ ⌈(occupation u j δ : ℝ) / p⌉₊ := by
  obtain ⟨F, hcard, hvisit⟩ := occupation_attained u j hδ
  obtain ⟨G, hsize, hshare⟩ := moving_split_visits u j F p hp
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hG : δ / (p : ℝ) * 2 ^ j ≤ (visits u j G : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpR, mul_comm (visits u j G : ℝ)]
    exact hvisit.trans (by exact_mod_cast hshare)
  have hocc : occupation u j (δ / p) ≤ G.card := by
    unfold occupation
    apply Nat.sInf_le
    exact ⟨G, rfl, hG⟩
  rw [hcard] at hsize
  exact hocc.trans hsize

private theorem moving_exp_bound (M L p : ℕ) {c : ℝ}
    (hp : 0 < (p : ℝ)) (hc : Real.log 2 ≤ (p : ℝ) * c)
    (hL : L ≤ ⌈(M : ℝ) / p⌉₊) :
    Real.exp (-c * (M : ℝ)) ≤ 2 * (1 / 2 : ℝ) ^ L := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : (L : ℝ) ≤ (⌈(M : ℝ) / p⌉₊ : ℝ) := by
    exact_mod_cast hL
  have hL' : (L : ℝ) ≤ (M : ℝ) / p + 1 :=
    hcast.trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) / p)).le
  have h₁ := mul_le_mul_of_nonneg_right hL' hlog.le
  have h₂ : (M : ℝ) / p * Real.log 2 ≤ (M : ℝ) * c := by
    calc
      (M : ℝ) / p * Real.log 2 ≤ (M : ℝ) / p * ((p : ℝ) * c) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (M : ℝ) * c := by
        rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  calc
    Real.exp (-c * (M : ℝ)) ≤
        Real.exp (Real.log 2 + (L : ℝ) * (-Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      linarith only [h₁, h₂]
    _ = 2 * (1 / 2 : ℝ) ^ L := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

theorem moving_exponential {k : ℕ} (u : Path k) (hu : HeavyVisits u)
    {δ c : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hc : 0 < c) :
    Summable (fun j => Real.exp (-c * (occupation u j δ : ℝ))) := by
  obtain ⟨p, hp⟩ := exists_nat_gt (Real.log 2 / c)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpR : 0 < (p : ℝ) := lt_trans (div_pos hlog hc) hp
  have hpN : 0 < p := by exact_mod_cast hpR
  have hp1 : (1 : ℝ) ≤ p := by
    exact_mod_cast (show 1 ≤ p from hpN)
  have hpc : Real.log 2 ≤ (p : ℝ) * c :=
    ((div_lt_iff₀ hc).mp hp).le
  have hsmall : δ / (p : ℝ) < 1 := by
    apply (div_lt_iff₀ hpR).mpr
    rw [one_mul]
    exact hδ'.trans_le hp1
  have hs := (hu (δ / p) (div_pos hδ hpR) hsmall).mul_left (2 : ℝ)
  refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) ?_ hs
  intro j
  exact moving_exp_bound (occupation u j δ) (occupation u j (δ / p)) p
    hpR hpc (moving_occupation_div u j hδ'.le p hpN)

end StationaryWords.Fields
