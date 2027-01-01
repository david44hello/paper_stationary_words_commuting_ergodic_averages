-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Layers

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

variable {k : ℕ}

private def moving_count (u : Path k) (j : ℕ) (v : Site k) : ℝ :=
  (((block j).filter fun n => u n = v).card : ℝ)

private theorem moving_count_sum (u : Path k) (j : ℕ) (F : Sites k) :
    (∑ v ∈ F, moving_count u j v) = (visits u j F : ℝ) := by
  have hs (P : ℕ → Prop) [DecidablePred P] :
      (((block j).filter P).card : ℝ) =
        ∑ n ∈ block j, if P n then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  unfold moving_count visits
  simp only [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro n _
  simp

private theorem moving_count_total (u : Path k) (j : ℕ) :
    (∑ v ∈ (block j).image u, moving_count u j v) = (2 : ℝ) ^ j := by
  have h : ((block j).filter fun n => u n ∈ (block j).image u) = block j := by
    ext n
    rw [Finset.mem_filter]
    exact ⟨fun hn => hn.1, fun hn => ⟨hn, Finset.mem_image_of_mem u hn⟩⟩
  rw [moving_count_sum, visits, h, block_card]
  simp

private theorem moving_image_card_pos (u : Path k) (j : ℕ) :
    0 < (((block j).image u).card : ℝ) := by
  have hb : 0 < (block j).card := by
    rw [block_card]
    positivity
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hb
  have hp : 0 < ((block j).image u).card :=
    Finset.card_pos.mpr ⟨u n, Finset.mem_image_of_mem u hn⟩
  exact_mod_cast hp

private theorem moving_best_subset {α : Type*} [DecidableEq α]
    (S : Finset α) (w : α → ℝ) (n : ℕ) (hn : n ≤ S.card) :
    ∃ T : Finset α, T.card = n ∧
      (T.card : ℝ) * (∑ x ∈ S, w x) ≤ (S.card : ℝ) * (∑ x ∈ T, w x) := by
  have hne : (S.powersetCard n).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hn
  obtain ⟨T, hT, hmax⟩ :=
    (S.powersetCard n).exists_max_image (fun R => ∑ x ∈ R, w x) hne
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
  have horder : ∀ i ∈ T, ∀ j ∈ S \ T, w j ≤ w i := by
    intro i hi j hj
    obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
    have hj' : j ∉ T.erase i := fun h => hjt (Finset.mem_of_mem_erase h)
    have hmem : insert j (T.erase i) ∈ S.powersetCard n := by
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hjs
        · exact hsub (Finset.mem_of_mem_erase hx)
      · rw [Finset.card_insert_of_notMem hj', Finset.card_erase_add_one hi, hcard]
    have hm := hmax _ hmem
    change (∑ x ∈ insert j (T.erase i), w x) ≤ ∑ x ∈ T, w x at hm
    rw [Finset.sum_insert hj'] at hm
    have he := Finset.add_sum_erase T w hi
    linarith only [hm, he]
  have hcross :
      (∑ j ∈ S \ T, (T.card : ℝ) * w j) ≤
        ∑ _j ∈ S \ T, ∑ i ∈ T, w i := by
    refine Finset.sum_le_sum ?_
    intro j hj
    calc
      (T.card : ℝ) * w j = ∑ _i ∈ T, w j := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, w i := Finset.sum_le_sum fun i hi => horder i hi j hj
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hcross
  have hs : (∑ x ∈ S \ T, w x) + (∑ x ∈ T, w x) = ∑ x ∈ S, w x :=
    Finset.sum_sdiff hsub
  have hones : (∑ _x ∈ S \ T, (1 : ℝ)) + (∑ _x ∈ T, (1 : ℝ)) =
      ∑ _x ∈ S, (1 : ℝ) :=
    Finset.sum_sdiff hsub
  have hcount : ((S \ T).card : ℝ) + (T.card : ℝ) = (S.card : ℝ) := by
    simpa using hones
  refine ⟨T, hcard, ?_⟩
  rw [← hs, ← hcount, mul_add, add_mul]
  exact add_le_add hcross le_rfl

private theorem moving_occupation_upper (u : Path k) (j : ℕ)
    {δ : ℝ} (hδ : δ < 1) :
    occupation u j δ ≤ ⌈δ * (((block j).image u).card : ℝ)⌉₊ := by
  let S := (block j).image u
  have hm : 0 < (S.card : ℝ) := moving_image_card_pos u j
  have hn : ⌈δ * (S.card : ℝ)⌉₊ ≤ S.card := by
    apply Nat.ceil_le.mpr
    simpa using mul_le_mul_of_nonneg_right hδ.le hm.le
  obtain ⟨T, hT, hmax⟩ :=
    moving_best_subset S (moving_count u j) ⌈δ * (S.card : ℝ)⌉₊ hn
  have htotal : (∑ v ∈ S, moving_count u j v) = (2 : ℝ) ^ j :=
    moving_count_total u j
  rw [htotal, moving_count_sum] at hmax
  have hsize : δ * (S.card : ℝ) ≤ (T.card : ℝ) := by
    rw [hT]
    exact Nat.le_ceil _
  have hv : δ * 2 ^ j ≤ (visits u j T : ℝ) := by
    by_contra! hlt
    have hstrict := mul_lt_mul_of_pos_left hlt hm
    have hscaled := mul_le_mul_of_nonneg_right hsize
      (show 0 ≤ (2 : ℝ) ^ j by positivity)
    linarith only [hstrict, hscaled, hmax]
  unfold occupation
  apply Nat.sInf_le
  exact ⟨T, hT, hv⟩

private theorem moving_count_compare {u : Path k} (hu : EvenBlocks u)
    (j : ℕ) (v w : Site k) (hw : w ∈ (block j).image u) :
    moving_count u j v ≤ 2 * moving_count u j w := by
  have hwpos : 0 < ((block j).filter fun n => u n = w).card := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hw
    exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, he⟩⟩
  have hnat : ((block j).filter fun n => u n = v).card ≤
      2 * ((block j).filter fun n => u n = w).card := by
    by_cases hv : 0 < ((block j).filter fun n => u n = v).card
    · obtain ⟨n, hn⟩ := Finset.card_pos.mp hv
      obtain ⟨hnb, hnv⟩ := Finset.mem_filter.mp hn
      have hvm : v ∈ (block j).image u := Finset.mem_image.mpr ⟨n, hnb, hnv⟩
      have hbal := hu j v hvm w hw
      omega
    · omega
  unfold moving_count
  exact_mod_cast hnat

private theorem moving_count_bound {u : Path k} (hu : EvenBlocks u)
    (j : ℕ) (v : Site k) :
    (((block j).image u).card : ℝ) * moving_count u j v ≤ 2 * (2 : ℝ) ^ j := by
  calc
    (((block j).image u).card : ℝ) * moving_count u j v =
        ∑ _w ∈ (block j).image u, moving_count u j v := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ (block j).image u, 2 * moving_count u j w :=
      Finset.sum_le_sum fun w hw => moving_count_compare hu j v w hw
    _ = 2 * (2 : ℝ) ^ j := by
      rw [← Finset.mul_sum, moving_count_total]

private theorem moving_occupation_lower {u : Path k} (hu : EvenBlocks u)
    (j : ℕ) {δ : ℝ} (hδ : δ < 1) :
    δ * (((block j).image u).card : ℝ) / 2 ≤ (occupation u j δ : ℝ) := by
  obtain ⟨F, hF, hv⟩ := occupation_attained u j hδ.le
  let m := ((block j).image u).card
  have hbound : (m : ℝ) * (δ * 2 ^ j) ≤
      (occupation u j δ : ℝ) * (2 * (2 : ℝ) ^ j) := by
    calc
      (m : ℝ) * (δ * 2 ^ j) ≤ (m : ℝ) * (visits u j F : ℝ) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = ∑ v ∈ F, (m : ℝ) * moving_count u j v := by
        rw [← Finset.mul_sum, moving_count_sum]
      _ ≤ ∑ _v ∈ F, 2 * (2 : ℝ) ^ j :=
        Finset.sum_le_sum fun v _ => moving_count_bound hu j v
      _ = (occupation u j δ : ℝ) * (2 * (2 : ℝ) ^ j) := by
        rw [Finset.sum_const, nsmul_eq_mul, hF]
  change δ * (m : ℝ) / 2 ≤ (occupation u j δ : ℝ)
  by_contra! hlt
  have hstrict := mul_lt_mul_of_pos_right hlt
    (show 0 < (2 : ℝ) ^ j by positivity)
  linarith only [hbound, hstrict]

private theorem moving_half_pow_exp (n : ℕ) :
    (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
  rw [Real.exp_neg, Real.exp_natCast_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp [one_div]

private theorem moving_log_pos (j : ℕ) : 0 < Real.log ((j : ℝ) + 2) := by
  apply Real.log_pos
  have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
  linarith

private theorem moving_shifted_series (p : ℕ) :
    Summable (fun j : ℕ => 1 / ((j : ℝ) + 2) ^ p) ↔ 1 < p := by
  have h : Summable (fun j : ℕ => 1 / (((j + 2 : ℕ) : ℝ) ^ p)) ↔
      Summable (fun j : ℕ => 1 / (j : ℝ) ^ p) := by
    constructor
    · intro hs
      apply (summable_nat_add_iff 2).mp
      exact hs
    · intro hs
      have ht := (summable_nat_add_iff 2).mpr hs
      exact ht
  simpa using h.trans Real.summable_one_div_nat_pow

private theorem moving_summable_compare {f g : ℕ → ℝ}
    (hf : ∀ j, 0 ≤ f j) (h : ∀ᶠ j in atTop, f j ≤ g j)
    (hg : Summable g) : Summable f := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  apply (summable_nat_add_iff N).mp
  exact Summable.of_nonneg_of_le (fun i => hf (i + N))
    (fun i => hN (i + N) (by omega)) ((summable_nat_add_iff N).mpr hg)

private theorem moving_even_heavy {u : Path k} (hu : EvenBlocks u)
    (hg : Tendsto (fun j : ℕ =>
      (((block j).image u).card : ℝ) / Real.log ((j : ℝ) + 2)) atTop atTop) :
    HeavyVisits u := by
  intro δ hd hd'
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < δ * Real.log 2 := mul_pos hd htwo
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 2) ^ 2) :=
    (moving_shifted_series 2).mpr (by norm_num)
  refine moving_summable_compare (fun j => by positivity) ?_ hs
  filter_upwards [hg.eventually (eventually_ge_atTop (4 / (δ * Real.log 2)))]
    with j hj
  let m := ((block j).image u).card
  have hlog := moving_log_pos j
  have hratio : 4 / (δ * Real.log 2) ≤
      (m : ℝ) / Real.log ((j : ℝ) + 2) := hj
  have hscaled := (le_div_iff₀ hlog).mp hratio
  rw [div_mul_eq_mul_div] at hscaled
  have hmain := (div_le_iff₀ hp).mp hscaled
  have hsize : δ * (m : ℝ) / 2 ≤ (occupation u j δ : ℝ) :=
    moving_occupation_lower hu j hd'
  have hexp : 2 * Real.log ((j : ℝ) + 2) ≤
      (occupation u j δ : ℝ) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsize htwo.le
    linarith only [hmain, hmul]
  calc
    (1 / 2 : ℝ) ^ occupation u j δ =
        Real.exp (-((occupation u j δ : ℝ) * Real.log 2)) :=
      moving_half_pow_exp _
    _ ≤ Real.exp (-(2 * Real.log ((j : ℝ) + 2))) :=
      Real.exp_le_exp.mpr (neg_le_neg hexp)
    _ = 1 / ((j : ℝ) + 2) ^ 2 := by
      rw [Real.exp_neg, two_mul, Real.exp_add,
        Real.exp_log (by positivity : (0 : ℝ) < (j : ℝ) + 2), pow_two, one_div]

private theorem moving_even_not_heavy (u : Path k) (C : ℝ)
    (hC : ∀ᶠ j : ℕ in atTop,
      (((block j).image u).card : ℝ) ≤ C * Real.log ((j : ℝ) + 2)) :
    ¬ HeavyVisits u := by
  intro hh
  let δ : ℝ := 1 / (|C * Real.log 2| + 2)
  have hden : 1 < |C * Real.log 2| + 2 := by
    linarith [abs_nonneg (C * Real.log 2)]
  have hd : 0 < δ := by
    unfold δ
    positivity
  have hd' : δ < 1 := by
    unfold δ
    apply (div_lt_iff₀ (by positivity : 0 < |C * Real.log 2| + 2)).mpr
    linarith
  have hdc : δ * (C * Real.log 2) ≤ 1 := by
    unfold δ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < |C * Real.log 2| + 2)).mpr
    linarith [le_abs_self (C * Real.log 2)]
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Summable (fun j : ℕ => 2 * (1 / 2 : ℝ) ^ occupation u j δ) :=
    (hh δ hd hd').mul_left 2
  have hharm : Summable (fun j : ℕ => 1 / ((j : ℝ) + 2)) := by
    refine moving_summable_compare (fun j => by positivity) ?_ hs
    filter_upwards [hC] with j hj
    let m := ((block j).image u).card
    have hm : (m : ℝ) ≤ C * Real.log ((j : ℝ) + 2) := hj
    have hlog := moving_log_pos j
    have hu : occupation u j δ ≤ ⌈δ * (m : ℝ)⌉₊ :=
      moving_occupation_upper u j hd'
    have hoc : (occupation u j δ : ℝ) ≤ δ * (m : ℝ) + 1 := by
      calc
        (occupation u j δ : ℝ) ≤ (⌈δ * (m : ℝ)⌉₊ : ℝ) := by exact_mod_cast hu
        _ ≤ δ * (m : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity : 0 ≤ δ * (m : ℝ))).le
    have hocc : (occupation u j δ : ℝ) ≤
        δ * (C * Real.log ((j : ℝ) + 2)) + 1 :=
      hoc.trans (add_le_add (mul_le_mul_of_nonneg_left hm hd.le) le_rfl)
    have hexp : (occupation u j δ : ℝ) * Real.log 2 ≤
        Real.log 2 + Real.log ((j : ℝ) + 2) := by
      have hscaled := mul_le_mul_of_nonneg_right hocc htwo.le
      have hconstant := mul_le_mul_of_nonneg_right hdc hlog.le
      linarith only [hscaled, hconstant]
    calc
      1 / ((j : ℝ) + 2) = Real.exp (-Real.log ((j : ℝ) + 2)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < (j : ℝ) + 2),
          one_div]
      _ ≤ Real.exp (Real.log 2 + -((occupation u j δ : ℝ) * Real.log 2)) := by
        apply Real.exp_le_exp.mpr
        linarith only [hexp]
      _ = 2 * (1 / 2 : ℝ) ^ occupation u j δ := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          moving_half_pow_exp]
  have himpossible : 1 < (1 : ℕ) :=
    (moving_shifted_series 1).mp (by simpa only [pow_one] using hharm)
  exact (lt_irrefl 1) himpossible

theorem moving_even : claimEvenBlocks := by
  intro k u hu
  refine ⟨?_, ?_, ?_⟩
  · intro j δ _ hd
    exact ⟨moving_occupation_lower hu j hd, moving_occupation_upper u j hd⟩
  · intro hg
    apply moving_even_heavy hu
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hg
  · rintro ⟨C, hC⟩
    apply moving_even_not_heavy u C
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hC

end StationaryWords.Fields
