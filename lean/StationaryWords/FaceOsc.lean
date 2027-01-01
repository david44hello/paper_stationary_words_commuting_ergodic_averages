-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.FaceData
public import StationaryWords.Words
public import StationaryWords.Rank
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma avg_add (x y : Seq) (N : ℕ) : avg (fun n => x n + y n) N = avg x N + avg y N := by
  simp only [avg, Finset.sum_add_distrib, add_div]

private lemma avg_sub (x y : Seq) (N : ℕ) : avg (fun n => x n - y n) N = avg x N - avg y N := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

private lemma avg_sum {ι : Type*} (s : Finset ι) (x : ι → Seq) (N : ℕ) :
    avg (fun n => ∑ i ∈ s, x i n) N = ∑ i ∈ s, avg (x i) N := by
  simp only [avg]
  rw [Finset.sum_comm, Finset.sum_div]

private lemma converges_add (x y : Seq) (hx : Converges x) (hy : Converges y) :
    Converges (fun n => x n + y n) := by
  rcases hx with ⟨cx, hcx⟩
  rcases hy with ⟨cy, hcy⟩
  refine ⟨cx + cy, ?_⟩
  have h1 : Tendsto (fun N => avg x N + avg y N) atTop (𝓝 (cx + cy)) := hcx.add hcy
  simpa only [← avg_add] using h1

private lemma converges_sum {ι : Type*} [Fintype ι] (x : ι → Seq)
    (hx : ∀ i, Converges (x i)) :
    Converges (fun n => ∑ i : ι, x i n) := by
  suffices ∀ (s : Finset ι), Converges (fun n => ∑ i ∈ s, x i n) from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, ?_⟩
    convert tendsto_const_nhds (x := (0 : ℂ)) (f := atTop) using 1
    ext N
    simp [avg]
  | cons a s ha ih =>
    have h2 : (fun n => ∑ i ∈ s.cons a ha, x i n) =
        (fun n => x a n + ∑ i ∈ s, x i n) := by
      ext n
      exact Finset.sum_cons ha
    rw [h2]
    exact converges_add _ _ (hx a) ih

private lemma blockError_sum_bound {L : ℕ} {ε : ℝ} {x y : Seq}
    (hL : 1 ≤ L) (hb : BlockError L ε x y) (q : ℕ) :
    ∑ n ∈ Finset.Icc 1 (q * L), ‖x n - y n‖ ≤ q * (L * ε) := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hblock : ∑ n ∈ Finset.Icc 1 L, ‖x (((q * L : ℕ) : ℤ) + n) - y (((q * L : ℕ) : ℤ) + n)‖ ≤ L * ε := by
      have h1 := hb (q * L : ℕ)
      simp only [ravg] at h1
      have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
      have h2 := (div_le_iff₀ hLpos).mp h1
      linarith
    have hsplit : Finset.Icc 1 ((q + 1) * L) =
        Finset.Icc 1 (q * L) ∪ (Finset.Icc 1 L).image (fun n => q * L + n) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro ⟨hm1, hm2⟩
        by_cases hle : m ≤ q * L
        · left; exact ⟨hm1, hle⟩
        · right
          refine ⟨m - q * L, ⟨by omega, ?_⟩, by omega⟩
          have : (q + 1) * L = q * L + L := by ring
          omega
      · rintro (⟨hm1, hm2⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩)
        · refine ⟨hm1, ?_⟩
          have : (q + 1) * L = q * L + L := by ring
          omega
        · refine ⟨by omega, ?_⟩
          have : (q + 1) * L = q * L + L := by ring
          omega
    have hdisj : Disjoint (Finset.Icc 1 (q * L)) ((Finset.Icc 1 L).image (fun n => q * L + n)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc, Finset.mem_image] at hm1 hm2
      rcases hm2 with ⟨n, ⟨hn1, _⟩, rfl⟩
      omega
    have hinj : ∀ a ∈ Finset.Icc 1 L, ∀ b ∈ Finset.Icc 1 L, q * L + a = q * L + b → a = b :=
      fun _ _ _ _ h => Nat.add_left_cancel h
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hcast : (∑ n ∈ Finset.Icc 1 L, ‖x ((q * L + n : ℕ) : ℤ) - y ((q * L + n : ℕ) : ℤ)‖) =
        ∑ n ∈ Finset.Icc 1 L, ‖x (((q * L : ℕ) : ℤ) + n) - y (((q * L : ℕ) : ℤ) + n)‖ := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Nat.cast_add]
    rw [hcast, Nat.cast_add, Nat.cast_one]
    linarith

private lemma blockError_avg_bound {L : ℕ} {ε : ℝ} {x y : Seq}
    (hL : 1 ≤ L) (he : 0 ≤ ε) (hb : BlockError L ε x y) (N : ℕ) (hN : 1 ≤ N) :
    ‖avg x N - avg y N‖ ≤ ε + (L * ε) / N := by
  rw [← avg_sub]
  simp only [avg, norm_div, Complex.norm_natCast]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hnorm : ‖∑ n ∈ Finset.Icc 1 N, (x n - y n)‖ ≤
      ∑ n ∈ Finset.Icc 1 N, ‖x n - y n‖ := norm_sum_le _ _
  let q := N / L + 1
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (q * L) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    refine ⟨hm.1, ?_⟩
    have hqL : N ≤ q * L := by
      have hmod := Nat.div_add_mod N L
      have hlt : N % L < L := Nat.mod_lt N (by omega)
      dsimp [q]
      nlinarith
    exact le_trans hm.2 hqL
  have hsum_le : ∑ n ∈ Finset.Icc 1 N, ‖x n - y n‖ ≤
      ∑ n ∈ Finset.Icc 1 (q * L), ‖x n - y n‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  have hq_bound := blockError_sum_bound hL hb q
  have hqL_le : (q : ℝ) * (L * ε) ≤ N * ε + L * ε := by
    have hdiv : (N / L : ℕ) * L ≤ N := Nat.div_mul_le_self N L
    have hdivR : ((N / L : ℕ) : ℝ) * L ≤ N := by exact_mod_cast hdiv
    have hqR : (q : ℝ) = ((N / L : ℕ) : ℝ) + 1 := by simp [q]
    rw [hqR]
    nlinarith
  have htot : ‖∑ n ∈ Finset.Icc 1 N, (x n - y n)‖ ≤ N * ε + L * ε :=
    le_trans hnorm (le_trans hsum_le (le_trans hq_bound hqL_le))
  rw [div_le_iff₀ hNpos]
  calc ‖∑ n ∈ Finset.Icc 1 N, (x n - y n)‖
      ≤ N * ε + L * ε := htot
    _ = (ε + L * ε / N) * N := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hNpos), mul_comm ε N]

theorem osc_of_approx {k m J L : ℕ} {R ε : ℝ} {f : C(Word R,ℂ)} {a : FaceList k m}
    {P : Set Seq} {F : Set C(Face k m R,ℂ)} {i : Vertex k m} {z : Grid k m R}
    (hL : 1 ≤ L) (he : 0 < ε) (h : ApproxAt f ε L J a P F i z)
    (ht : ∀ ℓ, AllTests P (face a i ℓ z)) : osc f (z i) ≤ 2*ε := by
  rcases h with ⟨c, g, hblock⟩
  let y : Seq := fun n => ∑ ℓ : Fin k, ∑ j : Fin J, (c ℓ j).val n * (g ℓ j).val (together n (face a i ℓ z))
  have hy_conv : Converges y := by
    refine converges_sum _ fun ℓ => ?_
    refine converges_sum _ fun j => ?_
    exact ht ℓ (g ℓ j).val (c ℓ j).val (c ℓ j).property
  rcases hy_conv with ⟨cy, hcy⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hδ4 : 0 < δ / 4 := by linarith
  have h_tendsto_err : Tendsto (fun N : ℕ => (L * ε) / (N : ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using this.const_mul (L * ε)
  have h_ev1 : ∀ᶠ (N : ℕ) in atTop, (L * ε) / (N : ℝ) ≤ δ / 4 :=
    h_tendsto_err.eventually (ge_mem_nhds hδ4)
  have h_ev2 : ∀ᶠ (N : ℕ) in atTop, ‖avg y N - cy‖ ≤ δ / 4 := by
    have hsub : Tendsto (fun N : ℕ => avg y N - cy) atTop (𝓝 (cy - cy)) :=
      hcy.sub (tendsto_const_nhds (x := cy))
    have hnorm : Tendsto (fun N : ℕ => ‖avg y N - cy‖) atTop (𝓝 0) := by
      simpa using hsub.norm
    exact hnorm.eventually (ge_mem_nhds hδ4)
  rcases (eventually_atTop.mp (h_ev1.and h_ev2)) with ⟨N₀, hN₀⟩
  let L₀ : ℕ := max 1 N₀
  have hosc_le : osc f (z i) ≤ Rank.tail f (z i) L₀ := by
    unfold osc Rank.tail
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr (Rank.tail_nonneg f (z i))⟩ L₀
  refine le_trans hosc_le ?_
  unfold Rank.tail
  refine ciSup_le fun ⟨N, hN⟩ => ciSup_le fun ⟨N', hN'⟩ => ?_
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hN
  have hN'1 : 1 ≤ N' := le_trans (le_max_left 1 N₀) hN'
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right 1 N₀) hN
  have hN'N₀ : N₀ ≤ N' := le_trans (le_max_right 1 N₀) hN'
  have hbN := blockError_avg_bound hL (le_of_lt he) hblock N hN1
  have hbN' := blockError_avg_bound hL (le_of_lt he) hblock N' hN'1
  have ⟨herrN, hcyN⟩ := hN₀ N hNN₀
  have ⟨herrN', hcyN'⟩ := hN₀ N' hN'N₀
  have htri : ‖M f (z i) N - M f (z i) N'‖ ≤
      ‖M f (z i) N - avg y N‖ + ‖avg y N - cy‖ + ‖avg y N' - cy‖ + ‖M f (z i) N' - avg y N'‖ := by
    calc ‖M f (z i) N - M f (z i) N'‖
        = ‖(M f (z i) N - avg y N) + (avg y N - cy) - (avg y N' - cy) - (M f (z i) N' - avg y N')‖ := by
          congr 1; ring
      _ ≤ ‖(M f (z i) N - avg y N) + (avg y N - cy) - (avg y N' - cy)‖ + ‖M f (z i) N' - avg y N'‖ :=
          norm_sub_le _ _
      _ ≤ ‖(M f (z i) N - avg y N) + (avg y N - cy)‖ + ‖avg y N' - cy‖ + ‖M f (z i) N' - avg y N'‖ := by
          linarith [norm_sub_le ((M f (z i) N - avg y N) + (avg y N - cy)) (avg y N' - cy)]
      _ ≤ ‖M f (z i) N - avg y N‖ + ‖avg y N - cy‖ + ‖avg y N' - cy‖ + ‖M f (z i) N' - avg y N'‖ := by
          linarith [norm_add_le (M f (z i) N - avg y N) (avg y N - cy)]
  change ‖M f (z i) N - avg y N‖ ≤ ε + L * ε / N at hbN
  change ‖M f (z i) N' - avg y N'‖ ≤ ε + L * ε / N' at hbN'
  linarith

end StationaryWords.Words.Grids
