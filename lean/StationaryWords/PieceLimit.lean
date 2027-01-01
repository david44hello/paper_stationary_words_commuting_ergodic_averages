-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.PieceData
public import StationaryWords.ListIntervals
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology
open scoped Classical BoundedContinuousFunction

/-! ## Theorem 5.5, empirical limits of equal pieces

All sums start at absolute time one. A length N prefix corresponds to
orbit index N−1. The estimates on translated coordinates allow tests
depending on a two-sided window and on the partner at the same time. -/

private theorem piece_ratio (i d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((i*N/d : ℕ) : ℝ) / N) atTop (𝓝 ((i:ℝ)/d)) := by
  have h : Tendsto (fun N : ℕ => (i:ℝ)/d - 1/N) atTop (𝓝 ((i:ℝ)/d)) := by
    simpa using (tendsto_const_nhds (x := (i:ℝ)/d)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have hh : i*N ≤ i*N/d*d+d := by
      have h₁ := Nat.mod_lt (i*N) hd
      have h₂ := Nat.mod_add_div (i*N) d
      rw [Nat.mul_comm d] at h₂
      omega
    have h' : (i:ℝ)*N ≤ ((i*N/d : ℕ) : ℝ)*d+d := by exact_mod_cast hh
    field_simp
    linarith only [h']
  · filter_upwards [eventually_gt_atTop 0] with N hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (i*N) d

theorem piece_prefix (f : ℕ → ℝ) (x : ℝ)
    (hf : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 x))
    (i d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (i*N/d), f n)
      atTop (𝓝 ((i:ℝ)/d * x)) := by
  by_cases hi : i = 0
  · simp [hi]
  have ht : Tendsto (fun N : ℕ => i*N/d) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*d)] with N hn
    exact (Nat.le_div_iff_mul_le hd).mpr (hn.trans (Nat.le_mul_of_pos_left _ (by omega)))
  refine ((piece_ratio i d hd).mul (hf.comp ht)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with N hN
  have hpos : (0 : ℝ) < ((i*N/d : ℕ) : ℝ) := by exact_mod_cast hN
  simp only [Function.comp_apply, div_eq_mul_inv]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hpos.ne', one_mul]

theorem sum_at_pieces {M : Type*} [AddCommMonoid M] {d N : ℕ}
    (hd : 0 < d) (f : Fin d → ℕ → M)
    (h : ∀ i : Fin d, ((Finset.Icc 1 N).filter fun n => pieceIndex hd N n = i) =
      Finset.Ioc (i.val*N/d) ((i.val+1)*N/d)) :
    (∑ n ∈ Finset.Icc 1 N, f (pieceIndex hd N n) n) =
      ∑ i : Fin d, ∑ n ∈ Finset.Ioc (i.val*N/d) ((i.val+1)*N/d), f i n := by
  rw [← Finset.sum_fiberwise _ (pieceIndex hd N)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h i]
  exact Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]

theorem piece_split {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (f : Fin d → ℕ → ℝ)
    (h : ∀ i : Fin d, ((Finset.Icc 1 N).filter fun n => pieceIndex hd N n = i) =
      Finset.Ioc (i.val*N/d) ((i.val+1)*N/d)) :
    (∑ n ∈ Finset.Icc 1 N, f (pieceIndex hd N n) n) =
      ∑ i : Fin d, ((∑ n ∈ Finset.Icc 1 ((i.val+1)*N/d), f i n) -
        ∑ n ∈ Finset.Icc 1 (i.val*N/d), f i n) := by
  rw [sum_at_pieces hd f h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : i.val*N/d ≤ (i.val+1)*N/d :=
    Nat.div_le_div_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hN).le
  have hs : Finset.Icc 1 (i.val*N/d) ⊆ Finset.Icc 1 ((i.val+1)*N/d) := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans he⟩
  have ht : Finset.Ioc (i.val*N/d) ((i.val+1)*N/d) =
      Finset.Icc 1 ((i.val+1)*N/d) \ Finset.Icc 1 (i.val*N/d) := by
    ext
    simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
    have : 0 ≤ i.val*N/d := Nat.zero_le _
    omega
  rw [ht, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hs

theorem piece_local {Y : Type} [MetricSpace Y] [CompactSpace Y]
    (f : C(Word × Y,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ (a b : Word) (y : Y), (∀ i : ℤ, |i| ≤ L → a i = b i) →
      |f (a,y) - f (b,y)| < ε := by
  let K (n : ℕ) := {p : Word × Word × Y | ε ≤ |f (p.1,p.2.2) - f (p.2.1,p.2.2)| ∧
    ∀ i : ℤ, |i| ≤ n → p.1 i = p.2.1 i}
  have hclosed (n : ℕ) : IsClosed (K n) := by
    unfold K
    simp only [ofPred_and, ofPred_forall]
    refine (isClosed_le continuous_const (by fun_prop)).inter (isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_eq ?_ ?_)
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  by_contra! hn
  have hne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨a, b, y, hab, he⟩ := hn n
    exact ⟨(a,b,y), he, hab⟩
  have hdec (n : ℕ) : K (n+1) ⊆ K n :=
    fun _ hp => ⟨hp.1, fun i hi => hp.2 i (by omega)⟩
  obtain ⟨⟨a,b,y⟩, hp⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hdec hne (hclosed 0).isCompact hclosed
  have hab : a = b := funext fun i => (mem_iInter.mp hp i.natAbs).2 i (by simp)
  have he : ε ≤ |f (a,y) - f (b,y)| := (mem_iInter.mp hp 0).1
  rw [hab, sub_self, abs_zero] at he
  exact hε.not_ge he

/-- Translation is injective on the part staying in the same interval.
Only one end can lose points for a fixed translation. -/
private theorem shifted_interval (a b : Word) (L U : ℕ) (r : ℤ) :
    ((Finset.Ioc L U).filter fun n : ℕ => a ((n:ℤ)+r) ≠ b ((n:ℤ)+r)).card ≤
      ((Finset.Ioc L U).filter fun n : ℕ => a n ≠ b n).card + r.natAbs := by
  let E := (Finset.Ioc L U).filter fun n : ℕ => a ((n:ℤ)+r) ≠ b ((n:ℤ)+r)
  let F := E.filter fun n : ℕ => (L : ℤ) < n+r ∧ (n:ℤ)+r ≤ U
  let G := if 0 ≤ r then Finset.Ioc (U-r.natAbs) U else Finset.Ioc L (L+r.natAbs)
  have hs : E ⊆ F ∪ G := by
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    by_cases hi : (L:ℤ) < n+r ∧ (n:ℤ)+r ≤ U
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hn, hi⟩))
    apply Finset.mem_union.mpr
    right
    unfold G
    split <;> rw [Finset.mem_Ioc] <;> omega
  have hg : G.card ≤ r.natAbs := by
    unfold G
    split <;> rw [Nat.card_Ioc] <;> omega
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ?_ hg))
  apply Finset.card_le_card_of_injOn (fun n : ℕ => ((n:ℤ)+r).toNat)
  · intro n hn
    obtain ⟨hn, hl, hu⟩ := Finset.mem_filter.mp hn
    dsimp only
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega), ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    exact (Finset.mem_filter.mp hn).2
  · intro n hn m hm h
    have hl := (Finset.mem_filter.mp hn).2.1
    have hl' := (Finset.mem_filter.mp hm).2.1
    change ((n:ℤ)+r).toNat = ((m:ℤ)+r).toNat at h
    omega

theorem shifted_piece_mismatches {d : ℕ} (hd : 0 < d) (a : Word) (z : Fin d → Word)
    {N : ℕ} (hN : 0 < N) (r : ℤ) :
    ((Finset.Icc 1 N).filter fun n : ℕ => a ((n:ℤ)+r) ≠ z (pieceIndex hd N n) ((n:ℤ)+r)).card ≤
      ((Finset.Icc 1 N).filter fun n : ℕ => a n ≠ z (pieceIndex hd N n) n).card +
        (d+1)*r.natAbs := by
  let F (t : ℤ) (i : Fin d) (n : ℕ) := if a ((n:ℤ)+t) ≠ z i ((n:ℤ)+t) then 1 else 0
  have h (t : ℤ) :
      ((Finset.Icc 1 N).filter fun n : ℕ =>
        a ((n:ℤ)+t) ≠ z (pieceIndex hd N n) ((n:ℤ)+t)).card =
      ∑ i : Fin d, ((Finset.Ioc (i.val*N/d) ((i.val+1)*N/d)).filter fun n : ℕ =>
        a ((n:ℤ)+t) ≠ z i ((n:ℤ)+t)).card := by
    simp only [Finset.card_filter]
    exact sum_at_pieces hd (F t) (Lists.piece_indices hd hN)
  have h₀ := h 0
  simp only [add_zero] at h₀
  rw [h r, h₀]
  have he : d*r.natAbs ≤ (d+1)*r.natAbs := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine le_trans ?_ (Nat.add_le_add_left he _)
  rw [show d*r.natAbs = ∑ _i : Fin d, r.natAbs by simp, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => shifted_interval a (z i) _ _ r

namespace Lists

variable {d N : ℕ} {φ : ℕ → ℕ} {a : Word} {z : Fin d → Word}

/-- Average of a test along an initial interval of absolute times. -/
def avg (f : ℕ → ℝ) (N : ℕ) := (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n

private theorem mixed_limit (hd : 0 < d) (f : Fin d → ℕ → ℝ) (x : Fin d → ℝ)
    (hf : ∀ i, Tendsto (avg (f i)) atTop (𝓝 (x i))) :
    Tendsto (fun N => avg (fun n => f (pieceIndex hd N n) n) N)
      atTop (𝓝 ((d:ℝ)⁻¹ * ∑ i, x i)) := by
  let g (i : Fin d) (N : ℕ) := (N:ℝ)⁻¹ *
    ((∑ n ∈ Finset.Icc 1 ((i.val+1)*N/d), f i n) -
     ∑ n ∈ Finset.Icc 1 (i.val*N/d), f i n)
  have h (i : Fin d) : Tendsto (g i) atTop (𝓝 ((d:ℝ)⁻¹ * x i)) := by
    have he := (piece_prefix _ _ (hf i) (i.val+1) d hd).sub (piece_prefix _ _ (hf i) i.val d hd)
    rw [show ((↑(i.val+1 : ℕ) : ℝ)/d * x i - (i.val:ℝ)/d * x i) = (d:ℝ)⁻¹*x i by
      push_cast; ring] at he
    simpa only [g, mul_sub] using he
  rw [Finset.mul_sum]
  refine (tendsto_finsetSum Finset.univ (fun i _ => h i)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [avg, piece_split hd hn f (piece_indices hd hn), Finset.mul_sum]

def badWindow (hd : 0 < d) (a : Word) (z : Fin d → Word) (L N : ℕ) : Finset ℕ :=
  (Finset.Icc (-(L:ℤ)) L).biUnion fun r =>
    (Finset.Icc 1 N).filter fun n : ℕ =>
      a ((n:ℤ)+r) ≠ z (pieceIndex hd N n) ((n:ℤ)+r)

theorem badWindow_small (hd : 0 < d) (L : ℕ) (hφ : Tendsto φ atTop atTop)
    (h : Tendsto (fun j => pieceError hd a z (φ j)) atTop (𝓝 0)) :
    Tendsto (fun j => ((badWindow hd a z L (φ j)).card : ℝ) / (φ j : ℝ)) atTop (𝓝 0) := by
  let W := Finset.Icc (-(L:ℤ)) L
  let C := (d+1)*L
  let M (N : ℕ) := ((Finset.Icc 1 N).filter fun n : ℕ =>
    a n ≠ z (pieceIndex hd N n) n).card
  have hlim : Tendsto (fun j => (W.card : ℝ) * (pieceError hd a z (φ j) + (C:ℝ)/(φ j)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero] using
      (tendsto_const_nhds (x := (W.card:ℝ))).mul
        (h.add ((tendsto_const_div_atTop_nhds_zero_nat (C:ℝ)).comp hφ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with j hj
  have he : (badWindow hd a z L (φ j)).card ≤ W.card * (M (φ j) + C) := by
    unfold badWindow
    refine Finset.card_biUnion_le.trans ?_
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
    have hr' : r.natAbs ≤ L := by omega
    exact (shifted_piece_mismatches hd a z hj r).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr') _)
  change _ ≤ (W.card : ℝ) * ((M (φ j) : ℝ) / φ j + (C:ℝ)/φ j)
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)

/-- A uniformly small error off a sparse exceptional set. -/
theorem avg_bound {f g : ℕ → ℝ} {ε C : ℝ} (hN : 0 < N)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (E : Finset ℕ)
    (hb : ∀ n, |f n - g n| ≤ C)
    (he : ∀ n ∈ Finset.Icc 1 N, n ∉ E → |f n - g n| ≤ ε) :
    |avg f N - avg g N| ≤ ε + C*(E.card / (N:ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let I := Finset.Icc 1 N
  have hs : ∑ n ∈ I, |f n - g n| ≤ (N:ℝ)*ε + C*E.card := by
    calc
      _ ≤ ∑ n ∈ I, (ε + if n ∈ E then C else 0) := by
        refine Finset.sum_le_sum fun n hn' => ?_
        split
        · exact (hb n).trans (le_add_of_nonneg_left hε)
        · rename_i h
          rw [add_zero]
          exact he n hn' h
      _ ≤ _ := by
        have hcard : (I.filter fun n => n ∈ E).card ≤ E.card :=
          Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2
        have hi : I.card = N := by simp [I]
        rw [Finset.sum_add_distrib, Finset.sum_const, hi, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm C]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC)
  rw [avg, avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hs)
    (inv_pos.mpr hn).le).trans_eq ?_
  field_simp

theorem shift_at (x : Word) (n : ℕ) (i : ℤ) :
    S^[n] x i = x ((n:ℤ)+i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S_apply, ih]
    push_cast
    rw [add_assoc]

variable {Y : Type} [MetricSpace Y] [CompactSpace Y]

private def visit (R : Y → Y) (f : C(Word × Y,ℝ)) (y : Y) (x : Word) (n : ℕ) :=
  f (S^[n] x, R^[n] y)

private theorem visit_bound (hd : 0 < d) (R : Y → Y) (f : C(Word × Y,ℝ)) (y : Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ N : ℕ, 0 < N →
      |avg (visit R f y a) N -
        avg (fun n => visit R f y (z (pieceIndex hd N n)) n) N| ≤
        ε + (2*‖f‖) * ((badWindow hd a z L N).card / (N:ℝ)) := by
  obtain ⟨L, hL⟩ := piece_local f hε
  refine ⟨L, fun N hn => avg_bound hn hε.le (by positivity) _ ?_ ?_⟩
  · intro n
    unfold visit
    rw [← Real.norm_eq_abs, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  · intro n hn' hgood
    apply le_of_lt
    apply hL
    intro r hr
    rw [shift_at, shift_at]
    by_contra he
    exact hgood (Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_Icc.mpr (abs_le.mp hr), Finset.mem_filter.mpr ⟨hn', he⟩⟩)

private theorem visit_limit (hd : 0 < d) (R : Y → Y) (f : C(Word × Y,ℝ)) (y : Y)
    (x : Fin d → ℝ) (hx : ∀ i, Tendsto (avg (visit R f y (z i))) atTop (𝓝 (x i)))
    (hφ : Tendsto φ atTop atTop)
    (h : Tendsto (fun j => pieceError hd a z (φ j)) atTop (𝓝 0)) :
    Tendsto (fun j => avg (visit R f y a) (φ j)) atTop (𝓝 ((d:ℝ)⁻¹ * ∑ i, x i)) := by
  have hm := (mixed_limit hd (fun i => visit R f y (z i)) x hx).comp hφ
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨L, hL⟩ := visit_bound (a := a) (z := z) hd R f y hp
  have hb := (tendsto_const_nhds (x := 2*‖f‖)).mul (badWindow_small hd L hφ h)
  rw [mul_zero] at hb
  filter_upwards [hφ.eventually (eventually_gt_atTop 0), hb.eventually (gt_mem_nhds hp),
    Metric.tendsto_nhds.mp hm _ hp] with j hn hsmall hclose
  simp only [Function.comp_apply, Real.dist_eq] at hclose ⊢
  refine (abs_sub_le _ (avg (fun n => visit R f y (z (pieceIndex hd (φ j) n)) n) (φ j))
    _).trans_lt ?_
  linarith only [hL (φ j) hn, hsmall, hclose]

private theorem pred_top : Tendsto (fun N : ℕ => N-1) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n+1)] with N hn
  omega

variable [MeasurableSpace Y] [BorelSpace Y] {R : Y → Y} {y : Y}

/-- The project's orbit convention counts n+1 terms, beginning with time one. -/
private theorem orbit_avg (R : Y → Y) (a : Word) (y : Y) (f : C(Word × Y,ℝ))
    (hN : 0 < N) : values (orbit (joint R) (a,y) (N-1)) f = avg (visit R f y a) N := by
  change (∫ p, f p ∂empiricalMeasure (joint R) (joint R (a,y)) (N-1)) = _
  rw [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring NNReal ℝ,
    Nat.sub_add_cancel hN, birkhoffAverage, smul_eq_mul, birkhoffSum, avg,
    show Finset.Icc 1 N = Finset.Ico 1 (N+1) by ext; simp, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Function.iterate_succ_apply, Nat.add_comm 1 n]
  simp only [visit, joint, Prod.map_iterate, Prod.map_apply]

private theorem orbit_visit {x : Word} {μ : ProbabilityMeasure (Word × Y)}
    (h : Tendsto (orbit (joint R) (x,y)) atTop (𝓝 μ)) (f : C(Word × Y,ℝ)) :
    Tendsto (avg (visit R f y x)) atTop (𝓝 (values μ f)) := by
  have ht := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace f.continuous h
  refine (ht.comp pred_top).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact orbit_avg R x y f hN

/-- The whole matching sequence of empirical measures converges to the
uniform average. Once the component orbits converge, this step uses no
continuity or invariance hypothesis on the dynamics. -/
theorem piece_tendsto {R : Y → Y}
    {d : ℕ} (hd : 0 < d) {z : Fin d → Word} {a : Word} {y : Y}
    {θ : Fin d → ProbabilityMeasure (Word × Y)} {ρ : ProbabilityMeasure (Word × Y)}
    (hρ : ∀ f : C(Word × Y,ℝ), values ρ f = (d:ℝ)⁻¹ * ∑ i, values (θ i) f)
    (hθ : ∀ i, Tendsto (orbit (joint R) (z i,y)) atTop (𝓝 (θ i)))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (h : Tendsto (fun j => pieceError hd a z (φ j)) atTop (𝓝 0)) :
    Tendsto (fun j => orbit (joint R) (a,y) (φ j-1)) atTop (𝓝 ρ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  let f : C(Word × Y,ℝ) := ⟨g, g.continuous⟩
  change Tendsto (fun j => values (orbit (joint R) (a,y) (φ j-1)) f) atTop (𝓝 (values ρ f))
  rw [hρ f]
  refine (visit_limit hd R f y (fun i => values (θ i) f)
    (fun i => orbit_visit (hθ i) f) hφ h).congr' ?_
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with j hj
  exact (orbit_avg R a y f hj).symm

/-- A matched list of generic points over the same partner realizes the
uniform average of their laws as an empirical limit. -/
theorem piece_limit {R : Y → Y} (_hR : Continuous R)
    {d : ℕ} (hd : 0 < d) {z : Fin d → Word} {a : Word} {y : Y}
    {θ : Fin d → ProbabilityMeasure (Word × Y)} {ρ : ProbabilityMeasure (Word × Y)}
    (hρ : ∀ f : C(Word × Y,ℝ), values ρ f = (d:ℝ)⁻¹ * ∑ i, values (θ i) f)
    (hθ : ∀ i, Tendsto (orbit (joint R) (z i,y)) atTop (𝓝 (θ i)))
    (h : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => pieceError hd a z (φ j)) atTop (𝓝 0)) :
    ρ ∈ limits R a y := by
  obtain ⟨φ, hφ, he⟩ := h
  have ht := piece_tendsto hd hρ hθ hφ.tendsto_atTop he
  exact MapClusterPt.of_comp (pred_top.comp hφ.tendsto_atTop) ht.mapClusterPt

end Lists
end StationaryWords.Shift
