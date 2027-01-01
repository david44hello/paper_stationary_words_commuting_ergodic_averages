-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.AtomicWords
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter Topology

open Finset

/-- Split a prefix into full blocks and a possible final partial block.
The two costs are separate so the full-block cost can vanish. -/
theorem atomic_chunk_cost (f : ℕ → ℂ) (N m : ℕ) (hm : 0 < m) (B D : ℝ)
    (hB : ∀ k : ℕ, (k+1)*m ≤ N → ‖∑ n ∈ range m, f (k*m + n)‖ ≤ B)
    (hD : ∀ k r : ℕ, r < m → k*m+r ≤ N → ‖∑ n ∈ range r, f (k*m+n)‖ ≤ D) :
    ‖∑ n ∈ range N, f n‖ ≤ (N/m : ℕ) * B + D := by
  have h (k : ℕ) (hk : k*m ≤ N) : ‖∑ n ∈ range (k*m), f n‖ ≤ k * B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := hB k hk
      rw [Nat.succ_mul] at hk ⊢
      rw [sum_range_add, Nat.cast_succ, add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add (ih (by omega)) he)
  have he := Nat.div_add_mod' N m
  calc
    _ = ‖∑ n ∈ range (N/m*m + N%m), f n‖ := by rw [he]
    _ ≤ _ := by
      rw [sum_range_add]
      exact (norm_add_le _ _).trans (add_le_add (h _ (by omega))
        (hD _ _ (Nat.mod_lt N hm) he.le))

def AtomicTest (Q : ℕ) (f : ℕ → ℂ) : Prop :=
  (∀ n, ‖f n‖ ≤ 1) ∧ ∀ n, f (Q+n) = f n

variable {p q : ℕ → ℕ} {Q : ℕ} {f : ℕ → ℂ}

theorem AtomicTest.shift (hf : AtomicTest Q f) (d : ℕ) : AtomicTest Q (fun n => f (d+n)) :=
  ⟨fun _ => hf.1 _, fun n => by dsimp; rw [Nat.add_left_comm, hf.2]⟩

theorem AtomicTest.period (hf : AtomicTest Q f) {m : ℕ} (hm : Q ∣ m) (n : ℕ) :
    f (m+n) = f n := by
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.add_comm _ Q, Nat.add_assoc, hf.2, ih]

def atomicESum (p q : ℕ → ℕ) (t : ℕ) (f : ℕ → ℂ) (N : ℕ) :=
  ∑ n ∈ range N, atomicLetter p q t true n * f n

theorem atomic_group_zero (p q : ℕ → ℕ) (t k : ℕ) (hf : AtomicTest Q f)
    (hQ : Q ∣ 2 * atomicLen q t) :
    (∑ n ∈ range (4 * atomicLen q t),
      atomicLetter p q (t+1) true ((p t + 4*k) * atomicLen q t + n) *
        f ((p t + 4*k) * atomicLen q t + n)) = 0 := by
  let m := atomicLen q t
  have he : 4 * atomicLen q t = 2 * m + 2 * m := by unfold m; omega
  rw [he, sum_range_add, ← sum_add_distrib]
  refine sum_eq_zero fun n hn => ?_
  rw [atomic_E_group p q t k n (mem_range.mp hn), Nat.add_left_comm _ (2*m) n,
    hf.period hQ, neg_mul, add_neg_cancel]

theorem atomic_groups_cost (h : AtomicData p q) (t N : ℕ)
    (hf : AtomicTest Q f) (hQ : Q ∣ 2 * atomicLen q t) :
    ‖∑ n ∈ range N, atomicLetter p q (t+1) true (p t * atomicLen q t + n) *
      f (p t * atomicLen q t + n)‖ ≤ 4 * (atomicLen q t : ℝ) := by
  let m := atomicLen q t
  have hm : 0 < m := h.len_pos t
  refine (atomic_chunk_cost _ N (4*m) (by positivity) 0 (4 * (m : ℝ)) ?_ ?_).trans (by simp [m])
  · intro k _
    have he (n : ℕ) : p t * m + (k * (4*m) + n) = (p t + 4*k) * m + n := by ring
    change ‖∑ n ∈ range (4*m), atomicLetter p q (t+1) true (p t * m + (k * (4*m) + n)) *
      f (p t * m + (k * (4*m) + n))‖ ≤ 0
    simp only [he]
    rw [atomic_group_zero p q t k hf hQ, norm_zero]
  · intro k r hr _
    refine (norm_sum_le_of_le _ (n := fun _ => (1 : ℝ)) ?_).trans ?_
    · intro n _
      rw [norm_mul, norm_atomicLetter, one_mul]
      exact hf.1 _
    · simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast hr.le

theorem atomic_prefix_split (h : AtomicData p q) (t N : ℕ) (hf : AtomicTest Q f)
    (hQ : Q ∣ 2 * atomicLen q t) :
    ‖atomicESum p q (t+1) f N‖ ≤
      ‖atomicESum p q (t+1) f (min N (p t * atomicLen q t))‖ +
        (if p t * atomicLen q t ≤ N then 4 * (atomicLen q t : ℝ) else 0) := by
  by_cases hn : p t * atomicLen q t ≤ N
  · simp only [min_eq_right hn, hn, ↓reduceIte]
    let d := p t * atomicLen q t
    have he : atomicESum p q (t+1) f N = atomicESum p q (t+1) f d +
        ∑ n ∈ range (N-d), atomicLetter p q (t+1) true (d+n) * f (d+n) := by
      unfold atomicESum
      rw [← sum_range_add, Nat.add_sub_of_le hn]
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (atomic_groups_cost h t _ hf hQ))
  · simp [hn, min_eq_left (le_of_not_ge hn)]

theorem atomic_crude_prefix (h : AtomicData p q) (t N : ℕ) (hf : AtomicTest Q f)
    (hQ : Q ∣ 2 * atomicLen q t) :
    ‖atomicESum p q (t+1) f N‖ ≤ ((p t : ℝ) + 4) * atomicLen q t := by
  refine (atomic_prefix_split h t N hf hQ).trans ?_
  rw [add_mul]
  apply add_le_add
  · unfold atomicESum
    refine (norm_sum_le_of_le _ (n := fun _ => (1 : ℝ)) ?_).trans ?_
    · intro n _
      rw [norm_mul, norm_atomicLetter, one_mul]
      exact hf.1 _
    · simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast min_le_right N (p t * atomicLen q t)
  · split <;> first | exact le_rfl | positivity

theorem atomic_initial_cost (h : AtomicData p q) (t N : ℕ)
    (hf : AtomicTest Q f) {B : ℝ} (hB : 0 ≤ B)
    (hprefix : ∀ g, AtomicTest Q g → ∀ r ≤ atomicLen q t, ‖atomicESum p q t g r‖ ≤ B)
    (hN : N ≤ p t * atomicLen q t) :
    ‖atomicESum p q (t+1) f N‖ ≤ (N / atomicLen q t : ℕ) * B + B := by
  let m := atomicLen q t
  have hblock (k r : ℕ) (hr : r ≤ m) (hn : k*m + r ≤ N) :
      ‖∑ n ∈ range r, atomicLetter p q (t+1) true (k*m+n) * f (k*m+n)‖ ≤ B := by
    by_cases hr0 : r = 0
    · simpa [hr0] using hB
    have hk : k < p t := by
      by_contra! hk
      have := Nat.mul_le_mul_right m hk
      change N ≤ p t * m at hN
      omega
    refine le_trans (le_of_eq ?_) (hprefix _ (hf.shift (k*m)) r hr)
    unfold atomicESum atomicLetter
    congr 1
    apply sum_congr rfl
    intro n hn'
    rw [atomic_E_run p q t k n hk ((mem_range.mp hn').trans_le hr)]
  exact atomic_chunk_cost _ N m (h.len_pos t) B B
    (fun k hk => hblock k m le_rfl (by rwa [Nat.succ_mul] at hk))
    (fun k r hr hn => hblock k r hr.le hn)

/-- The run of E copies is controlled by the preceding level, including its
possible last partial copy. A nonempty tail implies N ≥ p_t m_t. -/
theorem atomic_fine_prefix (h : AtomicData p q) (t N : ℕ) (hf : AtomicTest Q f)
    (hQ : Q ∣ 2 * atomicLen q t) (hN : atomicLen q t ≤ N)
    {η : ℝ} (hη : 0 < η) (hp : 4 ≤ η * p t)
    (hprefix : ∀ g, AtomicTest Q g → ∀ r ≤ atomicLen q t,
      ‖atomicESum p q t g r‖ ≤ η * atomicLen q t) :
    ‖atomicESum p q (t+1) f N‖ ≤ (3*η) * N := by
  let m := atomicLen q t
  let L := min N (p t * m)
  have hn : m ≤ N := hN
  have h1 := atomic_initial_cost h t L hf (mul_nonneg hη.le (Nat.cast_nonneg _)) hprefix
    (min_le_right _ _)
  have h2 : (L / m : ℕ) * m ≤ N :=
    (Nat.div_mul_le_self _ _).trans (min_le_left _ _)
  have h3 : ((L / m : ℕ) : ℝ) * m ≤ N := by exact_mod_cast h2
  have h4 : (m : ℝ) ≤ N := by exact_mod_cast hn
  have hh : ‖atomicESum p q (t+1) f L‖ ≤ 2*η*N := by
    refine h1.trans ?_
    change ((L / m : ℕ) : ℝ) * (η*m) + η*m ≤ _
    linarith [mul_le_mul_of_nonneg_left h3 hη.le, mul_le_mul_of_nonneg_left h4 hη.le]
  have he : (if p t * m ≤ N then 4 * (m : ℝ) else 0) ≤ η*N := by
    split
    · next hpm =>
      have hpm' : (p t : ℝ) * m ≤ N := by exact_mod_cast hpm
      linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) m),
        mul_le_mul_of_nonneg_left hpm' hη.le]
    · positivity
  exact (atomic_prefix_split h t N hf hQ).trans ((add_le_add hh he).trans (by linarith))

theorem AtomicData.eventual_crude (h : AtomicData p q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, ((p t : ℝ) + 4) * atomicLen q t ≤ η * atomicLen q (t+1) := by
  have ht : Tendsto (fun j => (p j : ℝ) / q j + 4 * (q j : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using h.sparse.add (h.summable.tendsto_atTop_zero.const_mul 4)
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with t ht'
  have hq : 0 < (q t : ℝ) := by exact_mod_cast h.qpos t
  rw [atomicLen, Nat.cast_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp ?_) (Nat.cast_nonneg _)
  rw [add_div, div_eq_mul_inv 4]
  exact ht'.le

theorem AtomicData.next_level (h : AtomicData p q) (j N : ℕ) (hN : atomicLen q j ≤ N) :
    ∃ t ≥ j, atomicLen q t ≤ N ∧ N < atomicLen q (t+1) := by
  have ht : ∃ k, N < atomicLen q (k+1) :=
    ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N) (h.len_strict.id_le _)⟩
  let t := Nat.find ht
  have ht' : N < atomicLen q (t+1) := Nat.find_spec ht
  have hj : j < t+1 := h.len_strict.lt_iff_lt.mp (hN.trans_lt ht')
  refine ⟨t, Nat.le_of_lt_succ hj, ?_, ht'⟩
  by_cases h0 : t = 0
  · have : j = t := by omega
    rwa [← this]
  · have hs : ¬ N < atomicLen q (t-1+1) :=
      Nat.find_min ht (show t-1 < t by omega)
    rw [Nat.sub_add_cancel (by omega)] at hs
    exact le_of_not_gt hs

theorem AtomicStarts.test_bound {a : Word} (ha : AtomicStarts p q a)
    (h : AtomicData p q) (j : ℕ) (hf : AtomicTest (2 * atomicLen q j) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖atomicSum a f N‖ ≤ ε*N := by
  let η := ε / 3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨u, hu⟩ := eventually_atTop.1 (h.eventual_crude hη)
  have ht : Tendsto (fun t => (p t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.grow
  obtain ⟨v, hv⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (4 / η)))
  filter_upwards [eventually_ge_atTop (atomicLen q (max (max j u) v + 1))] with N hN
  obtain ⟨s, hs, hn, hn'⟩ := h.next_level _ _ hN
  have he : atomicSum a f N = atomicESum p q (s+1) f N := by
    refine sum_congr rfl fun n hmem => ?_
    rw [ha.letter ((mem_range.mp hmem).trans hn')]
  have hp : 4 ≤ η * p s := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (hv s (by omega))
  have hd : 2 * atomicLen q j ∣ 2 * atomicLen q s :=
    Nat.mul_dvd_mul_left _ (atomicLen_dvd (by omega) _)
  rw [he, show ε = 3 * η from by unfold η; ring]
  apply atomic_fine_prefix h s N hf hd hn hη hp
  intro g hg r _
  cases s with
  | zero => omega
  | succ t =>
    exact (atomic_crude_prefix h t r hg
      (Nat.mul_dvd_mul_left _ (atomicLen_dvd (by omega) _))).trans (hu t (by omega))

theorem AtomicStarts.residues {a : Word} (ha : AtomicStarts p q a)
    (h : AtomicData p q) (j : ℕ) : AtomicResidues a (2 * atomicLen q j) := by
  intro r _
  let Q := 2 * atomicLen q j
  let f (n : ℕ) : ℂ := if n%Q = r then 1 else 0
  have hf : AtomicTest Q f := by
    constructor
    · intro n; unfold f; split <;> simp
    · intro n; simp [f]
  have ht := atomicSum_limit (a := a) (x := f) (fun _ he => ha.test_bound h j hf he)
  simpa only [atomicSum, f, Q, mul_ite, mul_one, mul_zero] using ht

end StationaryWords.Shift
