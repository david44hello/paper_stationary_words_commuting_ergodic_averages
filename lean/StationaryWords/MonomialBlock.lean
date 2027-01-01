-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MonomialData
public import StationaryWords.FaceData
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private lemma raw_shift {R : ℝ} (t : ℤ) (x : Word R) :
    raw (shift t x) = shift t (raw x) := rfl

private lemma norm_raw_le {R : ℝ} (x : Word R) (n : ℤ) :
    ‖raw x n‖ ≤ max 1 R := by
  have h : (x n : ℂ) ∈ Metric.closedBall (0 : ℂ) R := (x n).2
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact le_trans h (le_max_right 1 R)

private lemma norm_letter_raw_le {R : ℝ} (v : ℤ × Bool) (x : Word R) :
    ‖letter v (raw x)‖ ≤ max 1 R := by
  unfold letter
  split_ifs
  · rw [norm_star]
    exact norm_raw_le x v.1
  · exact norm_raw_le x v.1

private lemma norm_letter_unit {c : Seq} (hc : ∀ n, ‖c n‖ = 1) (v : ℤ × Bool) :
    ‖letter v c‖ = 1 := by
  unfold letter
  split_ifs
  · rw [norm_star, hc]
  · exact hc v.1

private lemma norm_monoValue_raw_le {R : ℝ} (l : Monomial) (x : Word R) :
    ‖monoValue l (raw x)‖ ≤ (max 1 R) ^ l.length := by
  induction l with
  | nil =>
    simp [monoValue]
  | cons v vs ih =>
    simp only [monoValue, List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
    exact mul_le_mul (norm_letter_raw_le v x) ih (norm_nonneg _) (by positivity)

private lemma norm_monoSeq_unit {c : Seq} (hc : ∀ n, ‖c n‖ = 1) (l : Monomial) (n : ℤ) :
    ‖monoSeq l c n‖ = 1 := by
  unfold monoSeq
  induction l with
  | nil =>
    simp [monoValue]
  | cons v vs ih =>
    change ‖letter v (shift n c) * monoValue vs (shift n c)‖ = 1
    rw [norm_mul]
    have hv : ‖letter v (shift n c)‖ = 1 := by
      apply norm_letter_unit
      intro m
      exact hc (n + m)
    rw [hv, ih, one_mul]

private lemma letter_mul (v : ℤ × Bool) (a b : Seq) :
    letter v (fun m => a m * b m) = letter v a * letter v b := by
  unfold letter
  split_ifs
  · simp [mul_comm]
  · rfl

private lemma norm_letter_diff {R : ℝ} (v : ℤ × Bool) (x y : Word R) (c : Seq) (n : ℤ) :
    ‖letter v (shift n (raw x)) - letter v (shift n c) * letter v (shift n (raw y))‖ =
      ‖raw x (n + v.1) - c (n + v.1) * raw y (n + v.1)‖ := by
  rw [← letter_mul v (shift n c) (shift n (raw y))]
  unfold letter
  split_ifs
  · rw [← star_sub, norm_star]
    rfl
  · rfl

private lemma ravg_mono {f g : ℤ → ℝ} {L : ℕ}
    (h : ∀ n : ℤ, f n ≤ g n) :
    ravg f L ≤ ravg g L := by
  unfold ravg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h ↑i)) (Nat.cast_nonneg L)

private lemma ravg_add (f g : ℤ → ℝ) (L : ℕ) :
    ravg (fun n => f n + g n) L = ravg f L + ravg g L := by
  unfold ravg
  rw [Finset.sum_add_distrib, add_div]

private lemma ravg_const_mul (a : ℝ) (f : ℤ → ℝ) (L : ℕ) :
    ravg (fun n => a * f n) L = a * ravg f L := by
  unfold ravg
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma blockError_letter {R : ℝ} {L : ℕ} {ε : ℝ} {x y : Word R} {c : Seq}
    (v : ℤ × Bool)
    (hxy : BlockError L ε (raw x) (fun n => c n * raw y n)) (t : ℤ) :
    ravg (fun n =>
      ‖letter v (shift (t + n) (raw x)) -
        letter v (shift (t + n) c) * letter v (shift (t + n) (raw y))‖) L ≤ ε := by
  have h1 : (fun n : ℤ =>
      ‖letter v (shift (t + n) (raw x)) -
        letter v (shift (t + n) c) * letter v (shift (t + n) (raw y))‖) =
      (fun n : ℤ => ‖raw x ((t + v.1) + n) - c ((t + v.1) + n) * raw y ((t + v.1) + n)‖) := by
    ext n
    rw [norm_letter_diff]
    have hadd : t + n + v.1 = t + v.1 + n := by ring
    rw [hadd]
  rw [h1]
  exact hxy (t + v.1)

private lemma testSeq_monoTest_cons {R : ℝ} (v : ℤ × Bool) (vs : Monomial) (x : Word R) (n : ℤ) :
    testSeq (monoTest R (v :: vs)) x n =
      letter v (shift n (raw x)) * testSeq (monoTest R vs) x n := by
  simp [testSeq, monoTest, monoValue, raw_shift]

private lemma monoSeq_cons (v : ℤ × Bool) (vs : Monomial) (c : Seq) (n : ℤ) :
    monoSeq (v :: vs) c n = letter v (shift n c) * monoSeq vs c n := by
  simp [monoSeq, monoValue]

private lemma norm_testSeq_monoTest_le {R : ℝ} (l : Monomial) (x : Word R) (n : ℤ) :
    ‖testSeq (monoTest R l) x n‖ ≤ (max 1 R) ^ l.length := by
  exact norm_monoValue_raw_le l (shift n x)

theorem monomial_block {R : ℝ} (l : Monomial) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L : ℕ} {ε : ℝ} {x y : Word R} {c : Seq},
      1 ≤ L → 0 < ε → (∀ n, ‖c n‖ = 1) →
      BlockError L ε (raw x) (fun n => c n * raw y n) →
      BlockError L (D * ε) (testSeq (monoTest R l) x)
        (fun n => monoSeq l c n * testSeq (monoTest R l) y n) := by
  induction l with
  | nil =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro L ε x y c _ hε _ _ t
    have hzero : (fun n : ℤ =>
        ‖testSeq (monoTest R []) x (t + n) -
          monoSeq [] c (t + n) * testSeq (monoTest R []) y (t + n)‖) = fun _ => 0 := by
      ext n
      simp [testSeq, monoTest, monoSeq, monoValue]
    rw [hzero]
    unfold ravg
    simp only [Finset.sum_const_zero, zero_div, one_mul]
    exact le_of_lt hε
  | cons v vs ih =>
    rcases ih with ⟨D₀, hD₀, hih⟩
    let M : ℝ := max 1 R
    have hM : 1 ≤ M := le_max_left 1 R
    have hM0 : 0 ≤ M := le_trans zero_le_one hM
    refine ⟨M ^ vs.length + M * D₀, by positivity, ?_⟩
    intro L ε x y c hL hε hc hxy t
    have hprev := hih hL hε hc hxy t
    have hhead := blockError_letter v hxy t
    have hpoint : ∀ n : ℤ,
        ‖testSeq (monoTest R (v :: vs)) x (t + n) -
          monoSeq (v :: vs) c (t + n) * testSeq (monoTest R (v :: vs)) y (t + n)‖ ≤
        M ^ vs.length *
          ‖letter v (shift (t + n) (raw x)) -
            letter v (shift (t + n) c) * letter v (shift (t + n) (raw y))‖ +
        M *
          ‖testSeq (monoTest R vs) x (t + n) -
            monoSeq vs c (t + n) * testSeq (monoTest R vs) y (t + n)‖ := by
      intro n
      rw [testSeq_monoTest_cons, testSeq_monoTest_cons, monoSeq_cons]
      set A₁ := letter v (shift (t + n) (raw x))
      set B₁ := testSeq (monoTest R vs) x (t + n)
      set C₁ := letter v (shift (t + n) c)
      set A₂ := letter v (shift (t + n) (raw y))
      set B₂ := testSeq (monoTest R vs) y (t + n)
      set C₂ := monoSeq vs c (t + n)
      have hsplit : A₁ * B₁ - (C₁ * C₂) * (A₂ * B₂) =
          (A₁ - C₁ * A₂) * (C₂ * B₂) + A₁ * (B₁ - C₂ * B₂) := by ring
      rw [hsplit]
      have htri := norm_add_le ((A₁ - C₁ * A₂) * (C₂ * B₂)) (A₁ * (B₁ - C₂ * B₂))
      refine le_trans htri (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, mul_comm]
        have hC₂ : ‖C₂‖ = 1 := norm_monoSeq_unit hc vs (t + n)
        have hB₂ : ‖B₂‖ ≤ M ^ vs.length := norm_testSeq_monoTest_le vs y (t + n)
        rw [hC₂, one_mul]
        exact mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _)
      · rw [norm_mul]
        have hA₁ : ‖A₁‖ ≤ M := by
          dsimp only [A₁, M]
          rw [← raw_shift]
          exact norm_letter_raw_le v (shift (t + n) x)
        exact mul_le_mul_of_nonneg_right hA₁ (norm_nonneg _)
    calc
      ravg (fun n =>
          ‖testSeq (monoTest R (v :: vs)) x (t + n) -
            monoSeq (v :: vs) c (t + n) * testSeq (monoTest R (v :: vs)) y (t + n)‖) L
        ≤ ravg (fun n =>
            M ^ vs.length *
              ‖letter v (shift (t + n) (raw x)) -
                letter v (shift (t + n) c) * letter v (shift (t + n) (raw y))‖ +
            M *
              ‖testSeq (monoTest R vs) x (t + n) -
                monoSeq vs c (t + n) * testSeq (monoTest R vs) y (t + n)‖) L :=
          ravg_mono hpoint
      _ = M ^ vs.length * ravg (fun n =>
            ‖letter v (shift (t + n) (raw x)) -
              letter v (shift (t + n) c) * letter v (shift (t + n) (raw y))‖) L +
          M * ravg (fun n =>
            ‖testSeq (monoTest R vs) x (t + n) -
              monoSeq vs c (t + n) * testSeq (monoTest R vs) y (t + n)‖) L := by
          rw [ravg_add, ravg_const_mul, ravg_const_mul]
      _ ≤ M ^ vs.length * ε + M * (D₀ * ε) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hhead (pow_nonneg hM0 _)
          · exact mul_le_mul_of_nonneg_left hprev hM0
      _ = (M ^ vs.length + M * D₀) * ε := by ring

end StationaryWords.Words.Grids
