-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Words
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

open scoped Classical ENNReal

private def decodeWord {R : ℝ} (z : Word R) : Signs :=
  fun n => decide ((z n : ℂ) = 1)

private def decodeGrid {k : ℕ} {R : ℝ} (z : Grid k 2 R) : Vertex k 2 → Signs :=
  fun i => decodeWord (z i)

private lemma measurable_decodeWord {R : ℝ} : Measurable (decodeWord (R := R)) := by
  refine measurable_pi_iff.mpr fun n => ?_
  have h1 : Measurable (fun z : Word R => (z n : ℂ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply n)
  have h3 : MeasurableSet {z : Word R | (z n : ℂ) = 1} :=
    h1 (measurableSet_singleton 1)
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : (fun x : Word R => decodeWord x n) ⁻¹' {false} = {z : Word R | (z n : ℂ) = 1}ᶜ := by
      ext z; simp [decodeWord]
    rw [this]
    exact h3.compl
  · have : (fun x : Word R => decodeWord x n) ⁻¹' {true} = {z : Word R | (z n : ℂ) = 1} := by
      ext z; simp [decodeWord]
    rw [this]
    exact h3

private lemma measurable_decodeGrid {k : ℕ} {R : ℝ} :
    Measurable (decodeGrid (k := k) (R := R)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact measurable_decodeWord.comp (measurable_pi_apply i)

private lemma measurable_signEmbedding {R : ℝ} (hR : 1 ≤ R) :
    Measurable (signEmbedding hR) := by
  refine measurable_pi_iff.mpr fun n => ?_
  refine Measurable.subtype_mk ?_
  have h1 : Measurable (fun z : Signs => z n) := measurable_pi_apply n
  have h2 : Measurable sign := measurable_of_countable _
  exact h2.comp h1

private lemma decodeWord_signEmbedding {R : ℝ} (hR : 1 ≤ R) (s : Signs) :
    decodeWord (signEmbedding hR s) = s := by
  ext n
  have hcoe : ((signEmbedding hR s n : Disk R) : ℂ) = sign (s n) := rfl
  change decide (((signEmbedding hR s n : Disk R) : ℂ) = 1) = s n
  rw [hcoe]
  cases s n <;> simp [sign]
  norm_num

private lemma decodeWord_shift {R : ℝ} (t : ℤ) (z : Word R) :
    decodeWord (shift t z) = shift t (decodeWord z) := rfl

private lemma decodeGrid_together {k : ℕ} {R : ℝ} (t : ℤ) (z : Grid k 2 R) :
    decodeGrid (together t z) = together t (decodeGrid z) := rfl

private lemma measurableSet_fixed_decodeWord {R : ℝ} (hR : 1 ≤ R) :
    MeasurableSet {z : Word R | signEmbedding hR (decodeWord z) = z} := by
  have h1 : Measurable (fun z : Word R => signEmbedding hR (decodeWord z)) :=
    (measurable_signEmbedding hR).comp measurable_decodeWord
  have : {z : Word R | signEmbedding hR (decodeWord z) = z} =
      ⋂ n : ℤ, {z : Word R | (signEmbedding hR (decodeWord z) n : ℂ) = (z n : ℂ)} := by
    ext z
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h n; rw [h]
    · intro h
      funext n
      exact Subtype.ext (h n)
  rw [this]
  refine MeasurableSet.iInter fun n => ?_
  have hm1 : Measurable (fun z : Word R => (signEmbedding hR (decodeWord z) n : ℂ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply n).comp h1)
  have hm2 : Measurable (fun z : Word R => (z n : ℂ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply n)
  exact measurableSet_eq_fun hm1 hm2

private lemma ae_signEmbedding_decodeWord {R : ℝ} (hR : 1 ≤ R) (ν : Measure Signs) :
    ∀ᵐ z ∂(ν.map (signEmbedding hR)), signEmbedding hR (decodeWord z) = z := by
  rw [ae_map_iff (measurable_signEmbedding hR).aemeasurable (measurableSet_fixed_decodeWord hR)]
  filter_upwards with s
  simp [decodeWord_signEmbedding]

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

private lemma compatible_imp_prod_eq_one {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (z : Grid k 2 R) (hfix : ∀ i, signEmbedding hR (decodeWord (z i)) = z i)
    (hcomp : Compatible z) :
    ∀ n, (∏ i : Vertex k 2, signs (decodeGrid z i) n) = 1 := by
  intro n
  let a : Fin k → (Bool ↪ Fin 2) := fun _ => boolEquivFin2.toEmbedding
  have hc := hcomp a n
  let e : (Fin k → Bool) ≃ Vertex k 2 := Equiv.piCongrRight fun _ => boolEquivFin2
  have hraw : ∀ ω : Fin k → Bool,
      raw (z (fun i => a i (ω i))) n = signs (decodeGrid z (e ω)) n := by
    intro ω
    have hi : z (e ω) = signEmbedding hR (decodeWord (z (e ω))) := (hfix (e ω)).symm
    have heq : (fun i => a i (ω i)) = e ω := rfl
    rw [heq, hi]
    rfl
  have htot : (∏ i : Vertex k 2, signs (decodeGrid z i) n) =
      ∏ ω : Fin k → Bool, raw (z (fun i => a i (ω i))) n := by
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun ω _ => ?_
    exact (hraw ω).symm
  rw [htot]
  have hsplit : (∏ ω : Fin k → Bool, raw (z (fun i => a i (ω i))) n) =
      (∏ ω : Fin k → Bool with evenCorner ω = true, raw (z (fun i => a i (ω i))) n) *
      (∏ ω : Fin k → Bool with ¬ (evenCorner ω = true), raw (z (fun i => a i (ω i))) n) := by
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ω => evenCorner ω = true) _).symm
  rw [hsplit, hc]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ω _ => ?_
  rw [hraw ω]
  exact sign_mul_self _

theorem sign_repeat {k : ℕ} {R : ℝ} (hR : 1 ≤ R) (ν : Measure Signs)
    (hp : ParityDiagonal k ν) : ForcesRepeat k 2 (ν.map (signEmbedding hR)) := by
  intro κ ⟨hstat, hmarg, hcomp⟩
  let κ' : Measure (Vertex k 2 → Signs) := κ.map decodeGrid
  have hm_together : Measurable (together 1 : (Vertex k 2 → Signs) → (Vertex k 2 → Signs)) :=
    measurable_pi_iff.mpr fun i => (measurable_shift 1).comp (measurable_pi_apply i)
  have hstat' : Stationary (together 1) κ' := by
    refine ⟨?_, ?_⟩
    · haveI := hstat.1
      exact ⟨by rw [Measure.map_apply measurable_decodeGrid MeasurableSet.univ, preimage_univ, measure_univ]⟩
    · refine ⟨hm_together, ?_⟩
      rw [Measure.map_map hm_together measurable_decodeGrid]
      have hcomm : (together 1 : (Vertex k 2 → Signs) → _) ∘ decodeGrid =
          decodeGrid ∘ (together 1 : Grid k 2 R → _) := by
        ext z i n; rfl
      rw [hcomm, ← Measure.map_map measurable_decodeGrid hstat.2.measurable, hstat.2.map_eq]
  have hmarg' : ∀ i, κ'.map (fun s => s i) = ν := by
    intro i
    rw [Measure.map_map (measurable_pi_apply i) measurable_decodeGrid]
    have hcomp_i : (fun s : Vertex k 2 → Signs => s i) ∘ decodeGrid =
        decodeWord ∘ (fun z : Grid k 2 R => z i) := rfl
    rw [hcomp_i, ← Measure.map_map measurable_decodeWord (measurable_pi_apply i), hmarg i]
    rw [Measure.map_map measurable_decodeWord (measurable_signEmbedding hR)]
    have hid : decodeWord ∘ signEmbedding hR = id := funext (decodeWord_signEmbedding hR)
    rw [hid, Measure.map_id]
  have hfix_i : ∀ i : Vertex k 2, ∀ᵐ z ∂κ, signEmbedding hR (decodeWord (z i)) = z i := by
    intro i
    have h1 := ae_signEmbedding_decodeWord hR ν
    rw [← hmarg i] at h1
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1
  have hfix_all : ∀ᵐ z ∂κ, ∀ i : Vertex k 2, signEmbedding hR (decodeWord (z i)) = z i :=
    ae_all_iff.mpr hfix_i
  have hprod_z : ∀ᵐ z ∂κ, ∀ n, (∏ i : Vertex k 2, signs (decodeGrid z i) n) = 1 := by
    filter_upwards [hfix_all, hcomp] with z hfz hcz
    exact compatible_imp_prod_eq_one hR z hfz hcz
  have hm_prod_set : MeasurableSet {s : Vertex k 2 → Signs | ∀ n, (∏ i, signs (s i) n) = 1} := by
    have : {s : Vertex k 2 → Signs | ∀ n, (∏ i, signs (s i) n) = 1} =
        ⋂ n : ℤ, {s : Vertex k 2 → Signs | (∏ i, signs (s i) n) = 1} := by
      ext s; simp
    rw [this]
    refine MeasurableSet.iInter fun n => ?_
    have hm_fn : Measurable (fun s : Vertex k 2 → Signs => ∏ i : Vertex k 2, signs (s i) n) := by
      refine Finset.measurable_prod Finset.univ fun i _ => ?_
      have h1 : Measurable (fun s : Vertex k 2 → Signs => s i n) :=
        (measurable_pi_apply n).comp (measurable_pi_apply i)
      exact (measurable_of_countable sign).comp h1
    exact hm_fn (measurableSet_singleton 1)
  have hprod' : ∀ᵐ s ∂κ', ∀ n, (∏ i, signs (s i) n) = 1 := by
    rw [ae_map_iff measurable_decodeGrid.aemeasurable hm_prod_set]
    exact hprod_z
  have hrep' : ∀ᵐ s ∂κ', Repeated s := hp κ' hstat' hmarg' hprod'
  have hrep_z : ∀ᵐ z ∂κ, Repeated (decodeGrid z) :=
    ae_of_ae_map measurable_decodeGrid.aemeasurable hrep'
  filter_upwards [hrep_z, hfix_all] with z ⟨i, j, hij, heq⟩ hfz
  refine ⟨i, j, hij, ?_⟩
  rw [← hfz i, ← hfz j]
  exact congrArg (signEmbedding hR) heq

end StationaryWords.Words.Grids
