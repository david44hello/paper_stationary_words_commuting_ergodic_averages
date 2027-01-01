-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Uniform
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory
open scoped Classical

/-! ## The distinguished words of Theorem 5.3

A chain uses half-open integer intervals. A sample assignment uses the
paper's inclusive natural endpoints, with the first letter at time one. -/

/-- Partition the interval from `s` up to but excluding `t` into old tiles. -/
inductive TileChain (m : ℕ) (T : TileFamily) (x : Word) : ℤ → ℤ → Prop
  | nil (s : ℤ) : TileChain m T x s s
  | cons {s t : ℤ} {d : ℕ} (lo : m ≤ d) (hi : d ≤ m+1)
      (tile : wordWindow s d x ∈ T d) (rest : TileChain m T x (s+d) t) :
      TileChain m T x s t

def TileConcat (m : ℕ) (T : TileFamily) {d : ℕ} (v : Fin d → Bool) : Prop :=
  ∃ x : Word, wordWindow 1 d x = v ∧ TileChain m T x 1 (1+d)

def TileGood (j : ℕ) (ν : Walks.Law) (δ : ℝ) {d : ℕ} (v : Fin d → Bool) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ j → ∀ u : Fin b → Bool,
    |tileFrequency v u - Walks.patternProb ν u| ≤ δ

/-- All admissible new tiles, including those made by the reading rule. -/
def nextTiles {m : ℕ} (T : TileFamily) (W : Fin m → Bool) (j M : ℕ)
    (ν : Walks.Law) (δ : ℝ) : TileFamily :=
  fun d => {v | M ≤ d ∧ d ≤ M+1 ∧ TileConcat m T v ∧
    (∃ n, tileContains v W n) ∧ (∃ n, tileContains v (fun i => !(W i)) n) ∧
    TileGood j ν (4*δ) v}

/-- First assigned interval starts at A. Later ones start just after the preceding end. -/
def slotStart (j A : ℕ) : ℕ → ℕ
  | 0 => A
  | i+1 => slotStart j (2^(j+1)*A + 1) i

def slotEnd (j A i : ℕ) : ℕ := 2^(j+1) * slotStart j A i

/-- Each listed sample needs frequency control on its assigned interval.
The tail word `z` must separately satisfy the tiling and tail frequency conditions. -/
structure TileSamples (m : ℕ) (T : TileFamily) (j A M : ℕ)
    (ν : Walks.Law) (δ : ℝ) (xs : List Word) (z : Word) : Prop where
  tiled : ∀ x ∈ xs, x ∈ tiledWords m T
  good : ∀ i : Fin xs.length, let L := slotStart j A i.val
                             let B := slotEnd j A i.val
                             TileGood j ν δ (wordWindow L (B-L+1) xs[i])
  tail_tiled : z ∈ tiledWords m T
  tail_good : let L := slotStart j A xs.length
              TileGood j ν δ (wordWindow L (M-L+1) z)

/-- Explicit size tests for the finite construction. -/
structure TileSizes (m j A M k : ℕ) (δ : ℝ) : Prop where
  pos : 0 < m
  tol : 0 ≤ δ
  initial : 2*m + m^2 < A
  wide : 2*(m^2+m) ≤ A
  fit : 2*slotStart j A k ≤ M
  changes : ((2*(m^2+m) : ℕ) : ℝ) ≤ δ * A
  budget : (A : ℝ) + ((k : ℝ)+1) * (2*((m^2+m : ℕ) : ℝ) + j) + j ≤ 3*δ*M

/-- All full names extending the tile inherit the assigned matches at absolute times. -/
def TileMatches (j A : ℕ) (δ : ℝ) (xs : List Word) {d : ℕ} (v : Fin d → Bool) : Prop :=
  ∀ w : Word, wordWindow 1 d w = v → ∀ i : Fin xs.length,
    let L := slotStart j A i.val
    let B := slotEnd j A i.val
    A ≤ L ∧ 2*L ≤ B ∧ B ≤ d ∧
      (((Finset.Icc L B).filter fun n : ℕ => w n ≠ xs[i] n).card : ℝ) ≤ δ * (B-L+1 : ℕ)

/-- The short and long words both begin with W and its negative. -/
structure DistinguishedTile {m : ℕ} (T : TileFamily) (W : Fin m → Bool)
    (j A M : ℕ) (ν : Walks.Law) (δ : ℝ) (xs : List Word)
    {d : ℕ} (v : Fin d → Bool) : Prop where
  mem : v ∈ nextTiles T W j M ν δ d
  first : tileContains v W 0
  second : tileContains v (fun i => !(W i)) m
  matches_samples : TileMatches j A δ xs v

/-! ## Basic operations on chains -/

variable {m j A M d k : ℕ} {T : TileFamily} {W : Fin m → Bool}
    {ν : Walks.Law} {δ : ℝ} {xs : List Word} {x y z c : Word} {s t r : ℤ}

theorem TileChain.le (h : TileChain m T x s t) : s ≤ t := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ _ _ ih => omega

theorem TileChain.append (h : TileChain m T x s t) (g : TileChain m T x t r) :
    TileChain m T x s r := by
  induction h with
  | nil => exact g
  | cons lo hi tile _ ih => exact .cons lo hi tile (ih g)

theorem TileChain.transport (h : TileChain m T x s t) (a : ℤ)
    (eq : ∀ i : ℤ, s ≤ i → i < t → y (i+a) = x i) :
    TileChain m T y (s+a) (t+a) := by
  induction h with
  | nil => exact .nil _
  | @cons s t d lo hi tile rest ih =>
    have hw : wordWindow (s+a) d y = wordWindow s d x := by
      funext i
      have := rest.le
      unfold wordWindow
      rw [show s+a+i.val = s+i.val+a by omega]
      exact eq _ (by omega) (by omega)
    refine .cons lo hi (hw.symm ▸ tile) ?_
    rw [show s+a+d = s+d+a by omega]
    exact ih fun i hi ht => eq i (by omega) ht

theorem TileChain.congr (h : TileChain m T x s t)
    (eq : ∀ i : ℤ, s ≤ i → i < t → y i = x i) : TileChain m T y s t := by
  simpa using h.transport (y := y) 0 (by simpa using eq)

theorem TileChain.window (h : TileChain m T x s (s+d)) :
    TileConcat m T (wordWindow s d x) := by
  refine ⟨fun i => x (i - (1-s)), ?_, ?_⟩
  · funext i
    simp only [wordWindow]
    congr 1
    omega
  · have ht := h.transport (y := fun i => x (i - (1-s))) (1-s) (by simp)
    rwa [show s+(1-s) = 1 by omega, show s+d+(1-s) = 1+d by omega] at ht

theorem TileConcat.chain (h : TileConcat m T (wordWindow s d x)) :
    TileChain m T x s (s+d) := by
  obtain ⟨y, he, hy⟩ := h
  have ht := hy.transport (y := x) (s-1) (by
    intro i hi hi'
    have hw := congrFun he (⟨(i-1).toNat, by omega⟩ : Fin d)
    simp only [wordWindow] at hw
    rwa [show 1+((i-1).toNat : ℤ) = i by omega,
      show s+((i-1).toNat : ℤ) = i+(s-1) by omega, eq_comm] at hw)
  rwa [show 1+(s-1) = s by omega, show 1+d+(s-1) = s+d by omega] at ht

/-- The no-interior-cut condition prevents overshooting the terminal cut. -/
theorem TileCuts.chain (hc : TileCuts m T x c) (hm : 0 < m) {s : ℤ}
    (hs : c s = true) (ht : c t = true) (hle : s ≤ t) : TileChain m T x s t := by
  by_cases he : s = t
  · subst s
    exact .nil _
  obtain ⟨d, lo, hi, hv, hnext, hgap⟩ := hc.next_tile hs
  have hstep : s + d ≤ t := by
    by_contra! hh
    have h := congrFun hgap (⟨(t-s-1).toNat, by omega⟩ : Fin (d-1))
    simp only [wordWindow, show s+1+((t-s-1).toNat : ℤ) = t by omega, ht] at h
    contradiction
  exact .cons lo hi hv (hc.chain hm hnext ht hstep)
termination_by (t-s).toNat
decreasing_by omega

/-- Splice at an integer boundary without moving either trajectory. -/
def tileJoin (t : ℤ) (x y : Word) : Word := fun i => if i < t then x i else y i

theorem TileChain.join (h : TileChain m T x s t) (g : TileChain m T y t r) :
    TileChain m T (tileJoin t x y) s r :=
  (h.congr (y := tileJoin t x y) fun _ _ hi => ite_eq_left hi).append
    (g.congr fun _ hi _ => ite_eq_right (not_lt_of_ge hi))

theorem exists_tile_word (s : ℤ) (v : Fin d → Bool) : ∃ x, wordWindow s d x = v := by
  refine ⟨fun i => if h : (i-s).toNat < d then v ⟨_, h⟩ else false, ?_⟩
  funext i
  simp [wordWindow]

private theorem fill_count (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (s : ℤ) (q a : ℕ) (ha : a ≤ q) : ∃ x, TileChain m T x s (s + (q*m+a : ℕ)) := by
  induction q generalizing a s with
  | zero =>
    have : a = 0 := by omega
    simpa [this] using (show ∃ x, TileChain m T x s s from ⟨fun _ => false, .nil _⟩)
  | succ q ih =>
    let d := m + min a 1
    have hl : m ≤ d := by unfold d; omega
    have hu : d ≤ m+1 := by unfold d; omega
    obtain ⟨v, hv⟩ := hT d hl hu
    obtain ⟨x, hx⟩ := exists_tile_word s v
    obtain ⟨y, hy⟩ := ih (s+d) (a-1) (by omega)
    have he : s + ((q+1)*m+a : ℕ) = s + d + (q*m+(a-1) : ℕ) := by
      rw [Nat.succ_mul]
      unfold d
      omega
    rw [he]
    exact ⟨_, TileChain.join (.cons hl hu (hx.symm ▸ hv) (.nil _)) hy⟩

/-- Division by m produces q tiles with exactly the remainder many long tiles. -/
theorem exists_tile_fill (hm : 0 < m) (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (s t : ℤ) (hst : s + (m^2 : ℕ) ≤ t) : ∃ x, TileChain m T x s t := by
  let n := (t-s).toNat
  have hq : m ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by
    rw [← sq]
    unfold n
    omega)
  obtain ⟨x, hx⟩ := fill_count hT s (n/m) (n%m) ((Nat.mod_lt _ hm).le.trans hq)
  rw [Nat.mul_comm, Nat.div_add_mod, show s + n = t by unfold n; omega] at hx
  exact ⟨x, hx⟩

/-! ## Geometry of the assignment -/

theorem slotEnd_ge (j A i : ℕ) : 2 * slotStart j A i ≤ slotEnd j A i :=
  Nat.mul_le_mul_right _ (by
    rw [pow_succ]
    have : 0 < 2^j := by positivity
    omega)

theorem slotStart_succ (j A i : ℕ) :
    slotStart j A (i+1) = slotEnd j A i + 1 := by
  induction i generalizing A with
  | zero => rfl
  | succ i ih => exact ih (2^(j+1)*A+1)

theorem slotStart_mono (j A : ℕ) : StrictMono (slotStart j A) :=
  strictMono_nat_of_lt_succ fun i => by rw [slotStart_succ]; have := slotEnd_ge j A i; omega

theorem slotStart_ge (j A i : ℕ) : A ≤ slotStart j A i :=
  (slotStart_mono j A).monotone (Nat.zero_le i)

theorem slotEnd_lt (j A : ℕ) {i k : ℕ} (hi : i < k) : slotEnd j A i < slotStart j A k := by
  have h := (slotStart_mono j A).monotone (Nat.succ_le_of_lt hi)
  rwa [slotStart_succ] at h

theorem TileMatches.of_mem {v : Fin d → Bool} (h : TileMatches j A δ xs v)
    (hw : wordWindow 1 d y = v) (hx : x ∈ xs) :
    ∃ L B : ℕ, A ≤ L ∧ 2*L ≤ B ∧ B ≤ d ∧ B = 2^(j+1)*L ∧
      (((Finset.Icc L B).filter fun n : ℕ => y n ≠ x n).card : ℝ) ≤ δ * (B-L+1 : ℕ) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨hl, hb, hd, he⟩ := h y hw i
  exact ⟨_, _, hl, hb, hd, rfl, he⟩

theorem DistinguishedTile.nested {v : Fin d → Bool}
    (h : DistinguishedTile T W j A M ν δ xs v) :
    ∃ hmd : m ≤ d, ∀ i : Fin m, v (Fin.castLE hmd i) = W i := by
  obtain ⟨hmd, he⟩ := h.first
  refine ⟨by omega, fun i => ?_⟩
  simpa [Fin.castLE] using congrFun he i

/-! ## Copying through complete old blocks -/

/-- The middle is fixed even if the old cuts have an arbitrary phase. -/
def TileCore (m L B : ℕ) (y x : Word) : Prop :=
  ∀ n : ℕ, L + (m^2+m) ≤ n → n + (m^2+m) ≤ B → y n = x n

def SlotCopies (m j A : ℕ) (xs : List Word) (y : Word) : Prop :=
  ∀ i : Fin xs.length, TileCore m (slotStart j A i.val) (slotEnd j A i.val) y xs[i]

variable {L B : ℕ}

theorem TileCore.changes (hc : TileCore m L B y x) :
    ((Finset.Icc L B).filter fun n : ℕ => y n ≠ x n).card ≤ 2*(m^2+m) := by
  let R := m^2+m
  have hs : ((Finset.Icc L B).filter fun n : ℕ => y n ≠ x n) ⊆
      Finset.Ico L (L+R) ∪ Finset.Ico (B+1-R) (B+1) := by
    intro n hn
    obtain ⟨hn, ne⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    simp only [Finset.mem_union, Finset.mem_Ico]
    by_cases h : n < L+R
    · exact Or.inl ⟨hl, h⟩
    by_cases h' : B+1-R ≤ n
    · exact Or.inr ⟨h', by omega⟩
    exact (ne (hc n (by change L+R ≤ n; omega) (by change n+R ≤ B; omega))).elim
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Ico, Nat.card_Ico]
  change _ ≤ 2*R
  omega

theorem TileCore.congr (hc : TileCore m L B y x)
    (he : ∀ n : ℕ, L + (m^2+m) ≤ n → n + (m^2+m) ≤ B → z n = y n) :
    TileCore m L B z x := fun n hl hu => (he n hl hu).trans (hc n hl hu)

theorem SlotCopies.congr (hc : SlotCopies m j A xs y)
    (he : ∀ n : ℕ, A ≤ n → n < slotStart j A xs.length → z n = y n) :
    SlotCopies m j A xs z := by
  intro i
  apply (hc i).congr
  intro n hl hu
  have := slotStart_ge j A i.val
  have := slotEnd_lt j A i.isLt
  exact he n (by omega) (by omega)

/-- Offset of the first cut weakly to the right of s. -/
theorem TileCuts.first_cut (h : TileCuts m T x c) (s : ℤ) :
    ∃ i : ℕ, i ≤ m ∧ c (s+i) = true ∧ ∀ n : ℕ, n < i → c (s+n) = false := by
  obtain ⟨a, ha⟩ := (h s).1
  have he : ∃ n : ℕ, c (s+n) = true := ⟨a.val, ha⟩
  refine ⟨Nat.find he, (Nat.find_min' he ha).trans (Nat.le_of_lt_succ a.isLt),
    Nat.find_spec he, ?_⟩
  intro n hn
  exact Bool.eq_false_iff.mpr (Nat.find_min he hn)

/-- Offset of the last cut weakly to the left of s. -/
theorem TileCuts.last_cut (h : TileCuts m T x c) (s : ℤ) :
    ∃ i : ℕ, i ≤ m ∧ c (s-i) = true ∧ ∀ n : ℕ, n < i → c (s-n) = false := by
  obtain ⟨a, ha⟩ := (h (s-m)).1
  have ha' : c (s-((m-a.val : ℕ) : ℤ)) = true := by
    rw [show s-((m-a.val : ℕ) : ℤ) = s-m+a.val by omega]
    exact ha
  have he : ∃ n : ℕ, c (s-n) = true := ⟨_, ha'⟩
  refine ⟨Nat.find he, (Nat.find_min' he ha').trans (Nat.sub_le _ _),
    Nat.find_spec he, ?_⟩
  intro n hn
  exact Bool.eq_false_iff.mpr (Nat.find_min he hn)

/-- Reserve the right edge unfilled so its length can still be increased by one. -/
theorem exists_tile_core (hm : 0 < m) (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hx : x ∈ tiledWords m T) (hwide : L + 2*(m^2+m) ≤ B+1) :
    ∃ (q : ℕ) (y : Word), q + m^2 ≤ B+1 ∧ B+1 ≤ q + (m^2+m) ∧
      TileChain m T y L q ∧ TileCore m L B y x := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨i, hil, hi, _⟩ := hc.first_cut ((L : ℤ) + (m^2 : ℕ))
  obtain ⟨k, hkl, hk, _⟩ := hc.last_cut ((B : ℤ) + 1 - (m^2 : ℕ))
  let p := L + m^2 + i
  let q := B+1 - m^2 - k
  have hp : c p = true := by simpa [p] using hi
  have hq : c q = true := by
    rw [show (q : ℤ) = (B : ℤ) + 1 - (m^2 : ℕ) - k by unfold q; omega]
    exact hk
  have hl : L + m^2 ≤ p := by unfold p; omega
  have hu : p ≤ L + (m^2+m) := by unfold p; omega
  have hr : B+1 ≤ q + (m^2+m) := by unfold q; omega
  obtain ⟨w, hw⟩ := exists_tile_fill hm hT L p (by omega)
  have hmid := hc.chain hm hp hq (by omega)
  refine ⟨q, _, by unfold q; omega, hr, hw.join hmid, ?_⟩
  intro n hn _
  exact ite_eq_right (by omega)

theorem exists_tile_copy (hm : 0 < m) (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hx : x ∈ tiledWords m T) (hwide : L + 2*(m^2+m) ≤ B+1) :
    ∃ y, TileChain m T y L (B+1 : ℕ) ∧ TileCore m L B y x := by
  obtain ⟨q, y, hq, hq', hy, he⟩ := exists_tile_core hm hT hx hwide
  obtain ⟨w, hw⟩ := exists_tile_fill hm hT q (B+1 : ℕ) (by omega)
  refine ⟨_, hy.join hw, he.congr ?_⟩
  intro n _ hn
  exact ite_eq_left (by omega)

theorem exists_slot_copies (hm : 0 < m) (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (j A : ℕ) (hwide : 2*(m^2+m) ≤ A) (ht : ∀ x ∈ xs, x ∈ tiledWords m T) :
    ∃ y, TileChain m T y A (slotStart j A xs.length) ∧ SlotCopies m j A xs y := by
  induction xs generalizing A with
  | nil => exact ⟨fun _ => false, .nil _, fun i => Fin.elim0 i⟩
  | cons x xs ih =>
    let B := slotEnd j A 0
    have hb : 2*A ≤ B := slotEnd_ge j A 0
    obtain ⟨u, hu, huc⟩ := exists_tile_copy (L := A) (B := B) hm hT
      (ht x (by simp)) (by omega)
    obtain ⟨v, hv, hvc⟩ := ih (B+1) (by omega) (fun x hx => ht x (by simp [hx]))
    refine ⟨_, hu.join hv, ?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · change TileCore m A B _ x
      exact huc.congr fun n _ hn => ite_eq_left (by omega)
    · change TileCore m (slotStart j (B+1) i.val) (slotEnd j (B+1) i.val) _ xs[i]
      apply (hvc i).congr
      intro n hn _
      have := slotStart_ge j (B+1) i.val
      exact ite_eq_right (by omega)

/-- The double prefix can also be used at a cut in the reading step. -/
theorem exists_tile_prefix (hm : 0 < m) (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hw : W ∈ T m) (hn : (fun i => !(W i)) ∈ T m)
    (s t : ℤ) (hst : s + m + m + (m^2 : ℕ) ≤ t) :
    ∃ y, TileChain m T y s t ∧ wordWindow s m y = W ∧
      wordWindow (s+m) m y = fun i => !(W i) := by
  obtain ⟨u, hu⟩ := exists_tile_word s W
  obtain ⟨v, hv⟩ := exists_tile_word (s+m) (fun i => !(W i))
  obtain ⟨w, hw'⟩ := exists_tile_fill hm hT (s+m+m) t hst
  have h₁ : TileChain m T u s (s+m) := .cons le_rfl (Nat.le_succ _) (hu.symm ▸ hw) (.nil _)
  have h₂ : TileChain m T v (s+m) (s+m+m) := .cons le_rfl (Nat.le_succ _) (hv.symm ▸ hn) (.nil _)
  refine ⟨_, h₁.join (h₂.join hw'), ?_, ?_⟩
  · refine Eq.trans ?_ hu
    funext i
    exact ite_eq_left (by omega)
  · refine Eq.trans ?_ hv
    funext i
    simp only [wordWindow, tileJoin, ite_eq_right (show ¬ s+m+i.val < s+m by omega),
      ite_eq_left (show s+m+i.val < s+m+m by omega)]

theorem TileSizes.start (hs : TileSizes m j A M k δ) : 0 < A :=
  lt_of_le_of_lt (Nat.zero_le _) hs.initial

theorem TileSizes.length (hs : TileSizes m j A M k δ) : A ≤ M :=
  (slotStart_ge j A k).trans (by have := hs.fit; omega)

theorem TileSamples.of_all
    (hfit : 2*slotStart j A xs.length ≤ M)
    (ht : ∀ x ∈ xs, x ∈ tiledWords m T)
    (hg : ∀ x ∈ xs, ∀ L B : ℕ, A ≤ L → 2*L ≤ B → B ≤ M →
      TileGood j ν δ (wordWindow L (B-L+1) x))
    (hz : z ∈ xs) : TileSamples m T j A M ν δ xs z := by
  refine ⟨ht, fun i => ?_, ht z hz, hg z hz _ M (slotStart_ge _ _ _) hfit le_rfl⟩
  exact hg _ (List.getElem_mem _) _ _ (slotStart_ge _ _ _) (slotEnd_ge _ _ _)
    (by have := slotEnd_lt j A i.isLt; omega)

theorem TileCore.disagreement (hc : TileCore m L B y x)
    (hs : TileSizes m j A M k δ) (hl : A ≤ L) (hb : 2*L ≤ B) :
    (((Finset.Icc L B).filter fun n : ℕ => y n ≠ x n).card : ℝ) ≤ δ * (B-L+1 : ℕ) := by
  refine (Nat.cast_le (α := ℝ) |>.mpr hc.changes).trans ?_
  exact hs.changes.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show A ≤ B-L+1 by omega)) hs.tol)

theorem SlotCopies.matches (hc : SlotCopies m j A xs y) (hs : TileSizes m j A M xs.length δ)
    (hd : M ≤ d) : TileMatches j A δ xs (wordWindow 1 d y) := by
  intro w he i
  have hl := slotStart_ge j A i.val
  have hb := slotEnd_ge j A i.val
  have ht := slotEnd_lt j A i.isLt
  have hfit := hs.fit
  have hstart := hs.start
  refine ⟨hl, hb, by omega, ?_⟩
  apply TileCore.disagreement _ hs hl hb
  apply (hc i).congr
  intro n hn hn'
  have h := congrFun he (⟨n-1, by omega⟩ : Fin d)
  simpa only [wordWindow, show (1 : ℤ) + ((n-1 : ℕ) : ℤ) = n by omega] using h

/-! ## Counting starts

Charge only the two margins and the starts which might cross a right edge.
The result does not have to multiply the margin length by the pattern length. -/

variable {b : ℕ}

def segmentHits (x : Word) (L : ℕ) (u : Fin b → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if wordWindow (L+i : ℕ) b x = u then 1 else 0

theorem segmentHits_add (x : Word) (L : ℕ) (u : Fin b → Bool) (n r : ℕ) :
    segmentHits x L u (n+r) = segmentHits x L u n + segmentHits x (L+n) u r := by
  simp only [segmentHits, Finset.sum_range_add, add_assoc]

theorem segmentHits_bounds (x : Word) (L : ℕ) (u : Fin b → Bool) (n : ℕ) :
    0 ≤ segmentHits x L u n ∧ segmentHits x L u n ≤ n := by
  unfold segmentHits
  rw [Finset.sum_boole]
  exact ⟨by positivity, by exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le⟩

theorem segmentHits_tile (x : Word) (L d : ℕ) (u : Fin b → Bool) :
    tileFrequency (wordWindow L d x) u = segmentHits x L u (d-(b-1)) / d := by
  unfold tileFrequency segmentHits
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  have hh : tileContains (wordWindow L d x) u n ↔ wordWindow (L+n : ℕ) b x = u := by
    constructor
    · intro h
      simpa only [Nat.cast_add] using h.occurs
    · intro h
      refine ⟨by omega, Eq.trans ?_ h⟩
      funext i
      simp [wordWindow, add_assoc]
  simp only [hh]

theorem windowFreq_zero_segmentHits (x : Word) (u : Fin b → Bool) (N : ℕ) :
    windowFreq x 0 u N = segmentHits x 1 u N / N := by
  unfold windowFreq Walks.mean segmentHits
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N+1) by ext; simp, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- Removing a total of n-c starts, possibly split between the two ends.
A common empty interval needs no condition on its location. -/
theorem segmentHits_middle (x : Word) (L : ℕ) (u : Fin b → Bool)
    {a c n : ℕ} (h : 0 < c → a+c ≤ n) :
    segmentHits x (L+a) u c ≤ segmentHits x L u n ∧
    segmentHits x L u n ≤ segmentHits x (L+a) u c + (n : ℝ) - c := by
  by_cases hc : c = 0
  · simpa [hc, segmentHits] using segmentHits_bounds x L u n
  have hn := h (Nat.pos_of_ne_zero hc)
  let r := n-(a+c)
  have he : (a : ℝ) + c + r = n := by exact_mod_cast (show a+c+r = n by unfold r; omega)
  have hsplit : segmentHits x L u n = segmentHits x L u a +
      segmentHits x (L+a) u c + segmentHits x (L+(a+c)) u r := by
    rw [← segmentHits_add, ← segmentHits_add, show a+c+r = n by unfold r; omega]
  obtain ⟨h₁, h₂⟩ := segmentHits_bounds x L u a
  obtain ⟨h₃, h₄⟩ := segmentHits_bounds x (L+(a+c)) u r
  constructor <;> linarith

/-- Both counts contain the same run of c starts, with at most e other
starts apiece. This also handles patterns longer than the available run. -/
theorem segmentHits_diff (x y : Word) (L : ℕ) (u : Fin b → Bool) (n n' a c e : ℕ)
    (hn : n ≤ c+e) (hn' : n' ≤ c+e)
    (h : 0 < c → a+c ≤ n) (h' : 0 < c → a+c ≤ n')
    (he : ∀ i : ℕ, i < c → ∀ f : Fin b, x (L+a+i+f.val : ℕ) = y (L+a+i+f.val : ℕ)) :
    |segmentHits x L u n - segmentHits y L u n'| ≤ e := by
  have hm : segmentHits x (L+a) u c = segmentHits y (L+a) u c := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hw : wordWindow (L+a+i : ℕ) b x = wordWindow (L+a+i : ℕ) b y := by
      funext f
      simpa only [wordWindow, Nat.cast_add] using he i (Finset.mem_range.mp hi) f
    simp only [hw]
  obtain ⟨h₁, h₂⟩ := segmentHits_middle x L u h
  obtain ⟨h₃, h₄⟩ := segmentHits_middle y L u h'
  have hn₀ : (n : ℝ) ≤ (c : ℝ) + e := by exact_mod_cast hn
  have hn₁ : (n' : ℝ) ≤ (c : ℝ) + e := by exact_mod_cast hn'
  rw [abs_le]
  constructor <;> linarith

/-- A finite version of the subtraction of prefix counts in the sample
selection. The two endpoint errors use at most three quarters of the
budget, leaving one quarter for the right boundary. -/
theorem tileGood_of_prefixes (hd : 0 ≤ δ) (hL : 1 < L) (hB : 2*L ≤ B)
    (hbound : 4*(j : ℝ) ≤ δ*L)
    (hf : ∀ N : ℕ, N = L-1 ∨ N = B →
      ∀ b : ℕ, 1 ≤ b → b ≤ j → ∀ u : Fin b → Bool,
        |windowFreq x 0 u N - Walks.patternProb ν u| ≤ δ/4) :
    TileGood j ν δ (wordWindow L (B-L+1) x) := by
  intro b hb hbj u
  let n := B-L+1
  have hpre (N : ℕ) (hN : N = L-1 ∨ N = B) :
      |segmentHits x 1 u N - N*Walks.patternProb ν u| ≤ δ/4*N := by
    have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h := hf N hN b hb hbj u
    rwa [windowFreq_zero_segmentHits, div_sub' hp.ne', abs_div, abs_of_pos hp,
      div_le_iff₀ hp] at h
  have h₁ := hpre (L-1) (.inl rfl)
  have h₂ := hpre B (.inr rfl)
  have he : segmentHits x 1 u B = segmentHits x 1 u (L-1) + segmentHits x L u n := by
    have ee := segmentHits_add x 1 u (L-1) n
    rwa [show L-1+n = B by unfold n; omega, show 1+(L-1) = L by omega] at ee
  have hcast : (B : ℝ) = ((L-1 : ℕ) : ℝ) + n := by
    exact_mod_cast (show B = L-1+n by unfold n; omega)
  have hlen := mul_le_mul_of_nonneg_left
    (show ((L-1 : ℕ) : ℝ) ≤ n by exact_mod_cast (show L-1 ≤ n by unfold n; omega)) hd
  have hsize := mul_le_mul_of_nonneg_left
    (show (L : ℝ) ≤ n by exact_mod_cast (show L ≤ n by unfold n; omega)) hd
  have htrim := segmentHits_diff x x L u (n-(b-1)) n 0 (n-(b-1)) j
    (by omega) (by omega) (by omega) (by omega) (by intros; rfl)
  have hn : (0 : ℝ) < n := by unfold n; positivity
  rw [he, hcast] at h₂
  rw [segmentHits_tile, div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn]
  change |segmentHits x L u (n-(b-1)) - n*Walks.patternProb ν u| ≤ δ*n
  rw [abs_le] at h₁ h₂ htrim ⊢
  constructor <;> linarith only [h₁, h₂, htrim, hlen, hsize, hbound]

open Filter Topology in
/-- Pointwise prefix convergence suffices for all the tracking intervals,
with one threshold for all patterns tested at this stage. -/
theorem eventually_tileGood_intervals (hd : 0 < δ)
    (hf : ∀ b : ℕ, 1 ≤ b → b ≤ j → ∀ u : Fin b → Bool,
      Tendsto (windowFreq x 0 u) atTop (𝓝 (Walks.patternProb ν u))) :
    ∀ᶠ A : ℕ in atTop, ∀ L B : ℕ, A ≤ L → 2*L ≤ B →
      TileGood j ν δ (wordWindow L (B-L+1) x) := by
  have hh : ∀ᶠ N : ℕ in atTop, ∀ b : Fin (j+1), ∀ u : Fin b.val → Bool,
      1 ≤ b.val → |windowFreq x 0 u N - Walks.patternProb ν u| ≤ δ/4 := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun u => ?_
    by_cases hb : 1 ≤ b.val
    · filter_upwards [Metric.tendsto_nhds.mp (hf b.val hb (by omega) u)
        (δ/4) (by positivity)] with N hN
      rw [Real.dist_eq] at hN
      exact fun _ => hN.le
    exact Eventually.of_forall fun _ h => (hb h).elim
  obtain ⟨k, hk⟩ := eventually_atTop.mp hh
  obtain ⟨n, hn⟩ := exists_nat_gt (4*(j : ℝ)/δ)
  filter_upwards [eventually_ge_atTop (k+2), eventually_ge_atTop n] with A ha ha'
  intro L B hL hB
  refine tileGood_of_prefixes hd.le (by omega) hB ?_ ?_
  · rw [mul_comm δ, ← div_le_iff₀ hd]
    exact hn.le.trans (by exact_mod_cast (show n ≤ L by omega))
  · intro N hN b hb hbj u
    exact hk N (by omega) ⟨b, by omega⟩ u hb

theorem TileCore.hits (hc : TileCore m L B y x) (u : Fin b → Bool) :
    |segmentHits y L u (B-L+1) - segmentHits x L u (B-L+1-(b-1))| ≤
      2*((m^2+m : ℕ) : ℝ) + b := by
  let R := m^2+m
  let n := B-L+1
  have hr : ((2*R+b : ℕ) : ℝ) = 2*((m^2+m : ℕ) : ℝ) + b := by simp [R]
  rw [← hr]
  apply segmentHits_diff y x L u n (n-(b-1)) R (n-(2*R+b)) (2*R+b)
    (by omega) (by omega) (by omega) (by omega)
  intro i hi f
  exact hc _ (by change L+R ≤ _; omega) (by change _ + R ≤ B; unfold n at hi; omega)

/-- Raw count bound on the copied interval, counting also the starts that
cross its right edge. -/
theorem TileCore.hits_error (hc : TileCore m L B y x)
    (hg : TileGood j ν δ (wordWindow L (B-L+1) x))
    (hb : 1 ≤ b) (hbj : b ≤ j) (u : Fin b → Bool) :
    |segmentHits y L u (B-L+1) - (↑(B-L+1 : ℕ) : ℝ)*Walks.patternProb ν u| ≤
      δ * (B-L+1 : ℕ) + (2*((m^2+m : ℕ) : ℝ) + j) := by
  have he := hg b hb hbj u
  have hn : (0 : ℝ) < (B-L+1 : ℕ) := by positivity
  rw [segmentHits_tile, div_sub' hn.ne', abs_div, abs_of_pos hn,
    div_le_iff₀ hn] at he
  have hj : (b : ℝ) ≤ j := by exact_mod_cast hbj
  refine (abs_sub_le _ (segmentHits x L u (B-L+1-(b-1))) _).trans ?_
  have hh := hc.hits u
  linarith

theorem TileSamples.drop_head (ht : TileSamples m T j A M ν δ (x :: xs) z) :
    TileSamples m T j (slotEnd j A 0 + 1) M ν δ xs z := by
  refine ⟨fun v hv => ht.tiled v (by simp [hv]), ?_, ht.tail_tiled, ht.tail_good⟩
  intro i
  exact ht.good i.succ

theorem TileSamples.hits_error (ht : TileSamples m T j A M ν δ xs z)
    (hfit : slotStart j A xs.length ≤ M) (hc : SlotCopies m j A xs y)
    (hz : TileCore m (slotStart j A xs.length) M y z)
    (hb : 1 ≤ b) (hbj : b ≤ j) (u : Fin b → Bool) :
    |segmentHits y A u (M-A+1) - (↑(M-A+1 : ℕ) : ℝ)*Walks.patternProb ν u| ≤
      δ * (M-A+1 : ℕ) + ((xs.length : ℝ)+1)*(2*((m^2+m : ℕ) : ℝ) + j) := by
  induction xs generalizing A with
  | nil =>
    simpa only [List.length_nil, slotStart, Nat.cast_zero, zero_add, one_mul] using
      hz.hits_error ht.tail_good hb hbj u
  | cons x xs ih =>
    let B := slotEnd j A 0
    have h₁ : 2*A ≤ B := slotEnd_ge j A 0
    have h₂ : B < M := (slotEnd_lt j A (show 0 < (x :: xs).length by simp)).trans_le hfit
    have hh : TileCore m A B y x := hc ⟨0, by simp⟩
    have hg : TileGood j ν δ (wordWindow A (B-A+1) x) := ht.good ⟨0, by simp⟩
    have headBound := hh.hits_error hg hb hbj u
    have tailBound := ih ht.drop_head hfit (fun i => hc i.succ) hz
    have he : M-A+1 = (B-A+1) + (M-(B+1)+1) := by omega
    rw [he, segmentHits_add, show A+(B-A+1) = B+1 by omega,
      Nat.cast_add, List.length_cons, Nat.cast_add xs.length 1, Nat.cast_one]
    dsimp only [B] at headBound ⊢
    rw [abs_le] at headBound tailBound ⊢
    constructor <;> linarith only [headBound, tailBound]

theorem segmentHits_crude (x : Word) (L : ℕ) (u : Fin b → Bool)
    (n : ℕ) [IsProbabilityMeasure ν] :
    |segmentHits x L u n - n * Walks.patternProb ν u| ≤ n := by
  have hp : Walks.patternProb ν u ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have h₁ : 0 ≤ (n : ℝ)*Walks.patternProb ν u := mul_nonneg (by positivity) hp.1
  have h₂ : (n : ℝ)*Walks.patternProb ν u ≤ n := mul_le_of_le_one_right (by positivity) hp.2
  obtain ⟨h₃, h₄⟩ := segmentHits_bounds x L u n
  rw [abs_le]
  constructor <;> linarith

/-- Include both the initial segment and, for the long word, the extra
last position. For the short word the latter term is zero. -/
theorem segmentHits_edges [IsProbabilityMeasure ν] (u : Fin b → Bool)
    (ha : 0 < A) (ham : A ≤ M) (hd : M ≤ d) (hd' : d ≤ M+1) :
    |segmentHits y 1 u d - d*Walks.patternProb ν u| ≤
      |segmentHits y A u (M-A+1) - (↑(M-A+1 : ℕ) : ℝ)*Walks.patternProb ν u| + A := by
  have e : d = (A-1)+(M-A+1)+(d-M) := by omega
  have hleft := segmentHits_crude (ν := ν) y 1 u (A-1)
  have hright := segmentHits_crude (ν := ν) y (M+1) u (d-M)
  have hsmall : ((A-1 : ℕ) : ℝ) + ((d-M : ℕ) : ℝ) ≤ A := by
    exact_mod_cast (show A-1+(d-M) ≤ A by omega)
  have hmiddle := abs_le.mp (le_refl
    |segmentHits y A u (M-A+1) - (↑(M-A+1 : ℕ) : ℝ)*Walks.patternProb ν u|)
  rw [e, segmentHits_add, segmentHits_add, show 1+(A-1) = A by omega,
    show 1+((A-1)+(M-A+1)) = M+1 by omega, Nat.cast_add, Nat.cast_add]
  rw [abs_le] at hleft hright ⊢
  constructor <;> linarith only [hsmall, hleft, hright, hmiddle]

theorem TileSamples.tileGood [IsProbabilityMeasure ν]
    (ht : TileSamples m T j A M ν δ xs z) (hs : TileSizes m j A M xs.length δ)
    (hc : SlotCopies m j A xs y) (hz : TileCore m (slotStart j A xs.length) M y z)
    (hd : M ≤ d) (hd' : d ≤ M+1) : TileGood j ν (4*δ) (wordWindow 1 d y) := by
  intro b hb hbj u
  have hfit := hs.fit
  have ha := hs.start
  have ham := hs.length
  have hpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmain := ht.hits_error (by omega) hc hz hb hbj u
  have hfull := segmentHits_edges (ν := ν) (y := y) u ha ham hd hd'
  have htrim := segmentHits_diff y y 1 u (d-(b-1)) d 0 (d-(b-1)) j
    (by omega) (by omega) (by omega) (by omega) (by intros; rfl)
  have hδ := mul_le_mul_of_nonneg_left
    (show ((M-A+1 : ℕ) : ℝ) ≤ d by exact_mod_cast (show M-A+1 ≤ d by omega)) hs.tol
  have hδ' := mul_le_mul_of_nonneg_left (show (M : ℝ) ≤ d by exact_mod_cast hd) hs.tol
  have he := segmentHits_tile y 1 d u
  rw [Nat.cast_one] at he
  rw [he, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine (abs_sub_le _ (segmentHits y 1 u d) _).trans ?_
  linarith only [hmain, hfull, htrim, hδ, hδ', hs.budget]

/-! ## Assembly and the two refills -/

/-- The entire common part, ending at the last retained cut q. -/
structure TileBody (T : TileFamily) (W : Fin m → Bool) (j A M : ℕ) (xs : List Word)
    (z : Word) (q : ℕ) (y : Word) : Prop where
  left : q + m^2 ≤ M+1
  right : M+1 ≤ q + (m^2+m)
  chain : TileChain m T y 1 q
  first : wordWindow 1 m y = W
  second : wordWindow (1+m) m y = (fun i => !(W i))
  copies : SlotCopies m j A xs y
  tail : TileCore m (slotStart j A xs.length) M y z

/-- The two versions are identical up to a common old cut. Only the last
filling, of length between m² and m²+m in the short version, is replaced. -/
def TileRefill (m : ℕ) (T : TileFamily) (v : Fin M → Bool) (V : Fin (M+1) → Bool) : Prop :=
  ∃ (q : ℕ) (y Y : Word), q + m^2 ≤ M+1 ∧ M+1 ≤ q + (m^2+m) ∧
    wordWindow 1 M y = v ∧ wordWindow 1 (M+1) Y = V ∧
    (∀ i : ℤ, 1 ≤ i → i < q → y i = Y i) ∧
    TileChain m T y 1 q ∧ TileChain m T y q (1+M) ∧ TileChain m T Y q (1+(M+1 : ℕ))

theorem exists_tile_body (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hw : W ∈ T m) (hn : (fun i => !(W i)) ∈ T m)
    (hs : TileSizes m j A M xs.length δ) (ht : TileSamples m T j A M ν δ xs z) :
    ∃ q y, TileBody T W j A M xs z q y := by
  have ha := hs.initial
  have hfit := hs.fit
  have hb := slotStart_ge j A xs.length
  have hwide := hs.wide
  obtain ⟨u, hu, hu₁, hu₂⟩ := exists_tile_prefix hs.pos hT hw hn 1 A (by omega)
  obtain ⟨v, hv, hv'⟩ := exists_slot_copies hs.pos hT j A hwide ht.tiled
  obtain ⟨q, w, hq, hq', hwc, hw'⟩ := exists_tile_core
    (L := slotStart j A xs.length) (B := M) hs.pos hT ht.tail_tiled (by omega)
  refine ⟨q, _, hq, hq', hu.join (hv.join hwc), ?_, ?_, hv'.congr ?_, hw'.congr ?_⟩
  · refine Eq.trans ?_ hu₁
    funext i
    exact ite_eq_left (by omega)
  · refine Eq.trans ?_ hu₂
    funext i
    exact ite_eq_left (by omega)
  · intro n hl hr
    simp only [tileJoin, ite_eq_right (show ¬ (n : ℤ) < A by omega),
      ite_eq_left (show (n : ℤ) < slotStart j A xs.length by omega)]
  · intro n hl _
    simp only [tileJoin, ite_eq_right (show ¬ (n : ℤ) < A by omega),
      ite_eq_right (show ¬ (n : ℤ) < slotStart j A xs.length by omega)]

variable {q : ℕ}

theorem tileContains_window {v : Fin b → Bool} {n : ℕ}
    (h : n+b ≤ d) (he : wordWindow (s+n) b x = v) :
    tileContains (wordWindow s d x) v n := by
  refine ⟨h, Eq.trans ?_ he⟩
  funext i
  simp [wordWindow, add_assoc]

theorem TileBody.finish [IsProbabilityMeasure ν]
    (h : TileBody T W j A M xs z q y) (hs : TileSizes m j A M xs.length δ)
    (ht : TileSamples m T j A M ν δ xs z) (hd : M ≤ d) (hd' : d ≤ M+1)
    (hf : TileChain m T x q (1+d)) :
    DistinguishedTile T W j A M ν δ xs (wordWindow 1 d (tileJoin q y x)) := by
  have ha := hs.initial
  have hfit := hs.fit
  have hwide := hs.wide
  have hslot := slotStart_ge j A xs.length
  have hq := h.right
  have hc : SlotCopies m j A xs (tileJoin q y x) :=
    h.copies.congr fun n _ hn => ite_eq_left (by omega)
  have hz : TileCore m (slotStart j A xs.length) M (tileJoin q y x) z :=
    h.tail.congr fun n _ hn => ite_eq_left (by omega)
  have h₁ : tileContains (wordWindow 1 d (tileJoin q y x)) W 0 := by
    apply tileContains_window (by omega)
    rw [Nat.cast_zero, add_zero]
    refine Eq.trans ?_ h.first
    funext i
    exact ite_eq_left (by omega)
  have h₂ : tileContains (wordWindow 1 d (tileJoin q y x)) (fun i => !(W i)) m := by
    apply tileContains_window (by omega)
    refine Eq.trans ?_ h.second
    funext i
    exact ite_eq_left (by omega)
  exact ⟨⟨hd, hd', (h.chain.join hf).window, ⟨0, h₁⟩, ⟨m, h₂⟩,
    ht.tileGood hs hc hz hd hd'⟩, h₁, h₂, hc.matches hs hd⟩

/-- The distinguished pair of Theorem 5.3. Each entry of the list gets its
own interval, even in the presence of repetitions. The second trajectory
parameter supplies the tail under the corresponding tail conditions. -/
theorem exists_distinguished_tiles [IsProbabilityMeasure ν]
    (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hw : W ∈ T m) (hn : (fun i => !(W i)) ∈ T m)
    (hs : TileSizes m j A M xs.length δ) (ht : TileSamples m T j A M ν δ xs z) :
    ∃ (v : Fin M → Bool) (V : Fin (M+1) → Bool),
      DistinguishedTile T W j A M ν δ xs v ∧ DistinguishedTile T W j A M ν δ xs V ∧
      TileRefill m T v V := by
  obtain ⟨q, y, hy⟩ := exists_tile_body hT hw hn hs ht
  have hq := hy.left
  obtain ⟨x, hx⟩ := exists_tile_fill hs.pos hT q (1+M) (by omega)
  obtain ⟨X, hX⟩ := exists_tile_fill hs.pos hT q (1+(M+1 : ℕ)) (by omega)
  refine ⟨_, _, hy.finish hs ht le_rfl (Nat.le_succ _) hx,
    hy.finish hs ht (Nat.le_succ M) le_rfl hX, q, tileJoin q y x, tileJoin q y X,
    hq, hy.right, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i _ hi
    simp [tileJoin, hi]
  · exact hy.chain.congr fun _ _ hi => ite_eq_left hi
  · exact hx.congr fun _ hi _ => ite_eq_right (not_lt_of_ge hi)
  · exact hX.congr fun _ hi _ => ite_eq_right (not_lt_of_ge hi)

/-! ## Numerical room at the paper's periods

First bound the required end by P³ and the available length below by P⁷.
This avoids logarithms and square roots in the eventual estimates. -/

theorem slotStart_bound (j k : ℕ) (ha : 0 < A) :
    slotStart j A k ≤ 2^((j+2)*k)*A := by
  induction k with
  | zero => simp [slotStart]
  | succ k ih =>
    rw [slotStart_succ, slotEnd, Nat.mul_succ, pow_add 2 ((j+2)*k), mul_comm (2^((j+2)*k)),
      mul_assoc]
    have hp : 1 ≤ 2^(j+1)*slotStart j A k :=
      Nat.mul_pos (by positivity) (ha.trans_le (slotStart_ge _ _ _))
    calc
      _ ≤ 2^(j+2)*slotStart j A k := by rw [pow_succ _ (j+1), mul_right_comm]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ ih

private def tileLog (l : ℕ) : ℕ := 2^((l+1)*2^(l+4))

private theorem slot_log_bound {l : ℕ} (hj : j+2 ≤ l) (hk : k ≤ 2^(1+4*2^l)) :
    (j+2)*k ≤ tileLog l := by
  have h : l < 2^l := Nat.lt_two_pow_self
  have hmul : 2^(l+4) ≤ (l+1)*2^(l+4) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine (Nat.mul_le_mul (hj.trans h.le) hk).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  refine le_trans ?_ hmul
  rw [pow_add 2 l 4]
  norm_num
  omega

private theorem tileLog_ge (l : ℕ) : l ≤ tileLog l := by
  have h : l < 2^l := Nat.lt_two_pow_self
  have he : 2^(l+4) ≤ (l+1)*2^(l+4) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact h.le.trans (Nat.pow_le_pow_right (by norm_num)
    ((show l ≤ 2^(l+4) from (Nat.le_add_right l 4).trans Nat.lt_two_pow_self.le).trans he))

theorem tile_period_ge (l : ℕ) : l < period l :=
  (tileLog_ge l).trans_lt Nat.lt_two_pow_self

theorem tile_period_growth (l : ℕ) : period l ^ 16 ≤ period (l+1) := by
  change (2^tileLog l)^16 ≤ 2^tileLog (l+1)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  unfold tileLog
  rw [show (16 : ℕ) = 2^4 by norm_num, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [show l+1+4 = l+4+1 by omega, pow_succ 2 (l+4)]
  have h : 4 ≤ 2^(l+4) := (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le
  nlinarith

private theorem tile_length_lower {P : ℕ} (hp : 2 ≤ P)
    (hg : P^16 ≤ (2*M)^2) : P^7 ≤ M := by
  have he : (P^8)^2 ≤ (2*M)^2 := by rw [← pow_mul]; exact hg
  have h : P^8 ≤ 2*M := by nlinarith
  have h' := Nat.mul_le_mul_left (P^7) hp
  rw [pow_succ] at h
  omega

/-- With the tracking cardinality bound (including negatives), there is
ample space even before the final half of the new tile. -/
theorem slotStart_period_bound {l : ℕ} (hj : j+2 ≤ l) (hk : k ≤ 2^(1+4*2^l)) :
    slotStart j (period l ^ 2) k ≤ period l ^ 3 := by
  have hp := tile_period_ge l
  refine (slotStart_bound j k (A := period l ^ 2)
    (pow_pos ((Nat.zero_le l).trans_lt hp) _)).trans ?_
  have he : 2^((j+2)*k) ≤ period l :=
    Nat.pow_le_pow_right (by norm_num) (slot_log_bound hj hk)
  rw [pow_succ' (period l) 2]
  exact Nat.mul_le_mul_right _ he

private theorem tile_budget {P : ℕ} (hp : 2 ≤ P)
    (hc : 2*(m^2+m)+j ≤ P) (hk : k+1 ≤ P)
    (hd : 0 ≤ δ) (ht : 1 ≤ δ*P) (hm : P^7 ≤ M) :
    ((2*(m^2+m) : ℕ) : ℝ) ≤ δ*(P^2 : ℕ) ∧
    ((P^2 : ℕ) : ℝ) + ((k : ℝ)+1)*(2*((m^2+m : ℕ) : ℝ) + j) + j ≤ 3*δ*M := by
  have hp' : 1 ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have h₁ : ((2*(m^2+m) : ℕ) : ℝ) ≤ P := by exact_mod_cast (show 2*(m^2+m) ≤ P by omega)
  have h₂ : ((k : ℝ)+1)*(2*((m^2+m : ℕ) : ℝ) + j) ≤ (P : ℝ)^2 := by
    rw [sq (P : ℝ)]
    exact_mod_cast Nat.mul_le_mul hk hc
  have h₃ : (j : ℝ) ≤ P := by exact_mod_cast (show j ≤ P by omega)
  have h₄ : (P : ℝ) ≤ (P : ℝ)^2 := by nlinarith
  have h₅ : (P : ℝ)^3 ≤ M := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < P) (by norm_num : 3 ≤ 7)).trans hm
  have h₆ := mul_le_mul_of_nonneg_left h₅ hd
  have h₇ := mul_le_mul_of_nonneg_right ht (sq_nonneg (P : ℝ))
  have h₈ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) P)
  rw [Nat.cast_pow]
  constructor <;> linarith

/-- A direct finite sufficient condition. The lower length hypothesis is
the square of the paper's inequality √P(l+1) ≤ 2M. -/
theorem TileSizes.of_period {l : ℕ} (hm : 0 < m) (hd : 0 ≤ δ)
    (hj : j+2 ≤ l) (hc : 2*(m^2+m)+j ≤ l) (ht : 1 ≤ δ*l)
    (hk : k ≤ 2^(1+4*2^l)) (hM : period (l+1) ≤ (2*M)^2) :
    TileSizes m j (period l ^ 2) M k δ ∧ 8*slotStart j (period l ^ 2) k ≤ M := by
  have hp := tile_period_ge l
  have hp₂ : 2 ≤ period l := by omega
  have hp₇ := tile_length_lower hp₂ ((tile_period_growth l).trans hM)
  have hp₁ : period l ≤ period l ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hl := slot_log_bound hj hk
  have hk' : k+1 ≤ period l := by
    have hkp : k ≤ (j+2)*k := Nat.le_mul_of_pos_left _ (by omega)
    exact (hkp.trans hl).trans_lt Nat.lt_two_pow_self
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (show (l : ℝ) ≤ period l by
    exact_mod_cast hp.le) hd)
  obtain ⟨hchange, hbudget⟩ := tile_budget hp₂ (hc.trans hp.le) hk' hd ht' hp₇
  have h₈ : 8*slotStart j (period l ^ 2) k ≤ M := by
    have hpow : 8 ≤ period l ^ 4 :=
      (show 8 ≤ 2^4 by norm_num).trans (Nat.pow_le_pow_left hp₂ 4)
    refine (Nat.mul_le_mul hpow (slotStart_period_bound hj hk)).trans ?_
    rw [← pow_add]
    exact hp₇
  exact ⟨⟨hm, hd, by omega, by omega, by omega, hchange, hbudget⟩, h₈⟩

open Filter in
theorem eventually_tileSizes (hm : 0 < m) (hd : 0 < δ) (j : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ k M : ℕ, k ≤ 2^(1+4*2^l) → period (l+1) ≤ (2*M)^2 →
      TileSizes m j (period l ^ 2) M k δ ∧ 8*slotStart j (period l ^ 2) k ≤ M := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (j+2),
    eventually_ge_atTop (2*(m^2+m)+j)] with l hl hj hc
  intro k M hk hM
  refine TileSizes.of_period hm hd.le hj hc ?_ hk hM
  rw [mul_comm, ← div_le_iff₀ hd]
  exact hn.le.trans (by exact_mod_cast hl)

/-! ## Symmetry of the proposed family -/

def negateSigns {α : Type*} (v : α → Bool) : α → Bool := fun i => !(v i)

@[simp] theorem negateSigns_negateSigns {α : Type*} (v : α → Bool) :
    negateSigns (negateSigns v) = v := by
  funext i
  simp [negateSigns]

theorem negateSigns_window (x : Word) (s : ℤ) (d : ℕ) :
    wordWindow s d (negateSigns x) = negateSigns (wordWindow s d x) := rfl

def TileSymmetric (m : ℕ) (T : TileFamily) : Prop :=
  ∀ d, m ≤ d → d ≤ m+1 → ∀ v ∈ T d, negateSigns v ∈ T d

def SymmetricPatterns (ν : Walks.Law) : Prop :=
  ∀ (b : ℕ) (u : Fin b → Bool), Walks.patternProb ν (negateSigns u) = Walks.patternProb ν u

theorem symmetricPatterns_of_preserving (h : MeasurePreserving negateSigns ν ν) :
    SymmetricPatterns ν := by
  intro b u
  let E := {x : Word | wordWindow 1 b x = u}
  have hm : MeasurableSet E :=
    (isClosed_eq (continuous_wordWindow 1 b) continuous_const).measurableSet
  have he : {x : Word | wordWindow 1 b x = negateSigns u} = negateSigns ⁻¹' E := by
    ext x
    simp only [E, mem_preimage, mem_ofPred_eq, negateSigns_window]
    constructor
    · intro e
      simp [e]
    · intro e
      simpa using congrArg negateSigns e
  simp only [Walks.patternProb, ← wordWindow_one]
  rw [he]
  exact h.measureReal_preimage hm.nullMeasurableSet

theorem TileChain.negate (h : TileChain m T x s t) (hs : TileSymmetric m T) :
    TileChain m T (negateSigns x) s t := by
  induction h with
  | nil => exact .nil _
  | cons lo hi hv _ ih => exact .cons lo hi (hs _ lo hi _ hv) ih

theorem TileConcat.negate {v : Fin d → Bool} (h : TileConcat m T v) (hs : TileSymmetric m T) :
    TileConcat m T (negateSigns v) := by
  obtain ⟨x, rfl, hx⟩ := h
  exact ⟨_, rfl, hx.negate hs⟩

theorem TileCuts.negate (h : TileCuts m T x c) (hs : TileSymmetric m T) :
    TileCuts m T (negateSigns x) c := by
  intro t
  refine ⟨(h t).1, ?_⟩
  rcases (h t).2 with hf | ⟨hv, hr⟩ | ⟨hv, hr⟩
  · exact .inl hf
  · exact .inr (.inl ⟨hs _ le_rfl (Nat.le_succ _) _ hv, hr⟩)
  · exact .inr (.inr ⟨hs _ (Nat.le_succ _) le_rfl _ hv, hr⟩)

theorem tileContains.negate {v : Fin d → Bool} {u : Fin b → Bool} {n : ℕ}
    (h : tileContains v u n) : tileContains (negateSigns v) (negateSigns u) n := by
  obtain ⟨hn, he⟩ := h
  exact ⟨hn, congrArg negateSigns he⟩

theorem tileFrequency_negate (v : Fin d → Bool) (u : Fin b → Bool) :
    tileFrequency (negateSigns v) (negateSigns u) = tileFrequency v u := by
  unfold tileFrequency
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have he : tileContains (negateSigns v) (negateSigns u) n ↔ tileContains v u n :=
    ⟨fun h => by simpa using h.negate, tileContains.negate⟩
  simp only [he]

theorem TileGood.negate {v : Fin d → Bool} (h : TileGood j ν δ v)
    (hs : SymmetricPatterns ν) : TileGood j ν δ (negateSigns v) := by
  intro b hb hbj u
  have hh := h b hb hbj (negateSigns u)
  rw [hs b u, ← tileFrequency_negate, negateSigns_negateSigns] at hh
  exact hh

theorem nextTiles_symmetric (hs : TileSymmetric m T) (hν : SymmetricPatterns ν)
    (W : Fin m → Bool) (j M : ℕ) (δ : ℝ) :
    TileSymmetric M (nextTiles T W j M ν δ) := by
  rintro d _ _ v ⟨hl, hu, hc, ⟨a, ha⟩, ⟨b, hb⟩, hg⟩
  refine ⟨hl, hu, hc.negate hs, ⟨b, ?_⟩, ⟨a, ha.negate⟩, hg.negate hν⟩
  change tileContains v (negateSigns W) b at hb
  simpa using hb.negate

/-! ## Including both signs of each sample -/

/-- The original list, followed in the same order by the flipped names. -/
def withNegatives (xs : List Word) : List Word := xs ++ xs.map negateSigns

theorem withNegatives_length (xs : List Word) : (withNegatives xs).length = 2*xs.length := by
  simp [withNegatives, two_mul]

theorem withNegatives_count {l : ℕ} (hk : xs.length ≤ 2^(4*2^l)) :
    (withNegatives xs).length ≤ 2^(1+4*2^l) := by
  rw [withNegatives_length, pow_add, pow_one]
  exact Nat.mul_le_mul_left _ hk

theorem TileSamples.withNegatives_of_all (hs : TileSymmetric m T)
    (hν : SymmetricPatterns ν) (hfit : 2*slotStart j A (withNegatives xs).length ≤ M)
    (ht : ∀ x ∈ xs, x ∈ tiledWords m T)
    (hg : ∀ x ∈ xs, ∀ L B : ℕ, A ≤ L → 2*L ≤ B → B ≤ M →
      TileGood j ν δ (wordWindow L (B-L+1) x)) (hz : z ∈ xs) :
    TileSamples m T j A M ν δ (withNegatives xs) z := by
  refine TileSamples.of_all hfit ?_ ?_ (List.mem_append_left _ hz)
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ht _ h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    obtain ⟨c, hc⟩ := ht y hy
    exact ⟨c, hc.negate hs⟩
  · intro x hx L B hl hb he
    rcases List.mem_append.mp hx with h | h
    · exact hg _ h L B hl hb he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact (hg y hy L B hl hb he).negate hν

open Filter in
/-- No choices of end points or estimates are required from the caller
beyond the clock length, tracking cardinality and the good samples. -/
theorem eventually_distinguished_tiles [IsProbabilityMeasure ν]
    (hm : 0 < m) (hd : 0 < δ) (j : ℕ)
    (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty) (hw : W ∈ T m)
    (hs : TileSymmetric m T) (hν : SymmetricPatterns ν) :
    ∀ᶠ l : ℕ in atTop, ∀ (M : ℕ) (xs : List Word), period (l+1) ≤ (2*M)^2 →
      xs.length ≤ 2^(4*2^l) → xs ≠ [] →
      (∀ x ∈ xs, x ∈ tiledWords m T) →
      (∀ x ∈ xs, ∀ L B : ℕ, period l ^ 2 ≤ L → 2*L ≤ B → B ≤ M →
        TileGood j ν δ (wordWindow L (B-L+1) x)) →
      ∃ (v : Fin M → Bool) (V : Fin (M+1) → Bool),
        DistinguishedTile T W j (period l ^ 2) M ν δ (withNegatives xs) v ∧
        DistinguishedTile T W j (period l ^ 2) M ν δ (withNegatives xs) V ∧
        TileRefill m T v V := by
  filter_upwards [eventually_tileSizes hm hd j] with l hl
  intro M xs hM hk hx ht hg
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil xs hx
  have hsize := (hl _ M (withNegatives_count hk) hM).1
  have hneg := hs m le_rfl (Nat.le_succ _) W hw
  exact exists_distinguished_tiles hT hw hneg hsize
    (TileSamples.withNegatives_of_all hs hν hsize.fit ht hg hz)

/-- For each listed sample there are two disjoint matched intervals in
the prefix, in the order sample, negative sample. -/
theorem TileMatches.pair {v : Fin d → Bool} (h : TileMatches j A δ (withNegatives xs) v)
    (hw : wordWindow 1 d y = v) (hx : x ∈ xs) :
    ∃ L B L' B' : ℕ, A ≤ L ∧ 2*L ≤ B ∧ B < L' ∧ 2*L' ≤ B' ∧ B' ≤ d ∧
      B = 2^(j+1)*L ∧ B' = 2^(j+1)*L' ∧
      (((Finset.Icc L B).filter fun n : ℕ => y n ≠ x n).card : ℝ) ≤ δ * (B-L+1 : ℕ) ∧
      (((Finset.Icc L' B').filter fun n : ℕ => y n ≠ !(x n)).card : ℝ) ≤ δ * (B'-L'+1 : ℕ) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  let p : Fin (withNegatives xs).length := ⟨i.val, by rw [withNegatives_length]; omega⟩
  let q : Fin (withNegatives xs).length := ⟨xs.length+i.val, by rw [withNegatives_length]; omega⟩
  have hp : (withNegatives xs)[p] = xs.get i := by
    simp [withNegatives, p, List.getElem_append_left i.isLt]
  have hq : (withNegatives xs)[q] = negateSigns (xs.get i) := by
    simp [withNegatives, q, List.getElem_append_right (Nat.le_add_right _ _)]
  obtain ⟨hl, hb, _, he⟩ := h y hw p
  obtain ⟨_, hb', hd', he'⟩ := h y hw q
  rw [hp] at he
  rw [hq] at he'
  have hlt : slotEnd j A p.val < slotStart j A q.val :=
    slotEnd_lt j A (show i.val < xs.length+i.val by omega)
  exact ⟨_, _, _, _, hl, hb, hlt, hb', hd', rfl, rfl, he, he'⟩

/-! ## Substitution of finite concatenations

Refining a tiling uses one finite partition per new tile. Mark both
endpoints so the choices on adjacent tiles agree on their common cut. -/

variable {U : TileFamily} {a : ℕ}

theorem TileChain.refine (h : TileChain a U x s t)
    (hsub : ∀ d, a ≤ d → d ≤ a+1 → ∀ v ∈ U d, TileConcat m T v) :
    TileChain m T x s t := by
  induction h with
  | nil => exact .nil _
  | cons lo hi hv _ ih => exact (hsub _ lo hi _ hv).chain.append ih

theorem TileConcat.refine {v : Fin d → Bool} (h : TileConcat a U v)
    (hsub : ∀ d, a ≤ d → d ≤ a+1 → ∀ v ∈ U d, TileConcat m T v) :
    TileConcat m T v := by
  obtain ⟨x, rfl, hx⟩ := h
  exact (hx.refine hsub).window

theorem TileAt.interior (h : TileAt T x c s d) (hs : s < t) (ht : t < s+d) :
    c t = false := by
  have he := congrFun h.2.2 (⟨(t-s-1).toNat, by omega⟩ : Fin (d-1))
  simpa only [wordWindow, show s+1+((t-s-1).toNat : ℤ) = t by omega] using he

theorem TileAt.congr_marks (h : TileAt T x c s d)
    (he : ∀ i : ℤ, s ≤ i → i ≤ s+d → y i = c i) : TileAt T x y s d := by
  refine ⟨h.1, (he _ (by omega) le_rfl).trans h.2.1, ?_⟩
  funext i
  exact (he (s+1+i.val) (by omega) (by omega)).trans (h.interior (by omega) (by omega))

theorem TileCuts.cover (h : TileCuts m T x c) (hm : 0 < m) (t : ℤ) :
    ∃ (s : ℤ) (d : ℕ), s ≤ t ∧ t < s+d ∧ m ≤ d ∧ d ≤ m+1 ∧
      c s = true ∧ TileAt T x c s d := by
  obtain ⟨i, _, hi, hmin⟩ := h.last_cut t
  obtain ⟨d, lo, hu, hat⟩ := h.next_tile hi
  refine ⟨_, d, by omega, ?_, lo, hu, hi, hat⟩
  by_contra! he
  have hf := hmin (i-d) (by omega)
  rw [show t-((i-d : ℕ) : ℤ) = t-i+d by omega, hat.2.1] at hf
  contradiction

theorem tileCuts_of_cover
    (hc : ∀ t : ℤ, ∃ (s : ℤ) (d : ℕ), s ≤ t ∧ t < s+d ∧ m ≤ d ∧ d ≤ m+1 ∧
      c s = true ∧ TileAt T x c s d) : TileCuts m T x c := by
  intro t
  obtain ⟨s, d, h₁, h₂, lo, hi, hs, hat⟩ := hc t
  rcases h₁.eq_or_lt with rfl | hlt
  · refine ⟨⟨⟨0, by omega⟩, by simpa using hs⟩, ?_⟩
    rcases (show d = m ∨ d = m+1 by omega) with rfl | rfl
    · exact .inr (.inl hat)
    · exact .inr (.inr hat)
  · refine ⟨⟨⟨(s+d-t).toNat, by omega⟩, ?_⟩, .inl (hat.interior hlt h₂)⟩
    simpa only [show t+((s+d-t).toNat : ℤ) = s+d by omega] using hat.2.1

structure TilePartition (m : ℕ) (T : TileFamily) (x c : Word) (s t : ℤ) : Prop where
  left : c s = true
  right : c t = true
  cover : ∀ i : ℤ, s ≤ i → i < t →
    ∃ (p : ℤ) (d : ℕ), s ≤ p ∧ p ≤ i ∧ i < p+d ∧ p+d ≤ t ∧
      m ≤ d ∧ d ≤ m+1 ∧ c p = true ∧ TileAt T x c p d

theorem TileChain.partition (h : TileChain m T x s t) (hm : 0 < m) :
    ∃ c, TilePartition m T x c s t := by
  induction h with
  | nil s =>
    exact ⟨fun _ => true, rfl, rfl, fun _ hl hu => (not_lt_of_ge hl hu).elim⟩
  | @cons s t d lo hi hv hr ih =>
    obtain ⟨c, hc⟩ := ih
    have ht := hr.le
    let y := tileJoin (s+d) (fun i => decide (i = s)) c
    have hy : ∀ i : ℤ, s+d ≤ i → y i = c i := fun _ h => ite_eq_right (not_lt_of_ge h)
    have hleft : y s = true := by simp [y, tileJoin, show s < s+d by omega]
    refine ⟨y, hleft, (hy _ ht).trans hc.right, ?_⟩
    intro i hl hu
    by_cases he : i < s+d
    · refine ⟨s, d, le_rfl, hl, he, ht, lo, hi, hleft, hv, (hy _ le_rfl).trans hc.left, ?_⟩
      funext k
      simp [wordWindow, y, tileJoin, show s+1+k.val < s+d by omega,
        show s+1+k.val ≠ s by omega]
    obtain ⟨p, e, hp, hp', he', het, he₁, he₂, hcp, hat⟩ := hc.cover i (by omega) hu
    exact ⟨p, e, by omega, hp', he', het, he₁, he₂, (hy _ hp).trans hcp,
      hat.congr_marks fun n hn _ => hy n (hp.trans hn)⟩

theorem TileAt.unique {s' : ℤ} {d' : ℕ}
    (h : TileAt T x c s d) (h' : TileAt T x c s' d')
    (hs : c s = true) (hs' : c s' = true)
    (hl : s ≤ t) (hu : t < s+d) (hl' : s' ≤ t) (hu' : t < s'+d') :
    s = s' ∧ d = d' := by
  have he : s = s' := by
    rcases lt_trichotomy s s' with hlt | he | hgt
    · have := h.interior hlt (hl'.trans_lt hu)
      simp [hs'] at this
    · exact he
    · have := h'.interior hgt (hl.trans_lt hu')
      simp [hs] at this
  subst s'
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy d d' with hlt | he | hgt
  · have := h'.interior (t := s+d) (by omega) (by omega)
    simp [h.2.1] at this
  · exact he
  · have := h.interior (t := s+d') (by omega) (by omega)
    simp [h'.2.1] at this

/-- A tiling by concatenations induces a tiling by the old family.
The new cuts persist. No measurable choice of decompositions is needed. -/
theorem TileCuts.refine (hc : TileCuts a U x c) (ha : 0 < a) (hm : 0 < m)
    (hsub : ∀ d, a ≤ d → d ≤ a+1 → ∀ v ∈ U d, TileConcat m T v) :
    ∃ y, TileCuts m T x y ∧ ∀ t, c t = true → y t = true := by
  choose p d hp using hc.cover ha
  have hpart (s : ℤ) (e : ℕ) : ∃ r : Word, a ≤ e → e ≤ a+1 → TileAt U x c s e →
      TilePartition m T x r s (s+e) := by
    by_cases he : a ≤ e ∧ e ≤ a+1 ∧ TileAt U x c s e
    · obtain ⟨r, hr⟩ := (hsub _ he.1 he.2.1 _ he.2.2.1).chain.partition hm
      exact ⟨r, fun _ _ _ => hr⟩
    exact ⟨fun _ => false, fun hl hu hat => (he ⟨hl, hu, hat⟩).elim⟩
  choose r hr using hpart
  let y : Word := fun t => r (p t) (d t) t
  have hcut (t : ℤ) (ht : c t = true) : y t = true := by
    obtain ⟨hl, hu, hd, hd', _, hat⟩ := hp t
    have he : p t = t := by
      rcases hl.eq_or_lt with he | hlt
      · exact he
      have := hat.interior hlt hu
      simp [ht] at this
    exact (congrArg (r (p t) (d t)) he.symm).trans (hr _ _ hd hd' hat).left
  refine ⟨y, tileCuts_of_cover ?_, hcut⟩
  intro t
  obtain ⟨hl, hu, hd, hd', hct, hat⟩ := hp t
  have hseg := hr _ _ hd hd' hat
  have he : ∀ i : ℤ, p t ≤ i → i ≤ p t+d t → y i = r (p t) (d t) i := by
    intro i hi hi'
    rcases hi'.eq_or_lt with h | h
    · subst i
      exact (hcut _ hat.2.1).trans hseg.right.symm
    obtain ⟨hl', hu', _, _, hci, hat'⟩ := hp i
    obtain ⟨ep, ed⟩ := hat'.unique hat hci hct hl' hu' hi h
    simp only [y, ep, ed]
  obtain ⟨s, e, hs, hs', het, he', he₁, he₂, hcp, hat'⟩ := hseg.cover t hl hu
  exact ⟨s, e, hs', het, he₁, he₂, (he s hs (by omega)).trans hcp,
    hat'.congr_marks fun i hi hi' => he i (hs.trans hi) (hi'.trans he')⟩

theorem tiledWords_nextTiles_subset (ha : 0 < M) (hm : 0 < m) (T : TileFamily)
    (W : Fin m → Bool) (j : ℕ) (ν : Walks.Law) (δ : ℝ) :
    tiledWords M (nextTiles T W j M ν δ) ⊆ tiledWords m T := by
  rintro x ⟨c, hc⟩
  obtain ⟨y, hy, _⟩ := hc.refine (m := m) (T := T) ha hm fun _ _ _ _ hv => hv.2.2.1
  exact ⟨y, hy⟩

/-! ## Finite prefix repair for the same family

The rule below operates on one aligned block. The input includes the cut
offset p. It has no dependence on a measurable choice of decomposition. -/

variable {p : ℕ}

def signedTile (τ : Bool) (v : Fin d → Bool) : Fin d → Bool :=
  if τ then v else negateSigns v

def patchTile (H : Fin p → Bool) (v : Fin d → Bool) : Fin d → Bool :=
  fun i => if h : i.val < p then H ⟨i.val, h⟩ else v i

structure TileHead (T : TileFamily) (W : Fin m → Bool) (H : Fin p → Bool) : Prop where
  concat : TileConcat m T H
  first : tileContains H W 0
  second : tileContains H (negateSigns W) m

theorem exists_tile_head (hm : 0 < m) (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hw : W ∈ T m) (hn : negateSigns W ∈ T m) (hp : 2*m+m^2 ≤ p) :
    ∃ H : Fin p → Bool, TileHead T W H := by
  obtain ⟨x, hx, h₁, h₂⟩ := exists_tile_prefix hm hT hw hn 1 (1+p) (by omega)
  refine ⟨wordWindow 1 p x, hx.window, tileContains_window (by omega) ?_,
    tileContains_window (by omega) h₂⟩
  simpa using h₁

/-- Move the head to the left cut of a block. -/
theorem TileHead.place {H : Fin p → Bool} (h : TileHead T W H) (hs : TileSymmetric m T)
    (τ : Bool) (s : ℤ) :
    ∃ y, wordWindow s p y = signedTile τ H ∧ TileChain m T y s (s+p) ∧
      (∃ n, tileContains (signedTile τ H) W n) ∧
      (∃ n, tileContains (signedTile τ H) (negateSigns W) n) := by
  obtain ⟨y, hy⟩ := exists_tile_word s (signedTile τ H)
  refine ⟨y, hy, TileConcat.chain ?_, ?_⟩
  · rw [hy]
    cases τ
    · exact h.concat.negate hs
    · exact h.concat
  · cases τ
    · exact ⟨⟨m, by simpa [signedTile] using h.second.negate⟩, ⟨0, h.first.negate⟩⟩
    · exact ⟨⟨0, h.first⟩, ⟨m, h.second⟩⟩

theorem patchTile_window (x y : Word) (s : ℤ) (p d : ℕ) :
    patchTile (wordWindow s p y) (wordWindow s d x) =
      wordWindow s d (tileJoin (s+p) y x) := by
  funext i
  by_cases h : i.val < p
  · simp [patchTile, h, wordWindow, tileJoin]
  · simp [patchTile, h, wordWindow, tileJoin]

theorem tileContains.patch {H : Fin p → Bool} {v : Fin d → Bool} {u : Fin b → Bool}
    {n : ℕ} (h : tileContains H u n) (hp : p ≤ d) : tileContains (patchTile H v) u n := by
  obtain ⟨hn, he⟩ := h
  refine ⟨by omega, Eq.trans ?_ he⟩
  funext i
  simp [patchTile, show n+i.val < p by omega]

/-- Changing only an initial segment of length p can affect at most p
contained starts, regardless of pattern length. -/
theorem tileFrequency_patchTile (H : Fin p → Bool) (v : Fin d → Bool) (hd : 0 < d)
    (u : Fin b → Bool) :
    |tileFrequency (patchTile H v) u - tileFrequency v u| ≤ (p : ℝ)/d := by
  obtain ⟨x, hx⟩ := exists_tile_word (↑(1 : ℕ)) v
  obtain ⟨y, hy⟩ := exists_tile_word (↑(1 : ℕ)) H
  rw [← hx, ← hy, patchTile_window, segmentHits_tile, segmentHits_tile,
    ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < d by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply segmentHits_diff _ _ 1 u _ _ p (d-(b-1)-p) p
    (by omega) (by omega) (by omega) (by omega)
  intro i _ f
  exact ite_eq_right (by omega)

theorem TileGood.patch {v : Fin d → Bool} (h : TileGood j ν δ v)
    (hd : 0 < d) (hd' : 0 ≤ δ) (hp : (p : ℝ) ≤ δ*d) (H : Fin p → Bool) :
    TileGood j ν (4*δ) (patchTile H v) := by
  intro b hb hbj u
  have he := (tileFrequency_patchTile H v hd u).trans
    ((div_le_iff₀ (by positivity : (0 : ℝ) < d)).mpr hp)
  refine (abs_sub_le _ (tileFrequency v u) _).trans ?_
  linarith only [he, h b hb hbj u, hd']

/-- In the bad branch use the corresponding distinguished word. In both
branches use the first sign of the incoming block. -/
def repairTile (j : ℕ) (ν : Walks.Law) (δ : ℝ) (H : Fin p → Bool)
    (fallback : Fin d → Bool) (hd : 0 < d) (v : Fin d → Bool) : Fin d → Bool :=
  let τ := v ⟨0, hd⟩
  if TileGood j ν δ v then patchTile (signedTile τ H) v else signedTile τ fallback

theorem repairTile_negate (hν : SymmetricPatterns ν) (j : ℕ) (δ : ℝ)
    (H : Fin p → Bool) (fallback : Fin d → Bool) (hd : 0 < d) (v : Fin d → Bool) :
    repairTile j ν δ H fallback hd (negateSigns v) =
      negateSigns (repairTile j ν δ H fallback hd v) := by
  have hg : TileGood j ν δ (negateSigns v) ↔ TileGood j ν δ v :=
    ⟨fun h => by simpa using h.negate hν, fun h => h.negate hν⟩
  simp only [repairTile, hg]
  funext i
  split <;> cases he : v ⟨0, hd⟩ <;>
    simp [signedTile, negateSigns, he, patchTile] <;> split <;> simp

theorem TileSizes.repair_bound (hs : TileSizes m j A M k δ) (hu : p ≤ m^2+3*m) :
    p < M ∧ (p : ℝ) ≤ δ*M := by
  have hm := hs.pos
  have hm₂ : m ≤ m^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hm
  have hstart := slotStart_ge j A k
  have hfit := hs.fit
  have hwide := hs.wide
  have hA := hs.start
  refine ⟨by omega, ?_⟩
  exact (Nat.cast_le.mpr (show p ≤ 2*(m^2+m) by omega)).trans
    (hs.changes.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs.length) hs.tol))

theorem TileCuts.repair_cut (hc : TileCuts m T x c) (s : ℤ) :
    ∃ p : ℕ, 2*m+m^2 ≤ p ∧ p ≤ m^2+3*m ∧ c (s+p) = true ∧
      ∀ n : ℕ, 2*m+m^2 ≤ n → n < p → c (s+n) = false := by
  obtain ⟨i, hi, he, hh⟩ := hc.first_cut (s+(2*m+m^2 : ℕ))
  refine ⟨2*m+m^2+i, by omega, by omega, by rw [Nat.cast_add, ← add_assoc]; exact he, ?_⟩
  intro n hn hn'
  have hf := hh (n-(2*m+m^2)) (by omega)
  rwa [show s+(2*m+m^2 : ℕ) + ((n-(2*m+m^2) : ℕ) : ℤ) = s+n by omega] at hf

theorem repairTile_of_good {v : Fin d → Bool} (hg : TileGood j ν δ v)
    (H : Fin p → Bool) (fallback : Fin d → Bool) (hd : 0 < d)
    (i : Fin d) (hi : p ≤ i.val) : repairTile j ν δ H fallback hd v i = v i := by
  simp [repairTile, hg, patchTile, not_lt_of_ge hi]

/-- Finite correctness of the good and fallback branches on an aligned block.
The fallback can be either length from `exists_distinguished_tiles`. -/
theorem repairTile_mem {H : Fin p → Bool} {fallback : Fin d → Bool}
    (hs : TileSizes m j A M k δ) (hsym : TileSymmetric m T) (hν : SymmetricPatterns ν)
    (hH : TileHead T W H) (hf : fallback ∈ nextTiles T W j M ν δ d)
    (hc : TileCuts m T x c) (hp : p ≤ m^2+3*m) (hcut : c (s+p) = true)
    (hend : c (s+d) = true) (hd : 0 < d) :
    repairTile j ν δ H fallback hd (wordWindow s d x) ∈ nextTiles T W j M ν δ d := by
  have hMd := hf.1
  have hdM := hf.2.1
  obtain ⟨h₁, h₂⟩ := hs.repair_bound hp
  have hpd := h₁.le.trans hMd
  have hcost := h₂.trans (mul_le_mul_of_nonneg_left
    (show (M : ℝ) ≤ d by exact_mod_cast hMd) hs.tol)
  simp only [repairTile]
  split
  next hg =>
    obtain ⟨y, hy, hchain, ⟨n, hn⟩, ⟨r, hr⟩⟩ :=
      hH.place hsym (wordWindow s d x ⟨0, hd⟩) s
    refine ⟨hMd, hdM, ?_, ⟨n, hn.patch hpd⟩, ⟨r, hr.patch hpd⟩, hg.patch hd hs.tol hcost _⟩
    rw [← hy, patchTile_window]
    exact (hchain.join (hc.chain hs.pos hcut hend (by omega))).window
  next =>
    unfold signedTile
    split
    · exact hf
    · exact nextTiles_symmetric hsym hν W j M δ d hMd hdM fallback hf

/-- A candidate repair cut, read solely from the finite marker word. -/
def RepairOffset (m : ℕ) (marks : Fin d → Bool) (p : ℕ) : Prop :=
  2*m+m^2 ≤ p ∧ p ≤ m^2+3*m ∧ ∃ hp : p < d, marks ⟨p, hp⟩ = true ∧
    ∀ n : ℕ, 2*m+m^2 ≤ n → ∀ hn : n < p, marks ⟨n, hn.trans hp⟩ = false

/-- Set the offset to zero on marker words that have no qualifying cut. -/
def repairOffset (m : ℕ) (marks : Fin d → Bool) : ℕ :=
  if h : ∃ p, RepairOffset m marks p then h.choose else 0

theorem repairOffset_le (m : ℕ) (marks : Fin d → Bool) :
    repairOffset m marks ≤ m^2+3*m := by
  unfold repairOffset
  split
  next h => exact h.choose_spec.2.1
  next => exact Nat.zero_le _

theorem TileCuts.repairOffset_spec (hc : TileCuts m T x c) (s : ℤ) (hd : m^2+3*m < d) :
    RepairOffset m (wordWindow s d c) (repairOffset m (wordWindow s d c)) := by
  obtain ⟨p, hl, hu, he, hh⟩ := hc.repair_cut s
  have hex : ∃ p, RepairOffset m (wordWindow s d c) p :=
    ⟨p, hl, hu, hu.trans_lt hd, he, hh⟩
  rw [repairOffset, dite_eq_left hex]
  exact hex.choose_spec

/-- The input of a block rule consists of the old cut marks and old letters,
in that order. Both are indexed by the same finite interval. -/
abbrev BlockRule (d : ℕ) := ((Fin d → Bool) × (Fin d → Bool)) → (Fin d → Bool)

/-- A finite rule usable at every translate of a new block. -/
structure ValidBlockRule (T : TileFamily) (W : Fin m → Bool) (j M : ℕ)
    (ν : Walks.Law) (δ : ℝ) (R : BlockRule d) : Prop where
  measurable : Measurable R
  odd : ∀ marks v, R (marks, negateSigns v) = negateSigns (R (marks, v))
  unchanged : ∀ marks v, TileGood j ν δ v → ∀ i : Fin d, m^2+3*m ≤ i.val →
    R (marks, v) i = v i
  allowed : ∀ x c, TileCuts m T x c → ∀ s : ℤ, c s = true → c (s+d) = true →
    R (wordWindow s d c, wordWindow s d x) ∈ nextTiles T W j M ν δ d

/-- Fix all fillings once. On valid inputs the first inward cut is in the
block. The function is defined, measurable and sign-equivariant on all inputs. -/
theorem exists_block_rule (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hw : W ∈ T m) (hsym : TileSymmetric m T) (hν : SymmetricPatterns ν)
    (hs : TileSizes m j A M k δ)
    {fallback : Fin d → Bool} (hf : fallback ∈ nextTiles T W j M ν δ d) :
    ∃ R : BlockRule d, ValidBlockRule T W j M ν δ R := by
  have hneg := hsym _ le_rfl (Nat.le_succ _) _ hw
  have hheads (p : ℕ) : ∃ H : Fin p → Bool, 2*m+m^2 ≤ p → TileHead T W H := by
    by_cases hp : 2*m+m^2 ≤ p
    · obtain ⟨H, hH⟩ := exists_tile_head hs.pos hT hw hneg hp
      exact ⟨H, fun _ => hH⟩
    exact ⟨fun _ => false, fun h => (hp h).elim⟩
  choose H hH using hheads
  have hcap := (hs.repair_bound (p := m^2+3*m) le_rfl).1.trans_le hf.1
  have hd : 0 < d := (Nat.zero_le _).trans_lt hcap
  let R : BlockRule d := fun pair =>
    repairTile j ν δ (H (repairOffset m pair.1)) fallback hd pair.2
  refine ⟨R, Measurable.of_discrete, ?_, ?_, ?_⟩
  · intro marks v
    exact repairTile_negate hν _ _ _ _ _ _
  · intro marks v hg i hi
    exact repairTile_of_good hg _ _ _ i ((repairOffset_le m marks).trans hi)
  · intro x c hc s _ hend
    obtain ⟨hl, hu, _, hcut, _⟩ := hc.repairOffset_spec s hcap
    exact repairTile_mem hs hsym hν (hH _ hl) hf hc hu hcut hend hd

/-! ## Combined finite step -/

/-- A pair and its associated family, including all finite data for the
block rule. The exceptional prefix estimate is expressed without division. -/
structure FiniteTileStep (T : TileFamily) (W : Fin m → Bool)
    (j A M : ℕ) (ν : Walks.Law) (δ : ℝ) (xs : List Word)
    (v : Fin M → Bool) (V : Fin (M+1) → Bool) : Prop where
  short : DistinguishedTile T W j A M ν δ xs v
  long : DistinguishedTile T W j A M ν δ xs V
  refill : TileRefill m T v V
  growth : m < M
  symmetric : TileSymmetric M (nextTiles T W j M ν δ)
  refines : tiledWords M (nextTiles T W j M ν δ) ⊆ tiledWords m T
  rules : ∀ d, M ≤ d → d ≤ M+1 → ∃ R : BlockRule d, ValidBlockRule T W j M ν δ R
  cost : ((m^2+3*m : ℕ) : ℝ) ≤ δ^2*M

theorem FiniteTileStep.both {v : Fin M → Bool} {V : Fin (M+1) → Bool}
    (h : FiniteTileStep T W j A M ν δ xs v V) :
    ∀ d, M ≤ d → d ≤ M+1 → (nextTiles T W j M ν δ d).Nonempty := by
  intro d hl hu
  rcases (show d = M ∨ d = M+1 by omega) with rfl | rfl
  · exact ⟨_, h.short.mem⟩
  · exact ⟨_, h.long.mem⟩

open Filter in
/-- The finite stage at every sufficiently large index. The samples here
are the original list before adjoining negatives. The hypotheses do not
presuppose a partition, a filling, or any estimates on the new words. -/
theorem eventually_finite_tile_step [IsProbabilityMeasure ν]
    (hm : 0 < m) (hd : 0 < δ) (j : ℕ)
    (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty) (hw : W ∈ T m)
    (hs : TileSymmetric m T) (hν : SymmetricPatterns ν) :
    ∀ᶠ l : ℕ in atTop, ∀ (M : ℕ) (xs : List Word), period (l+1) ≤ (2*M)^2 →
      xs.length ≤ 2^(4*2^l) → xs ≠ [] →
      (∀ x ∈ xs, x ∈ tiledWords m T) →
      (∀ x ∈ xs, ∀ L B : ℕ, period l ^ 2 ≤ L → 2*L ≤ B → B ≤ M →
        TileGood j ν δ (wordWindow L (B-L+1) x)) →
      ∃ (v : Fin M → Bool) (V : Fin (M+1) → Bool),
        FiniteTileStep T W j (period l ^ 2) M ν δ (withNegatives xs) v V := by
  filter_upwards [eventually_distinguished_tiles hm hd j hT hw hs hν,
    eventually_tileSizes hm hd j, eventually_tileSizes hm (show 0 < δ^2 by positivity) j]
    with l htiles hs₁ hs₂
  intro M xs hM hk hx ht hg
  obtain ⟨v, V, hv, hV, hr⟩ := htiles M xs hM hk hx ht hg
  have hsize := (hs₁ _ M (withNegatives_count hk) hM).1
  have hcost := (hs₂ _ M (withNegatives_count hk) hM).1.repair_bound
    (p := m^2+3*m) le_rfl
  have hgrowth : m < M := by have := hcost.1; omega
  refine ⟨v, V, hv, hV, hr, hgrowth, nextTiles_symmetric hs hν _ _ _ _,
    tiledWords_nextTiles_subset (hm.trans hgrowth) hm _ _ _ _ _, ?_, hcost.2⟩
  intro d hl hu
  rcases (show d = M ∨ d = M+1 by omega) with rfl | rfl
  · exact exists_block_rule hT hw hs hν hsize hv.mem
  · exact exists_block_rule hT hw hs hν hsize hV.mem

/-! ## Interface to the hypotheses of `support_of_tiled_readings` -/

section Iteration

open Filter

variable {families : ℕ → TileFamily} {lengths : ℕ → ℕ} {words : ∀ n, Fin (lengths n) → Bool}
    {tol : ℕ → ℝ} {laws : ℕ → Walks.Law}

/-- At each stage, record the family used and the witness from the
finite theorem. The index of the law is one less than the new index. -/
def FiniteTileSteps (families : ℕ → TileFamily) (lengths : ℕ → ℕ)
    (words : ∀ n, Fin (lengths n) → Bool) (tol : ℕ → ℝ) (laws : ℕ → Walks.Law) : Prop :=
  ∀ n, families (n+1) = nextTiles (families n) (words n) (n+1) (lengths (n+1))
    (laws n) (tol (n+1)) ∧
    ∃ A xs V, FiniteTileStep (families n) (words n) (n+1) A (lengths (n+1))
      (laws n) (tol (n+1)) xs (words (n+1)) V

variable (h : FiniteTileSteps families lengths words tol laws)
include h

theorem FiniteTileSteps.strictMono : StrictMono lengths := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨_, _, _, hs⟩ := (h n).2
  exact hs.growth

theorem FiniteTileSteps.positive (n : ℕ) (hn : 1 ≤ n) : 0 < lengths n :=
  hn.trans (h.strictMono.id_le n)

theorem FiniteTileSteps.tendsto : Tendsto lengths atTop atTop :=
  h.strictMono.tendsto_atTop

theorem FiniteTileSteps.nested : NestedPrefixes lengths words := by
  intro n
  obtain ⟨_, _, _, hs⟩ := (h n).2
  exact hs.short.nested

theorem FiniteTileSteps.contains : ContainsPrefixes families lengths words := by
  intro n d _ _ v hv
  rw [(h n).1] at hv
  exact hv.2.2.2.1

theorem FiniteTileSteps.estimates : TileEstimates families lengths tol laws := by
  rintro (_ | n) hn b hb hbj u d _ _ v hv
  · omega
  rw [(h n).1] at hv
  exact hv.2.2.2.2.2 b hb hbj u

theorem FiniteTileSteps.refines {n k : ℕ} (hn : n ≤ k) :
    tiledWords (lengths k) (families k) ⊆ tiledWords (lengths n) (families n) := by
  induction k, hn using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k _ ih =>
    obtain ⟨hf, _, _, _, hs⟩ := h k
    rw [hf]
    exact hs.refines.trans ih

/-- It suffices to verify tiling at each reading's own level. -/
theorem FiniteTileSteps.eventually_tiled {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → Word}
    (ht : ∀ n, 1 ≤ n → ∀ᵐ p ∂μ, f n p ∈ tiledWords (lengths n) (families n))
    (j : ℕ) (hj : 1 ≤ j) :
    ∀ᶠ k in atTop, ∀ᵐ p ∂μ, f k p ∈ tiledWords (lengths j) (families j) := by
  filter_upwards [eventually_ge_atTop j] with k hk
  exact (ht k (hj.trans hk)).mono fun _ hp => h.refines hk hp

end Iteration

/-! ## Reading a single output letter from finite data

`C` marks the new cuts and `c` the old ones. Given these two marker
sequences and the old name, the lookup at t only uses the possible
blocks containing t. Its value on invalid marker sequences is immaterial. -/

abbrev BlockRules := ∀ d : ℕ, BlockRule d

def ValidBlockRules (T : TileFamily) (W : Fin m → Bool) (j M : ℕ)
    (ν : Walks.Law) (δ : ℝ) (R : BlockRules) : Prop :=
  ∀ d, M ≤ d → d ≤ M+1 → ValidBlockRule T W j M ν δ (R d)

theorem FiniteTileStep.blockRules {v : Fin M → Bool} {V : Fin (M+1) → Bool}
    (h : FiniteTileStep T W j A M ν δ xs v V) :
    ∃ R, ValidBlockRules T W j M ν δ R := by
  have hr (d : ℕ) : ∃ R : BlockRule d, M ≤ d → d ≤ M+1 → ValidBlockRule T W j M ν δ R := by
    by_cases hd : M ≤ d ∧ d ≤ M+1
    · obtain ⟨R, hR⟩ := h.rules d hd.1 hd.2
      exact ⟨R, fun _ _ => hR⟩
    exact ⟨Prod.snd, fun hl hu => (hd ⟨hl, hu⟩).elim⟩
  choose R hR using hr
  exact ⟨R, hR⟩

/-- Only distances from 0 through M and lengths M or M+1 are tested.
Read the result at time zero to define the corresponding observable. -/
def tileRead (M : ℕ) (R : BlockRules) (C c x : Word) : Word := fun t =>
  if ∃ (d : ℕ) (i : Fin d), (M ≤ d ∧ d ≤ M+1) ∧ C (t-i.val) = true ∧
      C (t-i.val+d) = true ∧ wordWindow (t-i.val+1) (d-1) C = (fun _ => false) ∧
      R d (wordWindow (t-i.val) d c, wordWindow (t-i.val) d x) i = true
  then true else false

variable {C : Word} {R : BlockRules}

/-- Extracting the letters one at a time recovers the rule on each entire
block, including the final letter and excluding the following cut. -/
theorem tileRead_window (R : BlockRules) (c x : Word) (hl : M ≤ d) (hu : d ≤ M+1)
    (hs : C s = true) (hat : TileAt U y C s d) :
    wordWindow s d (tileRead M R C c x) = R d (wordWindow s d c, wordWindow s d x) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  have hib (p : Prop) [Decidable p] : (if p then true else false) = true ↔ p := by
    by_cases hp : p <;> simp [hp]
  simp only [wordWindow, tileRead, hib]
  constructor
  · rintro ⟨e, k, _, hk, hend, hgap, hr⟩
    have hat' : TileAt (fun _ => Set.univ) y C (s+i.val-k.val) e := ⟨trivial, hend, hgap⟩
    have hat₀ : TileAt (fun _ => Set.univ) y C s d := ⟨trivial, hat.2⟩
    obtain ⟨he, rfl⟩ := hat'.unique (t := s+i.val) hat₀ hk hs
      (by omega) (by omega) (by omega) (by omega)
    have heq : k = i := Fin.ext (by omega)
    subst k
    simpa only [add_sub_cancel_right] using hr
  · intro h
    refine ⟨d, i, ⟨hl, hu⟩, ?_⟩
    rw [add_sub_cancel_right]
    exact ⟨hs, hat.2.1, hat.2.2, h⟩

theorem tileRead_translate (M : ℕ) (R : BlockRules) (C c x : Word) (a t : ℤ) :
    tileRead M R (fun i => C (a+i)) (fun i => c (a+i)) (fun i => x (a+i)) t =
      tileRead M R C c x (a+t) := by
  have he (z : Word) (s : ℤ) (d : ℕ) :
      wordWindow s d (fun i => z (a+i)) = wordWindow (a+s) d z := by
    funext i
    simp [wordWindow, add_assoc]
  simp only [tileRead, he, ← add_assoc, ← add_sub_assoc]

theorem measurable_tileRead {X : Type*} [MeasurableSpace X] {C c x : X → Word}
    (M : ℕ) (R : BlockRules) (hC : Measurable C) (hc : Measurable c) (hx : Measurable x) :
    Measurable (fun p => tileRead M R (C p) (c p) (x p)) := by
  apply Measurable.of_eval
  intro t
  unfold tileRead
  apply Measurable.ite _ measurable_const measurable_const
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun i => ?_
  have h₁ : Measurable (fun p => C p (t-i.val)) := (measurable_pi_apply _).comp hC
  have h₂ : Measurable (fun p => C p (t-i.val+d)) := (measurable_pi_apply _).comp hC
  have h₃ := (continuous_wordWindow (t-i.val+1) (d-1)).measurable.comp hC
  have h₄ := (continuous_wordWindow (t-i.val) d).measurable
  have h₅ : Measurable (fun z => R d z i) := Measurable.of_discrete
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ ?_)))
  · exact (MeasurableSet.const _).inter (MeasurableSet.const _)
  · exact h₁ (measurableSet_singleton _)
  · exact h₂ (measurableSet_singleton _)
  · exact h₃ (measurableSet_singleton _)
  · exact (h₅.comp ((h₄.comp hc).prodMk (h₄.comp hx))) (measurableSet_singleton _)

/-- Nested cuts ensure that the repaired reading is tiled at the new
scale, with exactly the supplied new markers. -/
theorem ValidBlockRules.tileCuts (hR : ValidBlockRules T W j M ν δ R)
    (hM : 0 < M) (hC : TileCuts M U y C) (hc : TileCuts m T x c)
    (hn : ∀ t, C t = true → c t = true) :
    TileCuts M (nextTiles T W j M ν δ) (tileRead M R C c x) C := by
  apply tileCuts_of_cover
  intro t
  obtain ⟨s, d, h₁, h₂, hl, hu, hs, hat⟩ := hC.cover hM t
  refine ⟨s, d, h₁, h₂, hl, hu, hs, ?_, hat.2⟩
  rw [tileRead_window R c x hl hu hs hat]
  exact (hR d hl hu).allowed x c hc s (hn _ hs) (hn _ hat.2.1)

/-- Fixing the markers and negating the name negates every output letter. -/
theorem ValidBlockRules.negate (hR : ValidBlockRules T W j M ν δ R)
    (hM : 0 < M) (hC : TileCuts M U y C) (c x : Word) :
    tileRead M R C c (negateSigns x) = negateSigns (tileRead M R C c x) := by
  funext t
  obtain ⟨s, d, h₁, h₂, hl, hu, hs, hat⟩ := hC.cover hM t
  have he : wordWindow s d (tileRead M R C c (negateSigns x)) =
      wordWindow s d (negateSigns (tileRead M R C c x)) := by
    rw [negateSigns_window, tileRead_window R c _ hl hu hs hat,
      tileRead_window R c x hl hu hs hat, negateSigns_window]
    exact (hR d hl hu).odd _ _
  have h := congrFun he (⟨(t-s).toNat, by omega⟩ : Fin d)
  simpa only [wordWindow, show s+((t-s).toNat : ℤ) = t by omega] using h

/-- A change at t is confined to a failed block test or a short prefix.
This is a pointwise implication, with no assumption on the distribution
of the cut containing t. -/
theorem ValidBlockRules.change (hR : ValidBlockRules T W j M ν δ R)
    (hl : M ≤ d) (hu : d ≤ M+1) (hs : C s = true) (hat : TileAt U y C s d)
    (h₁ : s ≤ t) (h₂ : t < s+d) (hne : tileRead M R C c x t ≠ x t) :
    ¬ TileGood j ν δ (wordWindow s d x) ∨ t < s + (m^2+3*m : ℕ) := by
  by_contra! he
  let i : Fin d := ⟨(t-s).toNat, by omega⟩
  have hh := (hR d hl hu).unchanged (wordWindow s d c) (wordWindow s d x) he.1 i
    (by have := he.2; unfold i; simp; omega)
  rw [← tileRead_window R c x hl hu hs hat] at hh
  apply hne
  simpa only [wordWindow, i, show s+((t-s).toNat : ℤ) = t by omega] using hh

end StationaryWords.Shift
