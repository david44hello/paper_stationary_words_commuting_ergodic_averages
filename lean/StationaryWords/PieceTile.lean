-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.TileStep
public import StationaryWords.PieceData
@[expose] public section

noncomputable section
namespace StationaryWords.Shift
open Set MeasureTheory Filter
open scoped Classical

/-! ## Finite simultaneous approximation on pieces, Theorem 5.5

The first slots still match the original samples and their negatives.
Each further slot matches a tiled splice built for just that interval.
All samples are read at their absolute indices. -/

variable {m j A M d k L B b : ℕ} {T : TileFamily} {W : Fin m → Bool}
    {ν : Walks.Law} {δ η : ℝ} {xs : List Word} {x y c : Word} {s t : ℤ}

/-! ### Extending a finite chain to a tiled word -/

private theorem copy_at {c' : Word} (ha : TileAt T x c s d)
    (hx : ∀ i : ℤ, s ≤ i → i < s+d → y i = x i)
    (hc : ∀ i : ℤ, s ≤ i → i ≤ s+d → c' i = c i) : TileAt T y c' s d := by
  have hw : wordWindow s d y = wordWindow s d x := by
    funext i
    exact hx (s+i.val) (by omega) (by omega)
  have h := ha.congr_marks hc
  exact ⟨hw.symm ▸ h.1, h.2⟩

private theorem replace_chain (hm : 0 < m) (hc : TileCuts m T x c)
    (hs : c s = true) (ht : c t = true) (hy : TileChain m T y s t) :
    ∃ w ∈ tiledWords m T, ∀ i : ℤ, s ≤ i → i < t → w i = y i := by
  obtain ⟨a, ha⟩ := hy.partition hm
  let w : Word := fun i => if s ≤ i ∧ i < t then y i else x i
  let q : Word := fun i => if s ≤ i ∧ i < t then a i else c i
  have hw (i : ℤ) (hl : s ≤ i) (hu : i < t) : w i = y i := ite_eq_left ⟨hl, hu⟩
  have hq (i : ℤ) (hl : s ≤ i) (hu : i ≤ t) : q i = a i := by
    rcases hu.eq_or_lt with rfl | h
    · simp [q, ht, ha.right]
    exact ite_eq_left ⟨hl, h⟩
  refine ⟨w, ⟨q, tileCuts_of_cover ?_⟩, hw⟩
  intro i
  by_cases hi : s ≤ i ∧ i < t
  · obtain ⟨p, e, hp, hpi, hie, he, lo, up, hpq, hat⟩ := ha.cover i hi.1 hi.2
    exact ⟨p, e, hpi, hie, lo, up, (hq _ hp (by omega)).trans hpq,
      copy_at hat (fun n hn hn' => hw n (by omega) (by omega))
        (fun n hn hn' => hq n (by omega) (by omega))⟩
  obtain ⟨p, e, hpi, hie, lo, up, hpc, hat⟩ := hc.cover hm i
  have hout : p+e ≤ s ∨ t ≤ p := by
    by_contra! hh
    rcases lt_or_ge i s with hil | hil
    · exact Bool.noConfusion (hs.symm.trans (hat.interior (by omega) hh.1))
    exact Bool.noConfusion (ht.symm.trans (hat.interior hh.2 (by omega)))
  have hqc (n : ℤ) (hn : p ≤ n) (hn' : n ≤ p+e) : q n = c n := by
    by_cases h : s ≤ n ∧ n < t
    · have he : n = s := by omega
      rw [hq _ h.1 h.2.le, he, ha.left, hs]
    exact ite_eq_right h
  exact ⟨p, e, hpi, hie, lo, up, (hqc _ le_rfl (by omega)).trans hpc,
    copy_at hat (fun _ hl hu => ite_eq_right (by omega)) hqc⟩

/-- Keep an arbitrary old tiling outside two additional filling intervals. -/
theorem TileChain.extend_tiled (hy : TileChain m T y s t) (hm : 0 < m)
    (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty) (hx : x ∈ tiledWords m T) :
    ∃ w ∈ tiledWords m T, ∀ i : ℤ, s ≤ i → i < t → w i = y i := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨a, _, ha, _⟩ := hc.last_cut (s-(m^2 : ℕ))
  obtain ⟨b, _, hb, _⟩ := hc.first_cut (t+(m^2 : ℕ))
  obtain ⟨u, hu⟩ := exists_tile_fill hm hT (s-(m^2 : ℕ)-a) s (by omega)
  obtain ⟨v, hv⟩ := exists_tile_fill hm hT t (t+(m^2 : ℕ)+b) (by omega)
  obtain ⟨w, hw, he⟩ := replace_chain hm hc ha hb ((hu.join hy).join hv)
  refine ⟨w, hw, fun i hl hu' => ?_⟩
  rw [he i (by omega) (by omega)]
  simp [tileJoin, hu', not_lt.mpr hl]

/-! ### Floor cuts and the old tiles on each piece -/

/-- The half-open cuts of the d pieces, with the first left edge moved to L. -/
private def edge (L B d r : ℕ) : ℕ := if r = 0 then L else r*B/d+1

private theorem edge_zero : edge L B d 0 = L := rfl

private theorem edge_last (hd : 0 < d) : edge L B d d = B+1 := by
  simp [edge, hd.ne', Nat.mul_div_cancel_left _ hd]

private theorem edge_wide (hd : 0 < d) (h : 2*L*d ≤ B) (r : ℕ) :
    edge L B d r + L ≤ edge L B d (r+1) ∧ 2*L+1 ≤ edge L B d (r+1) := by
  have he : r*B/d + 2*L ≤ (r+1)*B/d := by
    rw [Nat.le_div_iff_mul_le hd, Nat.add_mul, Nat.succ_mul r B]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) h
  rw [edge, edge, ite_eq_right (show r+1 ≠ 0 by omega)]
  have : 0 ≤ r*B/d := Nat.zero_le _
  split <;> omega

private theorem edge_bounds (hd : 0 < d) (h : 2*L*d ≤ B) {r : ℕ} (hr : r ≤ d) :
    L ≤ edge L B d r ∧ edge L B d r ≤ B+1 ∧
      (edge L B d r = L ∨ 2*L+1 ≤ edge L B d r) := by
  have hm : Monotone (edge L B d) :=
    monotone_nat_of_le_succ fun i => (Nat.le_add_right _ _).trans (edge_wide hd h i).1
  refine ⟨hm (Nat.zero_le r), (hm hr).trans_eq (edge_last hd), ?_⟩
  cases r with
  | zero => exact .inl rfl
  | succ i => exact .inr (edge_wide hd h i).2

private theorem index_on_piece (hd : 0 < d) (hl : 0 < L) (hb : 0 < B)
    (i : Fin d) {n : ℕ} (hn : edge L B d i.val ≤ n)
    (hn' : n < edge L B d (i.val+1)) : pieceIndex hd B n = i := by
  have hlow : i.val * B / d < n := by
    unfold edge at hn
    split at hn
    · rename_i hi
      simp [hi]
      omega
    omega
  have hhigh : n ≤ (i.val+1)*B/d := by simpa [edge] using hn'
  rw [Nat.div_lt_iff_lt_mul hd] at hlow
  rw [Nat.le_div_iff_mul_le hd] at hhigh
  have he : (n*d-1)/B = i.val := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      change (n*d-1)/B < i.val+1
      rw [Nat.div_lt_iff_lt_mul hb]
      omega
    exact (Nat.le_div_iff_mul_le hb).mpr (by omega)
  apply Fin.ext
  change (n*d-1)/B % d = i.val
  rw [he, Nat.mod_eq_of_lt i.isLt]

private def PieceCores (m L B : ℕ) (z : Fin d → Word) (y : Word) (r : ℕ) : Prop :=
  ∀ i : Fin d, i.val < r →
    TileCore m (edge L B d i.val) (edge L B d (i.val+1)-1) y (z i)

private theorem PieceCores.congr {z : Fin d → Word} {r : ℕ}
    (h : PieceCores m L B z x r) (hd : 0 < d) (hw : 2*L*d ≤ B)
    (he : ∀ n : ℕ, L ≤ n → n < edge L B d r → y n = x n) :
    PieceCores m L B z y r := by
  intro i hi
  apply (h i hi).congr
  intro n hn hn'
  have hp := (edge_bounds hd hw i.isLt.le).1
  have hu := (edge_wide hd hw i.val).2
  have hm : Monotone (edge L B d) :=
    monotone_nat_of_le_succ fun a => (Nat.le_add_right _ _).trans (edge_wide hd hw a).1
  have : edge L B d (i.val+1) ≤ edge L B d r := hm hi
  exact he n (by omega) (by omega)

private theorem splice_chain (hm : 0 < m) (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hd : 0 < d) (hw : 2*L*d ≤ B) (hl : 2*(m^2+m) ≤ L)
    (z : Fin d → Word) (hz : ∀ i, z i ∈ tiledWords m T) (r : ℕ) (hr : r ≤ d) :
    ∃ y, TileChain m T y L (edge L B d r) ∧ PieceCores m L B z y r := by
  induction r with
  | zero => exact ⟨fun _ => false, .nil _, fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ r ih =>
    obtain ⟨x, hx, hx'⟩ := ih (by omega)
    obtain ⟨hle, hpos⟩ := edge_wide hd hw r
    have he : edge L B d (r+1)-1+1 = edge L B d (r+1) := by omega
    obtain ⟨y, hy, hy'⟩ := exists_tile_copy (L := edge L B d r)
      (B := edge L B d (r+1)-1) hm hT (hz ⟨r, hr⟩) (by omega)
    rw [he] at hy
    refine ⟨_, hx.join hy, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · exact hx'.congr (y := tileJoin (edge L B d r) x y) hd hw
        (fun n _ hu => ite_eq_left (by omega)) i hlt
    have hi' : i = ⟨r, hr⟩ := Fin.ext heq
    subst i
    exact hy'.congr fun n hn _ => ite_eq_right (by omega)

private theorem splice_changes (hd : 0 < d) (hl : 0 < L) (hb : 0 < B)
    {z : Fin d → Word} (hc : PieceCores m L B z y d) :
    ((Finset.Icc L B).filter fun n : ℕ => y n ≠ z (pieceIndex hd B n) n).card ≤
      d * (2*(m^2+m)) := by
  let F (r : ℕ) := (Finset.Ico L (edge L B d r)).filter fun n : ℕ =>
    y n ≠ z (pieceIndex hd B n) n
  have h (r : ℕ) (hr : r ≤ d) : (F r).card ≤ r * (2*(m^2+m)) := by
    induction r with
    | zero => simp [F, edge_zero]
    | succ r ih =>
      let i : Fin d := ⟨r, hr⟩
      let G := (Finset.Icc (edge L B d r) (edge L B d (r+1)-1)).filter
        fun n : ℕ => y n ≠ z i n
      have hs : F (r+1) ⊆ F r ∪ G := by
        intro n hn
        obtain ⟨hn, ne⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnl, hnu⟩ := Finset.mem_Ico.mp hn
        apply Finset.mem_union.mpr
        rcases lt_or_ge n (edge L B d r) with ht | ht
        · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hnl, ht⟩, ne⟩)
        rw [index_on_piece hd hl hb i ht hnu] at ne
        exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht, by omega⟩, ne⟩)
      rw [Nat.succ_mul]
      exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (ih (by omega)) (hc i hr).changes))
  have he : Finset.Icc L B = Finset.Ico L (edge L B d d) := by
    rw [edge_last hd]
    ext
    simp
  rw [he]
  exact h d le_rfl

/-! ### Counts inside one assigned interval

The tests always start at L. At each noninitial cut C the test up to C−1
is available, so subtraction also controls the short interior pieces.
Counts of *all* starts are additive across the cuts. -/

private def SlotTests (j L B : ℕ) (ν : Walks.Law) (η : ℝ) (x : Word) : Prop :=
  ∀ E : ℕ, 2*L ≤ E → E ≤ B → TileGood j ν η (wordWindow L (E-L+1) x)

private theorem prefix_error (hη : 0 ≤ η) (hl : 0 < L) (hg : SlotTests j L B ν η x)
    {C : ℕ} (hu : C ≤ B+1) (hc : C = L ∨ 2*L+1 ≤ C)
    (hb : 1 ≤ b) (hbj : b ≤ j) (u : Fin b → Bool) :
    |segmentHits x L u (C-L) - ((C-L : ℕ) : ℝ) * Walks.patternProb ν u| ≤ η*B + j := by
  rcases hc with rfl | hc
  · simp [segmentHits]
    positivity
  have ht := hg (C-1) (by omega) (by omega) b hb hbj u
  have hp : (0 : ℝ) < (C-L : ℕ) := by exact_mod_cast (show 0 < C-L by omega)
  rw [show C-1-L+1 = C-L by omega, segmentHits_tile, div_sub' hp.ne', abs_div, abs_of_pos hp,
    div_le_iff₀ hp] at ht
  have he := segmentHits_diff x x L u (C-L) (C-L-(b-1)) 0 (C-L-(b-1)) j
    (by omega) (by omega) (by omega) (by omega) (by intros; rfl)
  have hw := mul_le_mul_of_nonneg_left
    (show ((C-L : ℕ) : ℝ) ≤ B by exact_mod_cast (show C-L ≤ B by omega)) hη
  exact (abs_sub_le _ (segmentHits x L u (C-L-(b-1))) _).trans (by linarith)

private theorem hits_split (x : Word) (u : Fin b → Bool) {S E : ℕ}
    (hs : L ≤ S) (he : S ≤ E) :
    segmentHits x L u (E-L) = segmentHits x L u (S-L) + segmentHits x S u (E-S) ∧
    ((E-L : ℕ) : ℝ) = ((S-L : ℕ) : ℝ) + ((E-S : ℕ) : ℝ) := by
  have h : E-L = S-L+(E-S) := by omega
  rw [h, segmentHits_add, Nat.cast_add, show L+(S-L) = S by omega]
  exact ⟨rfl, rfl⟩

private theorem piece_error (hη : 0 ≤ η) (hl : 0 < L) (hg : SlotTests j L B ν η x)
    {S E : ℕ} (hs : L ≤ S) (hs' : S = L ∨ 2*L+1 ≤ S)
    (he : S < E) (he' : 2*L+1 ≤ E) (hu : E ≤ B+1)
    (hc : TileCore m S (E-1) y x)
    (hcost : 2*((m^2+m : ℕ) : ℝ) + 3*j ≤ η*B)
    (hb : 1 ≤ b) (hbj : b ≤ j) (u : Fin b → Bool) :
    |segmentHits y S u (E-S) - ((E-S : ℕ) : ℝ) * Walks.patternProb ν u| ≤ 3*η*B := by
  have hp := prefix_error hη hl hg (he.le.trans hu) hs' hb hbj u
  have hq := prefix_error hη hl hg hu (.inr he') hb hbj u
  obtain ⟨hsplit, hlen⟩ := hits_split x u hs he.le
  rw [hsplit, hlen, add_mul] at hq
  let R := m^2+m
  have hh : |segmentHits y S u (E-S) - segmentHits x S u (E-S)| ≤
      ((2*R+j : ℕ) : ℝ) := by
    apply segmentHits_diff y x S u (E-S) (E-S) R (E-S-(2*R+j)) (2*R+j)
      (by omega) (by omega) (by omega) (by omega)
    intro i hi f
    exact hc _ (by change S+R ≤ _; omega) (by change _+R ≤ E-1; omega)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hh
  unfold R at hh
  rw [abs_le] at hp hq hh ⊢
  constructor <;> linarith only [hp, hq, hh, hcost]

private theorem splice_hits (hη : 0 ≤ η) (hl : 0 < L) (hd : 0 < d) (hw : 2*L*d ≤ B)
    {z : Fin d → Word} (hg : ∀ i, SlotTests j L B ν η (z i))
    (hc : PieceCores m L B z y d) (hcost : 2*((m^2+m : ℕ) : ℝ) + 3*j ≤ η*B)
    (hb : 1 ≤ b) (hbj : b ≤ j) (u : Fin b → Bool) :
    |segmentHits y L u (B-L+1) - ((B-L+1 : ℕ) : ℝ)*Walks.patternProb ν u| ≤
      d*(3*η*B) := by
  have h (r : ℕ) (hr : r ≤ d) :
      |segmentHits y L u (edge L B d r-L) -
        ((edge L B d r-L : ℕ) : ℝ)*Walks.patternProb ν u| ≤ r*(3*η*B) := by
    induction r with
    | zero => simp [edge_zero, segmentHits]
    | succ r ih =>
      obtain ⟨hs, _, hs'⟩ := edge_bounds hd hw (show r ≤ d by omega)
      obtain ⟨he, he'⟩ := edge_wide hd hw r
      have hu := (edge_bounds hd hw (show r+1 ≤ d from hr)).2.1
      have ht : edge L B d r < edge L B d (r+1) := by omega
      have hprev := ih (by omega)
      have hnext := piece_error hη hl (hg ⟨r, hr⟩) hs hs' ht he' hu
        (hc ⟨r, hr⟩ hr) hcost hb hbj u
      obtain ⟨hsplit, hlen⟩ := hits_split y u hs ht.le
      rw [hsplit, hlen, add_mul, Nat.cast_succ, add_mul, one_mul]
      rw [abs_le] at hprev hnext ⊢
      constructor <;> linarith only [hprev, hnext]
  have he := h d le_rfl
  have hb' : 2*L ≤ B := (Nat.le_mul_of_pos_right _ hd).trans hw
  rwa [edge_last hd, show B+1-L = B-L+1 by omega] at he

private theorem splice_good (hη : 0 ≤ η) (hsmall : 10*((j : ℝ)+1)*η ≤ δ)
    (hl : 0 < L) (hd : 0 < d) (hdj : d ≤ j) (hw : 2*L*d ≤ B)
    {z : Fin d → Word} (hg : ∀ i, SlotTests j L B ν η (z i))
    (hc : PieceCores m L B z y d) (hcost : 2*((m^2+m : ℕ) : ℝ) + 3*j ≤ η*B) :
    TileGood j ν δ (wordWindow L (B-L+1) y) := by
  intro b hb hbj u
  have hmain := splice_hits hη hl hd hw hg hc hcost hb hbj u
  have htrim := segmentHits_diff y y L u (B-L+1-(b-1)) (B-L+1) 0 (B-L+1-(b-1)) j
    (by omega) (by omega) (by omega) (by omega) (by intros; rfl)
  have hpos : (0 : ℝ) < (B-L+1 : ℕ) := by positivity
  rw [segmentHits_tile, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine (abs_sub_le _ (segmentHits y L u (B-L+1)) _).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ j by exact_mod_cast hdj)
    (show 0 ≤ 3*η*B by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) B)
  have hb' : 2*L ≤ B := (Nat.le_mul_of_pos_right _ hd).trans hw
  have h₃ := mul_le_mul_of_nonneg_left
    (show (B : ℝ) ≤ 2*(↑(B-L+1 : ℕ) : ℝ) by exact_mod_cast (show B ≤ 2*(B-L+1) by omega))
    (show 0 ≤ δ from le_trans (by positivity) hsmall)
  have h₄ : 0 ≤ (j : ℝ)*η*B := by positivity
  have h₅ : (j : ℝ) ≤ η*B := le_trans (by
    have := Nat.cast_nonneg (α := ℝ) (m^2+m)
    linarith [Nat.cast_nonneg (α := ℝ) j]) hcost
  linarith only [htrim, hmain, h₁, h₂, h₃, h₄, h₅, Nat.cast_nonneg (α := ℝ) j]

/-- The word assigned to a tuple needs a frequency estimate only on its own slot. -/
private theorem splice_word (hm : 0 < m) (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hη : 0 ≤ η) (hsmall : 10*((j : ℝ)+1)*η ≤ δ)
    (hl : 0 < L) (hwide : 2*(m^2+m) ≤ L)
    (hd : 0 < d) (hdj : d ≤ j) (hw : 2*L*d ≤ B)
    (z : Fin d → Word) (ht : ∀ i, z i ∈ tiledWords m T)
    (hg : ∀ i, SlotTests j L B ν η (z i)) (hcost : 2*((m^2+m : ℕ) : ℝ) + 3*j ≤ η*B) :
    ∃ y ∈ tiledWords m T, TileGood j ν δ (wordWindow L (B-L+1) y) ∧
      (((Finset.Icc L B).filter fun n : ℕ => y n ≠ z (pieceIndex hd B n) n).card : ℝ)
        ≤ δ * B := by
  obtain ⟨u, hu, hc⟩ := splice_chain hm hT hd hw hwide z ht d le_rfl
  obtain ⟨y, hy, he⟩ := hu.extend_tiled hm hT (ht ⟨0, hd⟩)
  have hc' := hc.congr (y := y) hd hw (fun n hn hn' => he n (by omega) (by omega))
  refine ⟨y, hy, splice_good hη hsmall hl hd hdj hw hg hc' hcost, ?_⟩
  have hb : 0 < B := (show 0 < 2*L*d by positivity).trans_le hw
  refine (Nat.cast_le (α := ℝ) |>.mpr (splice_changes hd hl hb hc')).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have h₁ : 2*((m^2+m : ℕ) : ℝ) ≤ η*B := by linarith [Nat.cast_nonneg (α := ℝ) j]
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right (by
    have : (d : ℝ) ≤ j := by exact_mod_cast hdj
    linarith [Nat.cast_nonneg (α := ℝ) j]) hη).trans hsmall

/-! ### Enumeration and space for the extra slots -/

/-- Indices into a list allow repetitions even when its entries are distinct. -/
private abbrev Requests (j : ℕ) (xs : List Word) :=
  Σ i : Fin j, Fin (i.val+1) → Fin xs.length

private def slotCount (j : ℕ) (xs : List Word) := xs.length + Fintype.card (Requests j xs)

private theorem slot_count_bound {l : ℕ} (hk : xs.length ≤ 2^(1+4*2^l)) :
    slotCount j xs ≤ (j+1) * (2^(1+4*2^l))^(j+1) := by
  let s := 2^(1+4*2^l)
  have hs : 0 < s := by unfold s; positivity
  have h : Fintype.card (Requests j xs) ≤ j * s^(j+1) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : Fin j, s^(j+1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        exact (Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right hs (by omega))
      _ = _ := by simp
  have he : xs.length ≤ s^(j+1) :=
    hk.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hs (show 1 ≤ j+1 by omega))
  rw [Nat.succ_mul j]
  exact (Nat.add_le_add he h).trans_eq (Nat.add_comm _ _)

/-- For fixed j even the logarithm of the *last endpoint* fits below 3 log₂ P.
The exponent of the inner power in P contains the unbounded factor l+1. -/
private theorem piece_log_bound {l : ℕ} (hj : j+2 ≤ l)
    (hk : xs.length ≤ 2^(1+4*2^l)) :
    (j+2)*slotCount j xs ≤ 2^((l+1)*2^(l+4)) := by
  have hl : l < 2^l := Nat.lt_two_pow_self
  refine (Nat.mul_le_mul (hj.trans hl.le) (slot_count_bound hk)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (show j+1 ≤ 2^l by omega))).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [pow_add 2 l 4]
  norm_num
  have h : (1+4*2^l)*(j+1) ≤ (1+4*2^l)*(l+1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith [show 1 ≤ 2^l by omega]

private theorem piece_space {P : ℕ} (hp : 2 ≤ P)
    (hg : P^16 ≤ (2*M)^2) (hk : 2^((j+2)*k) ≤ P) :
    2*slotStart j (P^2) k ≤ M := by
  have hp' : 0 < P := by omega
  have hs := slotStart_bound j k (A := P^2) (by positivity)
  have ht : P^8 ≤ 2*M := by
    have h : (P^8)^2 ≤ (2*M)^2 := by rw [← pow_mul]; exact hg
    nlinarith
  have h₄ : 4 ≤ P^5 :=
    (show 4 ≤ 2^5 by norm_num).trans (Nat.pow_le_pow_left hp _)
  have hu : 4*slotStart j (P^2) k ≤ P^8 := by
    refine (Nat.mul_le_mul h₄ (hs.trans (Nat.mul_le_mul_right _ hk))).trans_eq ?_
    ring
  omega

private theorem more_slots {P : ℕ} (hs : TileSizes m j (P^2) M 0 (δ/3))
    (hc : 2*(m^2+m)+j ≤ P) (hk : k+1 ≤ P)
    (hfit : 2*slotStart j (P^2) k ≤ M) : TileSizes m j (P^2) M k δ := by
  have hd : 0 ≤ δ := by linarith [hs.tol]
  refine ⟨hs.pos, hd, hs.initial, hs.wide, hfit, ?_, ?_⟩
  · exact hs.changes.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h₁ : ((k : ℝ)+1)*(2*((m^2+m : ℕ) : ℝ)+j) ≤ ((P^2 : ℕ) : ℝ) := by
    rw [sq P]
    exact_mod_cast Nat.mul_le_mul hk hc
  have h₂ : (j : ℝ) ≤ ((P^2 : ℕ) : ℝ) := by
    rw [sq P]
    exact_mod_cast (show j ≤ P by omega).trans (Nat.le_mul_of_pos_right P (by omega))
  have h₃ := hs.budget
  rw [Nat.cast_zero, zero_add, one_mul] at h₃
  linarith only [h₁, h₂, h₃, Nat.cast_nonneg (α := ℝ) (m^2+m), Nat.cast_nonneg (α := ℝ) j]

private theorem eventually_piece_sizes (hm : 0 < m) (hd : 0 < δ) (hη : 0 < η) (j : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ (M : ℕ) (xs : List Word), period (l+1) ≤ (2*M)^2 →
      xs.length ≤ 2^(1+4*2^l) →
      TileSizes m j (period l ^ 2) M (slotCount j xs) δ ∧
      2*((m^2+m : ℕ) : ℝ) + 3*j ≤ η*(period l ^ 2 : ℕ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2*((m^2+m : ℕ) : ℝ) + 3*j)/η)
  filter_upwards [eventually_tileSizes hm (show 0 < δ/3 by positivity) j,
    eventually_ge_atTop (j+2), eventually_ge_atTop (2*(m^2+m)+j),
    eventually_ge_atTop n] with l hs hj hc hl
  intro M xs hM hk
  have hp := tile_period_ge l
  have hp₂ : 2 ≤ period l := by omega
  have hpow : 2^((j+2)*slotCount j xs) ≤ period l :=
    Nat.pow_le_pow_right (by norm_num) (piece_log_bound hj hk)
  have hfit := piece_space hp₂ ((tile_period_growth l).trans hM) hpow
  have hk' : slotCount j xs + 1 ≤ period l := by
    have h : slotCount j xs ≤ (j+2)*slotCount j xs := Nat.le_mul_of_pos_left _ (by omega)
    exact (h.trans_lt Nat.lt_two_pow_self).trans_le hpow
  refine ⟨more_slots (hs 0 M (Nat.zero_le _) hM).1 (hc.trans hp.le) hk' hfit, ?_⟩
  rw [mul_comm η, ← div_le_iff₀ hη]
  have h : period l ≤ period l ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  exact hn.le.trans (by exact_mod_cast hl.trans (hp.le.trans h))

/-! ### Turning the extra slots into simultaneous matches -/

private theorem original_matches {ys : List Word} {v : Fin d → Bool}
    (h : TileMatches j A δ (xs ++ ys) v) : TileMatches j A δ xs v := by
  intro w he i
  let p : Fin (xs ++ ys).length := ⟨i.val, by simp; omega⟩
  have hp : (xs ++ ys)[p] = xs[i] := by simp [p, List.getElem_append_left i.isLt]
  have h' := h w he p
  rw [hp] at h'
  exact h'

private theorem prefix_changes (hδ : 0 ≤ δ) (hl : 0 < L) (hB : 2^j * L ≤ B)
    (z : ℕ → Bool)
    (hw : (((Finset.Icc L B).filter fun n : ℕ => x n ≠ y n).card : ℝ) ≤ δ*(B-L+1 : ℕ))
    (hy : (((Finset.Icc L B).filter fun n : ℕ => y n ≠ z n).card : ℝ) ≤ δ*B) :
    (((Finset.Icc 1 B).filter fun n : ℕ => x n ≠ z n).card : ℝ) ≤
      (2/2^j + 10*δ)*B := by
  have hs : ((Finset.Icc 1 B).filter fun n : ℕ => x n ≠ z n) ⊆
      Finset.Ico 1 L ∪ (((Finset.Icc L B).filter fun n : ℕ => x n ≠ y n) ∪
        ((Finset.Icc L B).filter fun n : ℕ => y n ≠ z n)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hn ⊢
    rcases lt_or_ge n L with h | h
    · exact .inl ⟨hn.1.1, h⟩
    by_cases he : x n = y n
    · exact .inr (.inr ⟨⟨h, hn.1.2⟩, fun e => hn.2 (he.trans e)⟩)
    exact .inr (.inl ⟨⟨h, hn.1.2⟩, he⟩)
  have h := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (show (Finset.Ico 1 L).card ≤ L by rw [Nat.card_Ico]; omega)
      (Finset.card_union_le _ _)))
  have h₁ : (L : ℝ) ≤ 2/2^j*(B : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (L : ℝ)]
    have hb : (2 : ℝ)^j*L ≤ B := by exact_mod_cast hB
    linarith [Nat.cast_nonneg (α := ℝ) B]
  have h₂ := mul_le_mul_of_nonneg_left
    (show ((B-L+1 : ℕ) : ℝ) ≤ B by
      have : L ≤ B := (Nat.le_mul_of_pos_left _ (by positivity)).trans hB
      exact_mod_cast (show B-L+1 ≤ B by omega)) hδ
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_add, Nat.cast_add]
  linarith only [h₁, h₂, hw, hy, show 0 ≤ δ*(B : ℝ) by positivity]

private def Represents (q : Requests j xs) (L B : ℕ) (δ : ℝ) (y : Word) : Prop :=
  (((Finset.Icc L B).filter fun n : ℕ =>
    y n ≠ xs.get (q.2 (pieceIndex (Nat.succ_pos q.1.val) B n)) n).card : ℝ) ≤ δ*B

private theorem extra_matches (hs : TileSizes m j A M (xs.length+k) δ)
    (e : Fin k ≃ Requests j xs) (f : Fin k → Word)
    (hf : ∀ i : Fin k, Represents (e i) (slotStart j A (xs.length+i.val))
      (slotEnd j A (xs.length+i.val)) δ (f i))
    {v : Fin M → Bool} (h : TileMatches j A δ (xs ++ List.ofFn f) v) :
    PieceMatches j A δ xs v := by
  intro d hd hdj z hz
  cases d with
  | zero => omega
  | succ r =>
    choose a ha using fun i => List.mem_iff_get.mp (hz i)
    let q : Requests j xs := ⟨⟨r, hdj⟩, a⟩
    let i := e.symm q
    let p : Fin (xs ++ List.ofFn f).length := ⟨xs.length+i.val, by simp⟩
    let L := slotStart j A (xs.length+i.val)
    let B := slotEnd j A (xs.length+i.val)
    have hr : e i = q := e.apply_symm_apply _
    have hf' := hf i
    rw [hr] at hf'
    have hz' : z = fun t => xs.get (a t) := funext fun t => (ha t).symm
    have hy : (((Finset.Icc L B).filter fun n : ℕ =>
        f i n ≠ z (pieceIndex hd B n) n).card : ℝ) ≤ δ*B := by
      rw [hz']
      exact hf'
    have hL : A ≤ L := slotStart_ge _ _ _
    have hB : 2^j * L ≤ B :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
    have he : B < slotStart j A (xs.length+k) := slotEnd_lt _ _ (Nat.add_lt_add_left i.isLt _)
    have hfit := hs.fit
    refine ⟨B, (Nat.mul_le_mul_left _ hL).trans hB, by omega, fun w hw => ?_⟩
    have hp : (xs ++ List.ofFn f)[p] = f i := by
      simp [p, List.getElem_append_right (Nat.le_add_right _ _)]
    obtain ⟨_, _, _, hcopy⟩ := h w hw p
    rw [hp] at hcopy
    exact prefix_changes hs.tol (hs.start.trans_le hL) hB
      (fun n => z (pieceIndex hd B n) n) hcopy hy

private theorem attach_samples {w : Word} (hw : w ∈ xs)
    (hfit : 2*slotStart j A (xs.length+k) ≤ M)
    (ht : ∀ x ∈ xs, x ∈ tiledWords m T)
    (hg : ∀ x ∈ xs, ∀ L B : ℕ, A ≤ L → 2*L ≤ B → B ≤ M →
      TileGood j ν δ (wordWindow L (B-L+1) x))
    (f : Fin k → Word) (hf : ∀ i, f i ∈ tiledWords m T)
    (hf' : ∀ i : Fin k, let L := slotStart j A (xs.length+i.val)
                        let B := slotEnd j A (xs.length+i.val)
                        TileGood j ν δ (wordWindow L (B-L+1) (f i))) :
    TileSamples m T j A M ν δ (xs ++ List.ofFn f) w := by
  refine ⟨?_, ?_, ht w hw, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ht x h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact hf i
  · intro p
    have hp : p.val < xs.length+k := by simpa using p.isLt
    by_cases he : p.val < xs.length
    · have he' : (xs ++ List.ofFn f)[p] = xs[p.val] := by
        simp [List.getElem_append_left he]
      rw [he']
      exact hg _ (List.getElem_mem _) _ _ (slotStart_ge _ _ _) (slotEnd_ge _ _ _)
        (by have := slotEnd_lt j A hp; omega)
    let i : Fin k := ⟨p.val-xs.length, by omega⟩
    have hi : xs.length+i.val = p.val := Nat.add_sub_of_le (by omega)
    have he' : (xs ++ List.ofFn f)[p] = f i := by
      simp [i, List.getElem_append_right (le_of_not_gt he)]
    have h := hf' i
    rw [hi] at h
    rw [he']
    exact h
  · have htail := hg w hw (slotStart j A (xs.length+k)) M (slotStart_ge _ _ _) hfit le_rfl
    have hlen : (xs ++ List.ofFn f).length = xs.length+k := by simp
    rw [← hlen] at htail
    exact htail

private theorem extra_sample (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hs : TileSizes m j A M k δ)
    (hη : 0 ≤ η) (hsmall : 10*((j : ℝ)+1)*η ≤ δ)
    (hcost : 2*((m^2+m : ℕ) : ℝ) + 3*j ≤ η*A)
    (ht : ∀ x ∈ xs, x ∈ tiledWords m T)
    (hg : ∀ x ∈ xs, ∀ L B : ℕ, A ≤ L → 2*L ≤ B → B ≤ M →
      TileGood j ν η (wordWindow L (B-L+1) x))
    (q : Requests j xs) (i : ℕ) (hi : i < k) :
    let L := slotStart j A i
    let B := slotEnd j A i
    ∃ y ∈ tiledWords m T, TileGood j ν δ (wordWindow L (B-L+1) y) ∧
      Represents q L B δ y := by
  let L := slotStart j A i
  let B := slotEnd j A i
  have hl : A ≤ L := slotStart_ge _ _ _
  have hb : 2*L ≤ B := slotEnd_ge _ _ _
  have hu : B ≤ M := by
    have h : B < slotStart j A k := slotEnd_lt j A hi
    have := hs.fit
    omega
  have hwide : 2*L*(q.1.val+1) ≤ B := by
    have hle : q.1.val+1 ≤ 2^j := (Nat.succ_le_of_lt q.1.isLt).trans Nat.lt_two_pow_self.le
    refine (Nat.mul_le_mul_left (2*L) hle).trans_eq ?_
    change 2*L*2^j = 2^(j+1)*L
    ring
  have hmem (r : Fin (q.1.val+1)) : xs.get (q.2 r) ∈ xs := List.get_mem _ _
  exact splice_word hs.pos hT hη hsmall (hs.start.trans_le hl) (hs.wide.trans hl)
    (Nat.succ_pos q.1.val) q.1.isLt hwide (fun r => xs.get (q.2 r))
    (fun r => ht _ (hmem r)) (fun r E he he' => hg _ (hmem r) L E hl he (he'.trans hu))
    (hcost.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show A ≤ B by omega)) hη))

private theorem piece_tiles [IsProbabilityMeasure ν]
    (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty)
    (hw : W ∈ T m) (hn : (fun i => !(W i)) ∈ T m)
    (hs : TileSizes m j A M (slotCount j xs) δ)
    (hη : 0 ≤ η) (hsmall : 10*((j : ℝ)+1)*η ≤ δ)
    (hcost : 2*((m^2+m : ℕ) : ℝ) + 3*j ≤ η*A)
    (hx : x ∈ xs) (ht : ∀ x ∈ xs, x ∈ tiledWords m T)
    (hg : ∀ x ∈ xs, ∀ L B : ℕ, A ≤ L → 2*L ≤ B → B ≤ M →
      TileGood j ν η (wordWindow L (B-L+1) x)) :
    ∃ (v : Fin M → Bool) (V : Fin (M+1) → Bool),
      DistinguishedTile T W j A M ν δ xs v ∧ DistinguishedTile T W j A M ν δ xs V ∧
      TileRefill m T v V ∧ PieceMatches j A δ xs v := by
  let k := Fintype.card (Requests j xs)
  let e : Fin k ≃ Requests j xs := (Fintype.equivFin _).symm
  choose f hf using fun i : Fin k => extra_sample hT hs hη hsmall hcost ht hg
    (e i) (xs.length+i.val) (Nat.add_lt_add_left i.isLt _)
  have hle : η ≤ δ := by
    have h : 1 ≤ 10*((j : ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact (le_mul_of_one_le_left hη h).trans hsmall
  have ht' := attach_samples hx (k := k) hs.fit ht (ν := ν) (δ := δ)
    (fun y hy L B hl hb hu b h₁ h₂ u => (hg y hy L B hl hb hu b h₁ h₂ u).trans hle)
    f (fun i => (hf i).1) (fun i => (hf i).2.1)
  have hs' : TileSizes m j A M (xs ++ List.ofFn f).length δ := by
    rw [List.length_append, List.length_ofFn]
    exact hs
  obtain ⟨v, V, hv, hV, hr⟩ := exists_distinguished_tiles hT hw hn hs' ht'
  exact ⟨v, V, ⟨hv.mem, hv.first, hv.second, original_matches hv.matches_samples⟩,
    ⟨hV.mem, hV.first, hV.second, original_matches hV.matches_samples⟩, hr,
    extra_matches hs e f (fun i => (hf i).2.2) hv.matches_samples⟩

/-- The finite step of Theorem 5.5. The original paired slots retain their
indices, so `hstep.short.matches_samples.pair` is available without any
change in the caller. Each ordered tuple of signed samples also has one
endpoint working simultaneously for all extensions of the short tile. -/
theorem eventually_finite_piece_step [IsProbabilityMeasure ν]
    (hm : 0 < m) (hd : 0 < δ) (j : ℕ)
    (hT : ∀ d, m ≤ d → d ≤ m+1 → (T d).Nonempty) (hw : W ∈ T m)
    (hs : TileSymmetric m T) (hν : SymmetricPatterns ν) :
    ∀ᶠ l : ℕ in atTop, ∀ (M : ℕ) (xs : List Word), period (l+1) ≤ (2*M)^2 →
      xs.length ≤ 2^(4*2^l) → xs ≠ [] →
      (∀ x ∈ xs, x ∈ tiledWords m T) →
      (∀ x ∈ xs, ∀ L B : ℕ, period l ^ 2 ≤ L → 2*L ≤ B → B ≤ M →
        TileGood j ν (δ/(100*(j+1))) (wordWindow L (B-L+1) x)) →
      ∃ (v : Fin M → Bool) (V : Fin (M+1) → Bool),
        FiniteTileStep T W j (period l ^ 2) M ν δ (withNegatives xs) v V ∧
        PieceMatches j (period l ^ 2) δ (withNegatives xs) v := by
  let η : ℝ := δ/(100*(j+1))
  have hη : 0 < η := by unfold η; positivity
  have hsmall : 10*((j : ℝ)+1)*η ≤ δ := by
    unfold η
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) j)]
  filter_upwards [eventually_piece_sizes hm hd hη j,
    eventually_tileSizes hm (show 0 < δ^2 by positivity) j] with l hlarge hrepair
  intro M xs hM hk hx ht hg
  obtain ⟨x, hmem⟩ := List.exists_mem_of_ne_nil xs hx
  obtain ⟨hsize, hcost⟩ := hlarge M (withNegatives xs) hM (withNegatives_count hk)
  have hsize' := (hrepair _ M (withNegatives_count hk) hM).1
  have ht' := (TileSamples.withNegatives_of_all hs hν hsize'.fit ht hg hmem).tiled
  have hg' : ∀ y ∈ withNegatives xs, ∀ L B : ℕ, period l ^ 2 ≤ L → 2*L ≤ B → B ≤ M →
      TileGood j ν η (wordWindow L (B-L+1) y) := by
    intro y hy L B hl hb hu
    rcases List.mem_append.mp hy with h | h
    · exact hg y h L B hl hb hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact (hg z hz L B hl hb hu).negate hν
  have hn := hs m le_rfl (Nat.le_succ _) W hw
  obtain ⟨v, V, hv, hV, hr, hp⟩ := piece_tiles hT hw hn hsize hη.le hsmall hcost
    (show x ∈ withNegatives xs from List.mem_append_left _ hmem) ht' hg'
  obtain ⟨hbound, hprefix⟩ := hsize'.repair_bound (p := m^2+3*m) le_rfl
  have hgrowth : m < M := by omega
  refine ⟨v, V, ⟨hv, hV, hr, hgrowth, nextTiles_symmetric hs hν _ _ _ _,
    tiledWords_nextTiles_subset (hm.trans hgrowth) hm _ _ _ _ _, ?_, hprefix⟩, hp⟩
  intro d hl hu
  rcases (show d = M ∨ d = M+1 by omega) with rfl | rfl
  · exact exists_block_rule hT hw hs hν hsize hv.mem
  · exact exists_block_rule hT hw hs hν hsize hV.mem

end StationaryWords.Shift
