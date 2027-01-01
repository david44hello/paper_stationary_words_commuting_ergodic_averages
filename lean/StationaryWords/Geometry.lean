-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.Fields

@[expose] public section
noncomputable section
namespace StationaryWords.Fields

/-! Geometry of Theorem 3.1, lines 174–205, followed by the Gram block
decomposition from the off-block moment criterion. -/

variable {k q : ℕ} {u v x y : Site k} {n m r s l : ℤ} {A B C : Sites k}

theorem layer_of_mem_corner (hx : x ∈ corner u n) : layer x = layer u + n := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact layer_vertex _ _ _

theorem complementary_piece (hd : Disjoint A B) (hd' : Disjoint A C)
    (he : A ∪ B = A ∪ C) : B = C := by
  ext t
  by_cases h : t ∈ A
  · exact iff_of_false (Finset.disjoint_left.mp hd h) (Finset.disjoint_left.mp hd' h)
  · have ht : t ∈ A ∪ B ↔ t ∈ A ∪ C := by rw [he]
    simpa [h] using ht

theorem CornerPair.mem_left (h : CornerPair q u n m (A ∪ B)) (hx : x ∈ A) :
    x ∈ corner u n ∨ x ∈ corner u m := by
  apply Finset.mem_union.mp
  rw [← h.2.2.2]
  exact Finset.mem_union_left _ hx

theorem CornerPair.layers (h : CornerPair q u n m (A ∪ B)) (hx : x ∈ A) :
    layer x = layer u + n ∨ layer x = layer u + m :=
  (h.mem_left hx).imp layer_of_mem_corner layer_of_mem_corner

theorem CornerPair.swap_parts (h : CornerPair q u n m (A ∪ B)) :
    CornerPair q u n m (B ∪ A) := by
  rw [Finset.union_comm]
  exact h

theorem CornerPair.swap_steps (h : CornerPair q u n m A) :
    CornerPair q u m n A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.trans (Finset.union_comm _ _)⟩

theorem corner_eq_of_subset (hk : 3 ≤ k) (hq : k ≤ q) (hn : Allowed q n)
    (ha : A.card = k) (hsub : A ⊆ corner u n) : A = corner u n :=
  Finset.eq_of_subset_of_card_le hsub
    (by rw [ha, corner_card u (allowed_ne_zero (hk.trans hq) hn)])

/-- A k-site part in one layer exhausts its corner. The complementary
part is then forced, with no separate cardinality assumption on B. -/
theorem partition_single_layer (hk : 3 ≤ k) (hq : k ≤ q)
    (h : CornerPair q u n m (A ∪ B)) (hd : Disjoint A B)
    (ha : A.card = k) (hl : ∀ t ∈ A, layer t = l) :
    (A = corner u n ∧ B = corner u m) ∨ (A = corner u m ∧ B = corner u n) := by
  by_cases he : l = layer u + n
  · have heq : A = corner u n := by
      apply corner_eq_of_subset hk hq h.1 ha
      intro t ht
      refine (h.mem_left ht).resolve_right (fun hm => ?_)
      apply h.2.2.1
      exact add_left_cancel (((hl t ht).trans he).symm.trans (layer_of_mem_corner hm))
    subst A
    exact Or.inl ⟨rfl, complementary_piece hd (disjoint_corners u h.2.2.1) h.2.2.2⟩
  · have heq : A = corner u m := by
      apply corner_eq_of_subset hk hq h.2.1 ha
      intro t ht
      exact (h.mem_left ht).resolve_left fun hn =>
        he ((hl t ht).symm.trans (layer_of_mem_corner hn))
    subst A
    exact Or.inr ⟨rfl, complementary_piece hd (disjoint_corners u h.2.2.1.symm)
      h.swap_steps.2.2.2⟩

theorem partition_of_isCorner (hk : 3 ≤ k) (hq : k ≤ q)
    (h : CornerPair q u n m (A ∪ B)) (hd : Disjoint A B) (hc : IsCorner q A) :
    (A = corner u n ∧ B = corner u m) ∨ (A = corner u m ∧ B = corner u n) := by
  obtain ⟨w, z, hz, rfl⟩ := hc
  exact partition_single_layer (l := layer w + z) hk hq h hd
    (corner_card w (allowed_ne_zero (hk.trans hq) hz)) (fun _ ht => layer_of_mem_corner ht)

theorem mixed_noncorner (hk : 3 ≤ k) (hq : k ≤ q)
    (h : Mixed q u n m A B) : ¬ IsCorner q A ∧ ¬ IsCorner q B := by
  obtain ⟨hp, hd, _, _, hn, hm⟩ := h
  constructor
  · intro hc
    rcases partition_of_isCorner hk hq hp hd hc with h' | h'
    · exact hn h'.1
    · exact hm h'.1
  · intro hc
    rcases partition_of_isCorner hk hq hp.swap_parts hd.symm hc with h' | h'
    · exact hm h'.2
    · exact hn h'.2

theorem allowed_not_opposite (hq : 3 ≤ q) (hn : Allowed q n) (hr : Allowed q r) :
    n ≠ -r := by
  intro h
  subst n
  have hsum := Int.ModEq.add hn hr
  rw [neg_add_cancel] at hsum
  change (0 : ℤ) % q = 2 % (q : ℤ) at hsum
  rw [Int.zero_emod, Int.emod_eq_of_lt (by norm_num) (by omega)] at hsum
  contradiction

/-- The coordinate changed by the first vertex reveals the step up to sign.
The congruence excludes reversed orientation even for negative steps. -/
theorem corner_of_two_vertices (hq : 3 ≤ q) (hn : Allowed q n) (hr : Allowed q r)
    (hxy : x ≠ y) (hxn : x ∈ corner u n) (hyn : y ∈ corner u n)
    (hxr : x ∈ corner v r) (hyr : y ∈ corner v r) : u = v ∧ n = r := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxn
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyn
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxr
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hyr
  have hij : i ≠ j := by rintro rfl; exact hxy rfl
  have hab : a ≠ b := by rintro rfl; exact hxy (ha.symm.trans hb)
  have hd : n = axis a r i - axis b r i := by
    calc
      n = vertex u n i i - vertex u n j i := by simp [vertex, axis, hij]
      _ = vertex v r a i - vertex v r b i := by rw [ha, hb]
      _ = _ := by simp only [vertex, Pi.add_apply]; abel
  by_cases hia : i = a
  · subst a
    simp [axis, hab] at hd
    subst r
    exact ⟨add_right_cancel ha.symm, rfl⟩
  · by_cases hib : i = b
    · simp [axis, hib, hab.symm] at hd
      exact (allowed_not_opposite hq hn hr hd).elim
    · simp [axis, hia, hib] at hd
      exact (allowed_ne_zero hq hn hd).elim

theorem Mixed.swap_steps (h : Mixed q u n m A B) : Mixed q u m n A B := by
  obtain ⟨hp, hd, ha, hb, hn, hm⟩ := h
  exact ⟨hp.swap_steps, hd, ha, hb, hm, hn⟩

theorem Mixed.swap_parts (h : Mixed q u n m A B) (hk : 3 ≤ k) (hq : k ≤ q) :
    Mixed q u n m B A := by
  have hnB := (mixed_noncorner hk hq h).2
  obtain ⟨hp, hd, ha, hb, _, _⟩ := h
  exact ⟨hp.swap_parts, hd.symm, hb, ha, fun he => hnB ⟨u, n, hp.1, he⟩,
    fun he => hnB ⟨u, m, hp.2.1, he⟩⟩

/-- A mixed part meets the first layer. Applying this to the reversed steps
gives an occupied site on the second layer as well. -/
theorem Mixed.meets (h : Mixed q u n m A B) (hk : 3 ≤ k) (hq : k ≤ q) :
    ∃ t ∈ A, t ∈ corner u n := by
  by_contra! hmiss
  obtain ⟨hp, _, ha, _, _, hm⟩ := h
  apply hm
  apply corner_eq_of_subset hk hq hp.2.1 ha
  exact fun t ht => (hp.mem_left ht).resolve_left (hmiss t ht)

/-- Pigeonholing only the two possible layer values gives a pair, independently
of any choice of representation of the first part. -/
theorem Mixed.same_layer_pair (h : Mixed q u n m A B) (hk : 3 ≤ k) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ layer x = layer y := by
  by_contra! hno
  have hinj : Set.InjOn layer (↑A : Set (Site k)) := by
    intro x hx y hy heq
    by_contra hne
    exact hno x hx y hy hne heq
  have hsub : A.image layer ⊆ ({layer u + n, layer u + m} : Finset ℤ) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h.1.layers hx
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, h.2.2.1] at hc
  have htwo := Finset.card_insert_le (layer u + n) ({layer u + m} : Finset ℤ)
  rw [Finset.card_singleton] at htwo
  omega

theorem CornerPair.common_step (h : CornerPair q u n m (A ∪ B))
    (hx : x ∈ A) (hy : y ∈ A) (hl : layer x = layer y) :
    ∃ z, Allowed q z ∧ x ∈ corner u z ∧ y ∈ corner u z := by
  rcases h.mem_left hx with hxn | hxm
  · refine ⟨n, h.1, hxn, (h.mem_left hy).resolve_right (fun hym => ?_)⟩
    apply h.2.2.1
    exact add_left_cancel ((layer_of_mem_corner hxn).symm.trans
      (hl.trans (layer_of_mem_corner hym)))
  · refine ⟨m, h.2.1, hxm, (h.mem_left hy).resolve_left (fun hyn => ?_)⟩
    apply h.2.2.1.symm
    exact add_left_cancel ((layer_of_mem_corner hxm).symm.trans
      (hl.trans (layer_of_mem_corner hyn)))

theorem mixed_start (hk : 3 ≤ k) (hq : k ≤ q)
    (h : Mixed q u n m A B) (h' : Mixed q v r s A C) : u = v := by
  obtain ⟨x, hx, y, hy, hxy, hl⟩ := h.same_layer_pair hk
  obtain ⟨a, ha, hxa, hya⟩ := h.1.common_step hx hy hl
  obtain ⟨b, hb, hxb, hyb⟩ := h'.1.common_step hx hy hl
  exact (corner_of_two_vertices (hk.trans hq) ha hb hxy hxa hya hxb hyb).1

theorem mixed_step (hk : 3 ≤ k) (hq : k ≤ q)
    (h : Mixed q u n m A B) (h' : Mixed q u r s A C) : n = r ∨ n = s := by
  obtain ⟨t, ht, hn⟩ := h.meets hk hq
  have hl := h'.1.layers ht
  rw [layer_of_mem_corner hn] at hl
  exact hl.imp add_left_cancel add_left_cancel

/-- A shared mixed index determines its partner, the common start and the
unordered pair of steps. This is the uniqueness clause of GramBlocks. -/
theorem mixed_unique (hk : 3 ≤ k) (hq : k ≤ q)
    (h : Mixed q u n m A B) (h' : Mixed q v r s A C) :
    B = C ∧ u = v ∧ ((n = r ∧ m = s) ∨ (n = s ∧ m = r)) := by
  have huv := mixed_start hk hq h h'
  subst v
  have steps : (n = r ∧ m = s) ∨ (n = s ∧ m = r) := by
    rcases mixed_step hk hq h h' with hnr | hns
    · refine Or.inl ⟨hnr, (mixed_step hk hq h.swap_steps h').resolve_left ?_⟩
      exact fun hmr => h.1.2.2.1 (hnr.trans hmr.symm)
    · refine Or.inr ⟨hns, (mixed_step hk hq h.swap_steps h').resolve_right ?_⟩
      exact fun hms => h.1.2.2.1 (hns.trans hms.symm)
  refine ⟨complementary_piece h.2.1 h'.2.1 ?_, rfl, steps⟩
  rw [h.1.2.2.2, h'.1.2.2.2]
  rcases steps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.union_comm _ _

theorem CornerPair.card (h : CornerPair q u n m A) (hq : 3 ≤ q) : A.card = 2 * k := by
  rw [h.2.2.2, Finset.card_union_of_disjoint (disjoint_corners u h.2.2.1),
    corner_card _ (allowed_ne_zero hq h.1), corner_card _ (allowed_ne_zero hq h.2.1), two_mul]

/-- In particular one can use the symmetric difference as E here. The size
bounds on the two indices already force disjointness and equality of sets. -/
theorem CornerPair.partition_of_subset {E : Sites k} (h : CornerPair q u n m E)
    (hq : 3 ≤ q) (ha : Index A) (hb : Index B) (hs : E ⊆ A ∪ B) :
    E = A ∪ B ∧ Disjoint A B ∧ A.card = k ∧ B.card = k := by
  have he := h.card hq
  have hle := Finset.card_le_card hs
  have hab := Finset.card_union_add_card_inter A B
  have hA := ha.2
  have hB := hb.2
  refine ⟨Finset.eq_of_subset_of_card_le hs (by omega), ?_, by omega, by omega⟩
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

/-- The entire deterministic dichotomy in the off-block argument. -/
theorem CornerPair.classify {E : Sites k} (h : CornerPair q u n m E)
    (hk : 3 ≤ k) (hq : k ≤ q) (ha : Index A) (hb : Index B) (hs : E ⊆ A ∪ B) :
    SameStart q A B ∨ Mixed q u n m A B := by
  obtain ⟨rfl, hd, hA, hB⟩ := h.partition_of_subset (hk.trans hq) ha hb hs
  by_cases hc : IsCorner q A
  · left
    rcases partition_of_isCorner hk hq h hd hc with he | he
    · exact ⟨u, n, m, h.1, h.2.1, he⟩
    · exact ⟨u, m, n, h.2.1, h.1, he⟩
  · exact Or.inr ⟨h, hd, hA, hB, fun he => hc ⟨u, n, h.1, he⟩,
      fun he => hc ⟨u, m, h.2.1, he⟩⟩

theorem sameStart_corners_iff (hk : 3 ≤ k) (hq : k ≤ q) (hn : Allowed q n)
    (hm : Allowed q m) : SameStart q (corner u n) (corner v m) ↔ u = v := by
  constructor
  · rintro ⟨w, _, _, _, _, he, hf⟩
    have hu := (corner_unique hk (allowed_ne_zero (hk.trans hq) hn) he).1
    have hv := (corner_unique hk (allowed_ne_zero (hk.trans hq) hm) hf).1
    exact hu.trans hv.symm
  · rintro rfl
    exact ⟨u, n, m, hn, hm, rfl, rfl⟩

/-! The doubled exceptional set in the gap argument. -/

theorem not_allowed_double (hq : 3 ≤ q) (hn : Allowed q n) : ¬ Allowed q (2 * n) := by
  intro hd
  rw [two_mul] at hd
  have h := Int.ModEq.trans (Int.ModEq.symm hd) (Int.ModEq.add hn hn)
  change (1 : ℤ) % q = 2 % (q : ℤ) at h
  rw [Int.emod_eq_of_lt (by norm_num) (by omega),
    Int.emod_eq_of_lt (by norm_num) (by omega)] at h
  contradiction

theorem double_injective (k : ℕ) : Function.Injective (fun t : Site k => t + t) := by
  intro a b h
  ext i
  have hi := congrFun h i
  simp only [Pi.add_apply] at hi
  omega

theorem double_corner (u : Site k) (n : ℤ) :
    (corner u n).image (fun t => t + t) = corner (u + u) (2 * n) := by
  rw [corner, corner, Finset.image_image]
  apply Finset.image_congr
  intro i _
  ext j
  by_cases h : j = i <;> simp [vertex, axis, h]
  ring

/-- Doubling preserves the cardinality but cannot produce any exceptional
pair, even if its putative start differs from the original start. -/
theorem doubled_union_geometry (hk : 3 ≤ k) (hq : k ≤ q) (h : CornerPair q u n m A) :
    (A.image fun t => t + t).card = 2 * k ∧
      ¬ ∃ v r s, CornerPair q v r s (A.image fun t => t + t) := by
  refine ⟨by rw [Finset.card_image_of_injective _ (double_injective k), h.card (hk.trans hq)], ?_⟩
  rintro ⟨v, r, s, hp⟩
  rw [h.2.2.2, Finset.image_union, double_corner, double_corner] at hp
  have hn := allowed_ne_zero (hk.trans hq) h.1
  have hn' : 2 * n ≠ 0 := by omega
  have hne := h.2.2.1
  have hd : Disjoint (corner (u + u) (2 * n)) (corner (u + u) (2 * m)) :=
    disjoint_corners _ (by omega)
  apply not_allowed_double (hk.trans hq) h.1
  rcases partition_single_layer (l := layer (u + u) + 2 * n) hk hq hp hd (corner_card _ hn')
      (fun _ ht => layer_of_mem_corner ht) with he | he
  · rw [(corner_unique hk hn' he.1).2]
    exact hp.1
  · rw [(corner_unique hk hn' he.1).2]
    exact hp.2.1

/-! Gram block assembly. The sparse moment criterion is the only input
besides the hypotheses of Theorem 3.1. -/

theorem Allowed.index (hn : Allowed q n) (hk : 3 ≤ k) (hq : k ≤ q) (u : Site k) :
    Index (corner u n) := by
  rw [Index, ← Finset.card_pos, corner_card u (allowed_ne_zero (hk.trans hq) hn)]
  omega

/-- Both partitions of the same union give the same product, pointwise. -/
theorem Mixed.product_eq (h : Mixed q u n m A B) (y : Field k) :
    X A y * X B y = X (corner u n) y * X (corner u m) y := by
  unfold X
  rw [← Finset.prod_union h.2.1, h.1.2.2.2, Finset.prod_union (disjoint_corners u h.1.2.2.1)]

theorem Mixed.gram_eq {μ : Law k} (h : Mixed q u n m A B) (hst : Stationary μ) (hq : 3 ≤ q) :
    gram μ A B = gamma μ n m := by
  rw [← gram_same_start hst u (allowed_ne_zero hq h.1.1) (allowed_ne_zero hq h.1.2.1)]
  unfold gram
  simp_rw [h.product_eq]

/-- Apply with the partially applied sparse-moment lemma `gram_sparse hm hf`.
This construction keeps the geometric classification independent of the size
of the entries, including when a legal pair has correlation zero. -/
theorem gramBlocks_of_sparse {μ : Law k} (hk : 3 ≤ k) (hq : k ≤ q) (hm : MomentField q μ)
    (hsparse : ∀ {A B : Sites k}, Index A → Index B → A ≠ B → gram μ A B ≠ 0 →
      SameStart q A B ∨ ∃ u n m, Mixed q u n m A B) : GramBlocks q μ := by
  have hq3 := hk.trans hq
  have : MeasureTheory.IsProbabilityMeasure μ := hm.1.1
  refine ⟨fun _ _ _ _ hn _ => corner_unique hk (allowed_ne_zero hq3 hn), ?_, ?_,
    fun A _ => gram_diag A, ?_⟩
  · intro u v n m hn hM
    split_ifs with huv
    · subst v
      exact gram_same_start hm.1 u (allowed_ne_zero hq3 hn) (allowed_ne_zero hq3 hM)
    by_contra hne
    have hdiff : corner u n ≠ corner v m :=
      fun he => huv (corner_unique hk (allowed_ne_zero hq3 hn) he).1
    rcases hsparse (hn.index hk hq u) (hM.index hk hq v) hdiff hne with hs | ⟨w, r, s, h⟩
    · exact huv ((sameStart_corners_iff hk hq hn hM).mp hs)
    · exact (mixed_noncorner hk hq h).1 ⟨u, n, hn, rfl⟩
  · intro u n m A B h
    obtain ⟨ha, hb⟩ := mixed_noncorner hk hq h
    exact ⟨ha, hb, h.gram_eq hm.1 hq3, (h.swap_parts hk hq).gram_eq hm.1 hq3,
      fun _ _ _ _ h' => mixed_unique hk hq h h'⟩
  · intro A B ha hb hne hsame hmix
    by_contra hnz
    exact hmix ((hsparse ha hb hne hnz).resolve_left hsame)

end StationaryWords.Fields
