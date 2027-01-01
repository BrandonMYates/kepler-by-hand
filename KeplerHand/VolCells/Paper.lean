module

public import KeplerHand.VolCells.Defs

/-! Chapter 23 (Volume.tex), Section 1, "Cutting the union": the statements printed there about a
set `T` of sites on a sphere of radius less than `√2`, stated as in the text. At the end: the
identities for `k₁`, `k₂` printed in "The two local signs". -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

/-! ### Vectors with pairwise negative inner products -/

/-- "Two positive combinations with nonempty disjoint supports therefore cannot be equal."
Only the inner products between the two supports matter. -/
theorem pos_combinations_ne {ι : Type*} (P N : Finset ι) (x : ι → V3) (a b : ι → ℝ)
    (ha : ∀ i ∈ P, 0 < a i) (hb : ∀ i ∈ N, 0 < b i) (hP : P.Nonempty) (hN : N.Nonempty)
    (h : ∀ i ∈ P, ∀ j ∈ N, inner ℝ (x i) (x j) < 0) :
    ∑ i ∈ P, a i • x i ≠ ∑ j ∈ N, b j • x j := by
  intro e
  have h1 : inner ℝ (∑ i ∈ P, a i • x i) (∑ j ∈ N, b j • x j) < 0 := by
    rw [sum_inner]
    refine Finset.sum_neg (fun i hi => ?_) hP
    rw [inner_sum]
    refine Finset.sum_neg (fun j hj => ?_) hN
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (ha i hi) (mul_neg_of_pos_of_neg (hb j hj) (h i hi j hj))
  rw [e] at h1
  exact absurd h1 (not_lt.2 real_inner_self_nonneg)

lemma one_sign {ι : Type*} (s : Finset ι) (x : ι → V3) (w : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (x i) (x j) < 0) (h0 : ∑ i ∈ s, w i • x i = 0) :
    (∀ i ∈ s, 0 ≤ w i) ∨ (∀ i ∈ s, w i ≤ 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨i, hi, hi'⟩, j, hj, hj'⟩ := hc
  refine pos_combinations_ne (s.filter (0 < w ·)) (s.filter (¬ 0 < w ·)|>.filter (w · < 0)) x w
    (fun i => - w i) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i hi => neg_pos.2 (Finset.mem_filter.1 hi).2) ⟨j, by simp [hj, hj']⟩
    ⟨i, by simp [hi, hi', hi'.le]⟩ (fun i hi j hj => ?_) ?_
  · simp only [Finset.mem_filter] at hi hj
    refine h i hi.1 j hj.1.1 ?_
    rintro rfl
    linarith [hi.2, hj.2]
  · have h1 := Finset.sum_filter_add_sum_filter_not s (0 < w ·) (fun i => w i • x i)
    have h2 : ∑ i ∈ (s.filter (¬ 0 < w ·)).filter (w · < 0), (- w i) • x i =
        - ∑ i ∈ s.filter (¬ 0 < w ·), w i • x i := by
      rw [← Finset.sum_neg_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := (Finset.mem_filter.1 hi).2
      split_ifs with h3
      · rw [neg_smul]
      · have : w i = 0 := by linarith
        simp [this]
    rw [h2, eq_neg_iff_add_eq_zero, h1, h0]

lemma no_zero {ι : Type*} (s : Finset ι) (x : ι → V3) (w : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (x i) (x j) < 0) (h0 : ∑ i ∈ s, w i • x i = 0)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∃ i ∈ s, 0 < w i) : ∀ i ∈ s, 0 < w i := by
  intro i hi
  refine lt_of_le_of_ne (hw i hi) fun hz => ?_
  obtain ⟨j, hj, hj'⟩ := h1
  have e : ∑ k ∈ s, w k * inner ℝ (x i) (x k) = 0 := by
    have := congrArg (fun y => inner ℝ (x i) y) h0
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using this
  have hle : ∀ k ∈ s, w k * inner ℝ (x i) (x k) ≤ 0 := fun k hk => by
    by_cases hik : i = k
    · subst hik; rw [← hz, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hw k hk) (h i hi k hk hik).le
  have hji : i ≠ j := by rintro rfl; linarith
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 e j hj
  have := mul_neg_of_pos_of_neg hj' (h i hi j hj hji)
  linarith

/-! ### Sites on a sphere of radius less than `√2` -/

/-- `c` is the circumcenter of `T` in its affine span and `r` the circumradius. -/
structure Circ (T : Finset V3) (c : V3) (r : ℝ) : Prop where
  mem : c ∈ affineSpan ℝ (T : Set V3)
  dist : ∀ v ∈ T, dist v c = r

variable {S T : Finset V3} {c : V3} {r : ℝ}

lemma inner_centered (v w c : V3) :
    inner ℝ (v - c) (w - c) = (dist v c ^ 2 + dist w c ^ 2 - dist v w ^ 2) / 2 := by
  have h := norm_sub_sq_real (v - c) (w - c)
  rw [sub_sub_sub_cancel_right] at h
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]; linarith

lemma sq_lt_two (h0 : 0 ≤ r) (h : r < √2) : r ^ 2 < 2 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

/-- "Distinct centered vectors have inner product at most `r² - 2 < 0`." -/
theorem inner_centered_le (hS : Separated (S : Set V3)) (hT : T ⊆ S)
    (hc : ∀ v ∈ T, dist v c = r) (hr : r < √2) {v w : V3} (hv : v ∈ T) (hw : w ∈ T) (hvw : v ≠ w) :
    inner ℝ (v - c) (w - c) ≤ r ^ 2 - 2 ∧ r ^ 2 - 2 < 0 := by
  have h2 := hS (hT hv) (hT hw) hvw
  have h0 : 0 ≤ r := by rw [← hc v hv]; exact dist_nonneg
  refine ⟨?_, by linarith [sq_lt_two h0 hr]⟩
  rw [inner_centered, hc v hv, hc w hw]
  nlinarith

/-- "This proves affine independence." -/
theorem affineIndependent_of_small (hS : Separated (S : Set V3)) (hT : T ⊆ S)
    (hc : ∀ v ∈ T, dist v c = r) (hr : r < √2) :
    AffineIndependent ℝ (fun v : T => (v : V3)) := by
  rw [affineIndependent_iff]
  intro s w h0 h1
  have h2 : ∑ i ∈ s, w i • ((i : V3) - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h0, h1, zero_smul, sub_zero]
  have hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ ((i : V3) - c) ((j : V3) - c) < 0 :=
    fun i _ j _ hij => by
      have := inner_centered_le hS hT hc hr i.2 j.2 (fun h => hij (Subtype.ext h))
      linarith [this.1, this.2]
  rcases one_sign s _ w hn h2 with h | h
  · exact (Finset.sum_eq_zero_iff_of_nonneg h).1 h0
  · exact (Finset.sum_eq_zero_iff_of_nonpos h).1 h0

/-- A point of the affine span as a combination of the sites. -/
lemma exists_weights (h : c ∈ affineSpan ℝ (T : Set V3)) :
    ∃ l : V3 → ℝ, ∑ v ∈ T, l v = 1 ∧ ∑ v ∈ T, l v • v = c := by
  have h' : c ∈ affineSpan ℝ (Set.range (fun v : T => (v : V3))) := by
    simpa using h
  obtain ⟨w, hw, e⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype h'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at e
  refine ⟨fun v => if hv : v ∈ T then w ⟨v, hv⟩ else 0, ?_, ?_⟩
  · rw [← Finset.sum_coe_sort, ← hw]
    exact Finset.sum_congr rfl fun i _ => by simp
  · rw [← Finset.sum_coe_sort, e]
    exact Finset.sum_congr rfl fun i _ => by simp

/-- "… and excludes negative barycentric coordinates of `c`. Taking the dot product with an
omitted vector excludes zero coordinates." All barycentric coordinates of `c` are positive. -/
theorem weights_pos (hS : Separated (S : Set V3)) (hT : T ⊆ S)
    (hc : ∀ v ∈ T, dist v c = r) (hr : r < √2) (l : V3 → ℝ) (h1 : ∑ v ∈ T, l v = 1)
    (h2 : ∑ v ∈ T, l v • v = c) : ∀ v ∈ T, 0 < l v := by
  have h3 : ∑ v ∈ T, l v • (v - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, h2, one_smul, sub_self]
  have hn : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → inner ℝ (i - c) (j - c) < 0 := fun i hi j hj hij => by
    have := inner_centered_le hS hT hc hr hi hj hij
    linarith [this.1, this.2]
  have hex : ∃ i ∈ T, 0 < l i := by
    by_contra hcon
    push Not at hcon
    linarith [Finset.sum_nonpos hcon]
  rcases one_sign T (fun v => v - c) l hn h3 with h | h
  · exact no_zero T (fun v => v - c) l hn h3 h hex
  · obtain ⟨i, hi, hi'⟩ := hex
    linarith [h i hi]

/-- `c` is a combination of `T` with all weights strictly positive and sum one. -/
theorem exists_pos_weights (hS : Separated (S : Set V3)) (hT : T ⊆ S) (hc : Circ T c r)
    (hr : r < √2) : ∃ l : V3 → ℝ, (∀ v ∈ T, 0 < l v) ∧ ∑ v ∈ T, l v = 1 ∧ ∑ v ∈ T, l v • v = c := by
  obtain ⟨l, h1, h2⟩ := exists_weights hc.mem
  exact ⟨l, weights_pos hS hT hc.dist hr l h1 h2, h1, h2⟩

/-- "`|w-c|² = ∑ λ_v |w-v|² - r²`", for barycentric coordinates `λ` of `c` and any point `w`. -/
theorem face_dist_sq_center (hc : ∀ v ∈ T, dist v c = r) (l : V3 → ℝ) (h1 : ∑ v ∈ T, l v = 1)
    (h2 : ∑ v ∈ T, l v • v = c) (w : V3) :
    dist w c ^ 2 = ∑ v ∈ T, l v * dist w v ^ 2 - r ^ 2 := by
  have h3 : ∑ v ∈ T, l v • (v - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, h2, one_smul, sub_self]
  have h4 : ∑ v ∈ T, l v * inner ℝ (w - c) (v - c) = 0 := by
    have := congrArg (fun y => inner ℝ (w - c) y) h3
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using this
  have h5 : ∑ v ∈ T, l v * dist w v ^ 2 =
      ∑ v ∈ T, (l v * (dist w c ^ 2 + r ^ 2) - 2 * (l v * inner ℝ (w - c) (v - c))) :=
    Finset.sum_congr rfl fun v hv => by rw [inner_centered, hc v hv]; ring
  rw [h5, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1, h4]; ring

/-- "With these positive weights `λ_v`, `|w-c|² = ∑ λ_v|w-v|² - r² ≥ 4 - r² > 2` for
`w ∈ S \ T`." -/
theorem far_site (hS : Separated (S : Set V3)) (hT : T ⊆ S) (hc : Circ T c r) (h0 : 0 ≤ r)
    (hr : r < √2) : ∃ l : V3 → ℝ, (∀ v ∈ T, 0 < l v) ∧ ∑ v ∈ T, l v = 1 ∧
      ∑ v ∈ T, l v • v = c ∧ ∀ w ∈ S \ T, dist w c ^ 2 = ∑ v ∈ T, l v * dist w v ^ 2 - r ^ 2 ∧
        4 - r ^ 2 ≤ dist w c ^ 2 ∧ 2 < 4 - r ^ 2 := by
  obtain ⟨l, hl, h1, h2⟩ := exists_pos_weights hS hT hc hr
  refine ⟨l, hl, h1, h2, fun w hw => ?_⟩
  obtain ⟨hw, hwT⟩ := Finset.mem_sdiff.1 hw
  have e := face_dist_sq_center hc.dist l h1 h2 w
  refine ⟨e, ?_, by linarith [sq_lt_two h0 hr]⟩
  have : ∑ v ∈ T, l v * 4 ≤ ∑ v ∈ T, l v * dist w v ^ 2 := by
    refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hl v hv).le
    have := hS hw (hT hv) (by rintro rfl; exact hwT hv)
    nlinarith
  rw [← Finset.sum_mul, h1] at this
  linarith

/-! ### Sets on the cutoff sphere -/

lemma perp_iff (u : V3) : u ∈ (vectorSpan ℝ (T : Set V3))ᗮ ↔
    ∀ v ∈ T, ∀ v' ∈ T, inner ℝ u (v - v') = 0 := by
  constructor
  · intro h v hv v' hv'
    exact (Submodule.mem_orthogonal' _ _).1 h _ (vsub_mem_vectorSpan ℝ hv hv')
  · intro h
    have : vectorSpan ℝ (T : Set V3) ≤ (Submodule.span ℝ {u})ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h a ha b hb)
    rw [Submodule.mem_orthogonal']
    intro y hy
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (this hy)

/-- "Any set on the cutoff sphere projects to a sphere in its affine span." Here for any sphere:
centre `o`, radius `R`. -/
theorem project_sphere (hne : T.Nonempty) {o : V3} {R : ℝ} (ho : ∀ v ∈ T, dist v o = R) :
    ∃ c r, 0 ≤ r ∧ Circ T c r ∧ r ^ 2 + dist o c ^ 2 = R ^ 2 ∧
      o - c ∈ (vectorSpan ℝ (T : Set V3))ᗮ := by
  obtain ⟨v₀, h₀⟩ := hne
  have : Nonempty (affineSpan ℝ (T : Set V3)) := ⟨⟨v₀, subset_affineSpan ℝ _ h₀⟩⟩
  set c := (EuclideanGeometry.orthogonalProjection (affineSpan ℝ (T : Set V3)) o : V3) with hcdef
  have hp : ∀ v ∈ T, dist v c ^ 2 + dist o c ^ 2 = R ^ 2 := fun v hv => by
    have := EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
      (s := affineSpan ℝ (T : Set V3)) o (subset_affineSpan ℝ _ hv)
    rw [ho v hv] at this
    rw [← hcdef] at this
    nlinarith
  have hd : ∀ v ∈ T, dist v c = dist v₀ c := fun v hv => by
    have := (hp v hv).trans (hp v₀ h₀).symm
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by linarith)
  refine ⟨c, dist v₀ c, dist_nonneg, ⟨EuclideanGeometry.orthogonalProjection_mem o, hd⟩, hp v₀ h₀, ?_⟩
  rw [perp_iff]
  intro v hv v' hv'
  have a := inner_centered v o c
  have b := inner_centered v' o c
  rw [ho v hv, hd v hv] at a
  rw [ho v' hv', hd v' hv'] at b
  have : v - v' = (v - c) - (v' - c) := by abel
  rw [this, inner_sub_right, real_inner_comm, real_inner_comm (v' - c), a, b, sub_self]

/-- "A maximal independent subset determines this sphere, so its radius is strictly smaller than
`√2`." -/
theorem cutoff_radius_lt (hG : Generic S) (hT : T ⊆ S) (hne : T.Nonempty) {y : V3}
    (hy : ∀ v ∈ T, dist v y = √2) : ∃ c r, 0 ≤ r ∧ r < √2 ∧ Circ T c r ∧
      y - c ∈ (vectorSpan ℝ (T : Set V3))ᗮ ∧ r ^ 2 + dist y c ^ 2 = 2 := by
  obtain ⟨c, r, h0, hc, e, hp⟩ := project_sphere hne hy
  rw [Real.sq_sqrt (by norm_num)] at e
  have hle : r ≤ √2 := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist y c)])
  refine ⟨c, r, h0, lt_of_le_of_ne hle fun h => ?_, hc, hp, e⟩
  obtain ⟨t, ht, hs, hi⟩ := exists_affineIndependent ℝ V3 (T : Set V3)
  obtain ⟨T₀, rfl⟩ : ∃ T₀ : Finset V3, (T₀ : Set V3) = t :=
    ⟨(T.finite_toSet.subset ht).toFinset, by simp⟩
  have ht' : T₀ ⊆ T := by exact_mod_cast ht
  have hne' : T₀.Nonempty := by
    rcases T₀.eq_empty_or_nonempty with rfl | h'
    · have := hc.mem
      rw [← hs, Finset.coe_empty, AffineSubspace.span_empty] at this
      exact absurd this (AffineSubspace.notMem_bot ℝ V3 c)
    · exact h'
  exact hG T₀ (ht'.trans hT) hne' hi c (by rw [hs]; exact hc.mem)
    (fun v hv => (hc.dist v (ht' hv)).trans h)

/-- "In particular a tie on the cutoff sphere has at most three sites, since four independent sites
span space." The point `y` may be any point; the text needs it only outside every open ball. -/
theorem cutoff_card_le (hS : Separated (S : Set V3)) (hG : Generic S) (hT : T ⊆ S) {y : V3}
    (hy : ∀ v ∈ T, dist v y = √2) : T.card ≤ 3 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨c, r, h0, hr, hc, hp, e⟩ := cutoff_radius_lt hG hT hne hy
  have hi := affineIndependent_of_small hS hT hc.dist hr
  by_contra hcard
  have hcard' : Fintype.card T = (T.card - 1) + 1 := by simp; omega
  have hf := hi.finrank_vectorSpan hcard'
  have hrange : Set.range (fun v : T => (v : V3)) = (T : Set V3) := by simp
  rw [hrange] at hf
  have hle := Submodule.finrank_le (vectorSpan ℝ (T : Set V3))
  have h3 : Module.finrank ℝ V3 = 3 := by simp
  have htop : vectorSpan ℝ (T : Set V3) = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hp
  rw [hp, dist_self] at e
  linarith [sq_lt_two h0 hr]

/-- The same with the hypothesis as in the text: `y` is a point of space in no open ball, and `T`
is the set of all sites at distance `√2`. -/
theorem cutoff_tie_le (hS : Separated (S : Set V3)) (hG : Generic S) {y : V3}
    (_hy : y ∉ ballU S) : (S.filter fun v => dist v y = √2).card ≤ 3 :=
  cutoff_card_le hS hG (Finset.filter_subset _ _) fun _ hv => (Finset.mem_filter.1 hv).2

/-! ### Dilations -/

/-- A finite set has at most one circumcenter in its affine span. -/
lemma circ_unique {c' : V3} {r' : ℝ} (h : Circ T c r) (h' : Circ T c' r') : c = c' := by
  have h1 : c - c' ∈ (vectorSpan ℝ (T : Set V3))ᗮ := by
    rw [perp_iff]
    intro v hv v' hv'
    have a := inner_centered c v c'
    have b := inner_centered c v' c'
    rw [dist_comm c v, h.dist v hv, h'.dist v hv] at a
    rw [dist_comm c v', h.dist v' hv', h'.dist v' hv'] at b
    have : v - v' = (v - c') - (v' - c') := by abel
    rw [this, inner_sub_right, a, b, sub_self]
  have h2 : c - c' ∈ vectorSpan ℝ (T : Set V3) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction h.mem h'.mem
  have := (Submodule.mem_orthogonal' _ _).1 h1 _ h2
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

lemma smul_affineSpan (t : ℝ) (h : c ∈ affineSpan ℝ ((T.image (t • ·) : Finset V3) : Set V3)) :
    ∃ c₀ ∈ affineSpan ℝ (T : Set V3), c = t • c₀ := by
  have e : ((T.image (t • ·) : Finset V3) : Set V3) =
      (t • LinearMap.id (R := ℝ) (M := V3)).toAffineMap '' (T : Set V3) := by
    ext x; simp
  rw [e, ← AffineSubspace.map_span] at h
  obtain ⟨c₀, h0, h1⟩ := h
  exact ⟨c₀, h0, by simpa using h1.symm⟩

/-- "We may dilate `S` … so that no affinely independent subset has circumradius `√2`. Only
finitely many factors are excluded." -/
theorem finite_bad_dilations (S : Finset V3) : {t : ℝ | ¬ Generic (S.image (t • ·))}.Finite := by
  have hfin : ∀ T : Finset V3, {t : ℝ | T.Nonempty ∧ ∃ c r, Circ T c r ∧ |t| * r = √2}.Finite := by
    intro T
    by_cases h : ∃ t₁ : ℝ, T.Nonempty ∧ ∃ c r, Circ T c r ∧ |t₁| * r = √2
    · obtain ⟨t₁, hne, c₁, r₁, h1, h2⟩ := h
      refine (Set.toFinite {t₁, -t₁}).subset ?_
      rintro t ⟨-, c, r, h3, h4⟩
      obtain ⟨v, hv⟩ := hne
      have hr : r = r₁ := by rw [← h3.dist v hv, ← h1.dist v hv, circ_unique h3 h1]
      subst hr
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [mul_zero] at h4
        exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne h4
      have := mul_right_cancel₀ hr0 (h4.trans h2.symm)
      simpa using abs_eq_abs.1 this
    · exact Set.finite_empty.subset fun t ht => (h ⟨t, ht⟩).elim
  refine (S.powerset.finite_toSet.biUnion (t := fun T => {t : ℝ | T.Nonempty ∧ ∃ c r,
    Circ T c r ∧ |t| * r = √2}) fun T _ => hfin T).subset ?_
  intro t ht
  change ¬ Generic _ at ht
  unfold Generic at ht
  push Not at ht
  obtain ⟨T, hT, hne, -, c, hc, hd⟩ := ht
  obtain ⟨T₀, hT₀, rfl⟩ := Finset.subset_image_iff.1 hT
  obtain ⟨c₀, hc₀, rfl⟩ := smul_affineSpan t hc
  have hne₀ : T₀.Nonempty := Finset.image_nonempty.1 hne
  have hd₀ : ∀ v ∈ T₀, |t| * dist v c₀ = √2 := fun v hv => by
    rw [← hd (t • v) (Finset.mem_image_of_mem _ hv), dist_smul₀, Real.norm_eq_abs]
  have ht0 : |t| ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := hne₀
    have := hd₀ v hv
    rw [h, zero_mul] at this
    exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne this
  obtain ⟨v₀, hv₀⟩ := hne₀
  simp only [Set.mem_iUnion]
  exact ⟨T₀, by simpa using hT₀, ⟨v₀, hv₀⟩, c₀, dist v₀ c₀,
    ⟨hc₀, fun v hv => mul_left_cancel₀ ht0 ((hd₀ v hv).trans (hd₀ v₀ hv₀).symm)⟩, hd₀ v₀ hv₀⟩

/-- "by factors tending down to one": there are admissible factors in `(1, 1+ε)`. -/
theorem exists_good_dilation (S : Finset V3) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 1 < t ∧ t < 1 + ε ∧ Generic (S.image (t • ·)) := by
  obtain ⟨t, ht, ht'⟩ := (Set.Ioo_infinite (show (1 : ℝ) < 1 + ε by linarith)).exists_notMem_finite
    (finite_bad_dilations S)
  exact ⟨t, ht.1, ht.2, by simpa using ht'⟩

/-! ### The Voronoi face of `T` -/

/-- The face in `U` where the sites of `T` are all nearest. -/
def voronoiFace (S T : Finset V3) : Set V3 := {z | z ∈ ballU S ∧ ∀ v ∈ T, ∀ w ∈ S, dist z v ≤ dist z w}

lemma inner_perp (hc : Circ T c r) {u : V3} (hu : u ∈ (vectorSpan ℝ (T : Set V3))ᗮ) {v : V3}
    (hv : v ∈ T) : inner ℝ u (v - c) = 0 := by
  refine (Submodule.mem_orthogonal' _ _).1 hu _ ?_
  rw [← direction_affineSpan]
  exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hv) hc.mem

lemma dist_sq_add (u w : V3) :
    dist (c + u) w ^ 2 = ‖u‖ ^ 2 + dist w c ^ 2 - 2 * inner ℝ u (w - c) := by
  rw [dist_eq_norm, show c + u - w = u - (w - c) by abel, norm_sub_sq_real, dist_eq_norm]; ring

lemma dist_sq_perp (hc : Circ T c r) {u : V3} (hu : u ∈ (vectorSpan ℝ (T : Set V3))ᗮ) {v : V3}
    (hv : v ∈ T) : dist (c + u) v ^ 2 = ‖u‖ ^ 2 + r ^ 2 := by
  rw [dist_sq_add, inner_perp hc hu hv, hc.dist v hv]; ring

/-- "The closed face in `U` where the sites of `T` are all nearest is a ball of radius `√(2-r²)`
about `c` in the perpendicular plane, cut by half-spaces": it is the set of points `c + u` with
`u` perpendicular to the span of `T`, `|u|² < 2 - r²`, and `|c+u-w| ≥ |c+u-v|` for `w ∈ S \ T`,
`v ∈ T`. -/
theorem voronoi_face_eq (hT : T ⊆ S) (hne : T.Nonempty) (hc : Circ T c r) :
    voronoiFace S T = {z | ∃ u ∈ (vectorSpan ℝ (T : Set V3))ᗮ, z = c + u ∧ ‖u‖ ^ 2 < 2 - r ^ 2 ∧
      ∀ w ∈ S \ T, ∀ v ∈ T, dist (c + u) v ≤ dist (c + u) w} := by
  obtain ⟨v₀, h₀⟩ := hne
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    have hu : z - c ∈ (vectorSpan ℝ (T : Set V3))ᗮ := by
      rw [perp_iff]
      intro v hv v' hv'
      have e := le_antisymm (hn v hv v' (hT hv')) (hn v' hv' v (hT hv))
      have a := inner_centered z v c
      have b := inner_centered z v' c
      have : v - v' = (v - c) - (v' - c) := by abel
      rw [this, inner_sub_right, a, b, hc.dist v hv, hc.dist v' hv', e, sub_self]
    have hzc : c + (z - c) = z := by abel
    refine ⟨z - c, hu, hzc.symm, ?_, fun w hw v hv => ?_⟩
    · simp only [ballU, Set.mem_iUnion, Metric.mem_ball] at hz
      obtain ⟨w, hw, hzw⟩ := hz
      have h1 := (hn v₀ h₀ w hw).trans_lt hzw
      have h3 := dist_sq_perp hc hu h₀
      rw [hzc] at h3
      have := sq_lt_two dist_nonneg h1
      linarith
    · rw [hzc]; exact hn v hv w (Finset.mem_sdiff.1 hw).1
  · rintro ⟨u, hu, rfl, h1, h3⟩
    refine ⟨?_, fun v hv w hw => ?_⟩
    · simp only [ballU, Set.mem_iUnion, Metric.mem_ball]
      refine ⟨v₀, hT h₀, Real.lt_sqrt_of_sq_lt ?_⟩
      rw [dist_sq_perp hc hu h₀]; linarith
    · by_cases hwT : w ∈ T
      · refine le_of_eq ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_)
        rw [dist_sq_perp hc hu hv, dist_sq_perp hc hu hwT]
      · exact h3 w (Finset.mem_sdiff.2 ⟨hw, hwT⟩) v hv

/-- The conditions `|c+u-w| ≥ |c+u-v|` are half-spaces for `u`. -/
theorem face_halfspace (hc : Circ T c r) {u v w : V3} (hu : u ∈ (vectorSpan ℝ (T : Set V3))ᗮ)
    (hv : v ∈ T) : dist (c + u) v ≤ dist (c + u) w ↔
      2 * inner ℝ u (w - c) ≤ dist w c ^ 2 - r ^ 2 := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_perp hc hu hv, dist_sq_add]
  constructor <;> intro h <;> linarith

/-- "the perpendicular `(4-#T)`-plane" -/
theorem perp_dim (hS : Separated (S : Set V3)) (hT : T ⊆ S) (hne : T.Nonempty)
    (hc : Circ T c r) (hr : r < √2) :
    Module.finrank ℝ (vectorSpan ℝ (T : Set V3))ᗮ + T.card = 4 := by
  have hi := affineIndependent_of_small hS hT hc.dist hr
  have hpos := hne.card_pos
  have hf := hi.finrank_vectorSpan (n := T.card - 1) (by simp; omega)
  have hrange : Set.range (fun v : T => (v : V3)) = (T : Set V3) := by simp
  rw [hrange] at hf
  have h := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ (T : Set V3))
  have h3 : Module.finrank ℝ V3 = 3 := by simp
  omega

/-- "retaining `c` in its relative interior": all points `c + u` with `u` in the perpendicular
plane and `|u| < (√2 - r)/2` lie in the face. -/
theorem center_relInterior (hS : Separated (S : Set V3)) (hT : T ⊆ S) (hne : T.Nonempty)
    (hc : Circ T c r) (hr : r < √2) :
    ∃ ε > 0, ∀ u ∈ (vectorSpan ℝ (T : Set V3))ᗮ, ‖u‖ < ε → c + u ∈ voronoiFace S T := by
  have h0 : 0 ≤ r := by
    obtain ⟨v, hv⟩ := hne
    rw [← hc.dist v hv]; exact dist_nonneg
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨(√2 - r) / 2, by linarith, fun u hu hn => ?_⟩
  rw [voronoi_face_eq hT hne hc]
  refine ⟨u, hu, rfl, ?_, fun w hw v hv => ?_⟩
  · have := norm_nonneg u
    nlinarith
  · obtain ⟨l, -, -, -, h⟩ := far_site hS hT hc h0 hr
    obtain ⟨-, h4, h5⟩ := h w hw
    have hρ : √2 ≤ dist w c := Real.sqrt_le_iff.2 ⟨dist_nonneg, by linarith⟩
    have hcu : dist (c + u) c = ‖u‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    have a : dist (c + u) v ≤ r + ‖u‖ := by
      have := dist_triangle (c + u) c v
      rw [dist_comm c v, hc.dist v hv, hcu] at this
      linarith
    have b : dist w c ≤ dist (c + u) w + ‖u‖ := by
      have := dist_triangle w (c + u) c
      rw [dist_comm w (c + u), hcu] at this
      linarith
    linarith

/-! ### "The two local signs": the constants -/

/-- `σ = 3 arccos(1/3) - π` and `τ = 4π - 20σ`; `τ > 0`, so `k₁`, `k₂` are true quotients. -/
theorem tau_pos : 0 < 4 * Real.pi - 20 * (3 * Real.arccos (1 / 3) - Real.pi) := by
  have h : Real.arccos (1 / 3) < 2 * (Real.pi / 5) := by
    have hpi := Real.pi_pos
    rw [← Real.arccos_cos (x := 2 * (Real.pi / 5)) (by positivity) (by linarith)]
    refine Real.arccos_lt_arccos (Real.neg_one_le_cos _) ?_ (by norm_num)
    rw [Real.cos_two_mul, Real.cos_pi_div_five]
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h0 := Real.sqrt_nonneg 5
    nlinarith
  linarith

/-- "Now `2πk₁ - 12πk₂ = 4√2`." -/
theorem k_identity : 2 * Real.pi * k₁ - 12 * Real.pi * k₂ = 4 * √2 := by
  have h := tau_pos.ne'
  have hp := Real.pi_pos.ne'
  unfold k₁ k₂
  generalize Real.arccos (1 / 3) = α at *
  obtain ⟨t, ht⟩ : ∃ t, 4 * Real.pi - 20 * (3 * α - Real.pi) = t := ⟨_, rfl⟩
  obtain rfl : α = (24 * Real.pi - t) / 60 := by linarith
  simp only [ht] at h ⊢
  field_simp
  ring

/-- "This choice makes the regular tetrahedron … of side `2` have score zero": volume `2√2/3`,
four solid angles `3 arccos(1/3) - π`, six edges with `L = 1` and dihedral `arccos(1/3)`. -/
theorem tetrahedron_score :
    2 * √2 / 3 - k₁ / 2 * (4 * (3 * Real.arccos (1 / 3) - Real.pi))
      + k₂ * (6 * (Lfun 1 * Real.arccos (1 / 3))) = 0 := by
  have h := tau_pos.ne'
  have hp := Real.pi_pos.ne'
  have hL : Lfun 1 = 1 := by unfold Lfun; norm_num
  rw [hL]
  unfold k₁ k₂
  generalize Real.arccos (1 / 3) = α at *
  obtain ⟨t, ht⟩ : ∃ t, 4 * Real.pi - 20 * (3 * α - Real.pi) = t := ⟨_, rfl⟩
  obtain rfl : α = (24 * Real.pi - t) / 60 := by linarith
  simp only [ht] at h ⊢
  field_simp
  ring

/-- The same for the score `tetG` of a type 4 cell, computed from its six lengths. -/
theorem tetG_regular : tetG 2 2 2 2 2 2 = 0 := by
  have h9 : √(3 * 3 : ℝ) = 3 := Real.sqrt_mul_self (by norm_num)
  have h8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hr : rad2 2 2 2 = 3 := by unfold rad2 axial; norm_num
  have hp : perp 2 2 2 2 2 2 = 1 := by unfold perp axial; norm_num
  have hd : dih 2 2 2 2 2 2 = Real.arccos (1 / 3) := by unfold dih; rw [hr, hp, h9]
  have hW : tetW 2 2 2 2 2 2 = 4 * √2 := by
    unfold tetW
    rw [hr, hp, show (3 * 3 - 1 ^ 2 : ℝ) = 8 by norm_num, h8]; ring
  have hc : cc 2 = k₁ - k₂ := by unfold cc mm; norm_num
  have hL : Lfun 1 = 1 := by unfold Lfun; norm_num
  have h := tetrahedron_score
  rw [hL] at h
  unfold tetG
  rw [hd, hW, hc]
  linarith

/-- "… and octahedron of side `2` have score zero": volume `8√2/3`, dihedrals
`π - arccos(1/3)`, so six solid angles `4(π - arccos(1/3)) - 2π`, and twelve edges.
The volume and the dihedrals are put in as numbers here. -/
theorem octahedron_score :
    8 * √2 / 3 - k₁ / 2 * (6 * (4 * (Real.pi - Real.arccos (1 / 3)) - 2 * Real.pi))
      + k₂ * (12 * (Lfun 1 * (Real.pi - Real.arccos (1 / 3)))) = 0 := by
  have h := tau_pos.ne'
  have hp := Real.pi_pos.ne'
  have hL : Lfun 1 = 1 := by unfold Lfun; norm_num
  rw [hL]
  unfold k₁ k₂
  generalize Real.arccos (1 / 3) = α at *
  obtain ⟨t, ht⟩ : ∃ t, 4 * Real.pi - 20 * (3 * α - Real.pi) = t := ⟨_, rfl⟩
  obtain rfl : α = (24 * Real.pi - t) / 60 := by linarith
  simp only [ht] at h ⊢
  field_simp
  ring

/-- "The corrections cancel in pairs." The edge `z` is opposite `x`. -/
theorem corrections_cancel (x p q a b z : ℝ) :
    betaCorr x p q a b z + betaCorr z p a q b x = 0 := by
  unfold betaCorr
  by_cases h : Crit x ∧ Crit z ∧ Short p ∧ Short q ∧ Short a ∧ Short b
  · rw [ite_eq_left h, ite_eq_left (by tauto)]; ring
  · rw [ite_eq_right h, ite_eq_right (by tauto)]; ring

end
end KeplerHand.Vol
