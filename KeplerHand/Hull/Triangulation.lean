module

public import KeplerHand.Hull.Diagonals
public import KeplerHand.Graph.Sides

/-! Section 2.1 "The signed angle", paragraph "The triangulation", second half: the triangles.
* `first_mem`, `diagonals`: the triangles in a face are the ones on its first vertex and an edge
  of its polygon, so the diagonals from one vertex cut it; `union_face`: they fill it.
* `triangles_meet`: two triangles meet in the hull of their common corners.
* `opposite_sides`: the third vertices on an edge lie on opposite sides of its plane through 0.
* `frontier_eq`: the triangles fill the boundary; `radial`: radial projection is a homeomorphism.
* `Triangulation`, `triangulation`, `triangulation_local`: all of it for one triangulation, which
  for a configuration is also a triangulation of the kind Theorems A and B use. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators Topology
open Set Metric
namespace KeplerHand.Hull
variable {n : ℕ} {v : Fin n → V3} {y : Fin n → ℝ}

/-- `diagonals` etc. are stated for the faces of the generic program with the fan property. -/
structure FanTri (v : Fin n → V3) (y : Fin n → ℝ) : Prop where
  gen : Gen v y
  fan : Fan v y
  unit : ∀ i, ‖v i‖ = 1
  inj : ∀ i j, i ≠ j → v i ≠ v j
  sup : ∀ f ∈ faces v y, ∃ m : V3, f ⊆ onPlane v m ∧ Supp v m

/-- every point is a nonnegative combination of the corners of one triangle -/
lemma cover_cone (G : Gen v y) (c : V3) :
    ∃ f ∈ faces v y, ∃ k : Fin n → ℝ, (∀ i, 0 ≤ k i) ∧ c = ∑ i ∈ f, k i • v i := by
  classical
  obtain ⟨m₀, h₀⟩ := G.ne
  obtain ⟨m, hf, -, h3, hpos⟩ := exists_top G c (s := ∅) ⟨m₀, h₀, by simp⟩
  obtain ⟨k, hk⟩ := exists_comb (G.indep m) h3 c
  have hk0 := hpos k hk
  refine ⟨tight v y m, mem_faces.2 ⟨h3, m, hf, rfl⟩, fun i => if i ∈ tight v y m then k i else 0,
    fun i => ?_, ?_⟩
  · simp only
    split_ifs with h
    exacts [hk0 i h (by simp), le_rfl]
  · conv_lhs => rw [hk]
    exact Finset.sum_congr rfl fun i hi => by simp only [hi, ite_true]

/-- The third vertices of two triangles on an edge lie on opposite sides of the plane through the
edge and the origin. -/
theorem opposite_sides {a b c d : Fin n} (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (hcd : c ≠ d) (hf : ({a, b, c} : Finset (Fin n)) ∈ faces v y)
    (hf' : ({a, b, d} : Finset (Fin n)) ∈ faces v y) :
    ∃ w : V3, ⟪w, v a⟫ = 0 ∧ ⟪w, v b⟫ = 0 ∧ 0 < ⟪w, v c⟫ ∧ ⟪w, v d⟫ < 0 := by
  obtain ⟨F, T⟩ := vtx_spec hf
  obtain ⟨F', T'⟩ := vtx_spec hf'
  set M := vtx v y {a, b, c}
  set M' := vtx v y {a, b, d}
  have t : ∀ i, i ∈ ({a, b, c} : Finset (Fin n)) ↔ ⟪M, v i⟫ = y i := fun i => by
    rw [← T, mem_tight]
  have t' : ∀ i, i ∈ ({a, b, d} : Finset (Fin n)) ↔ ⟪M', v i⟫ = y i := fun i => by
    rw [← T', mem_tight]
  have s1 : ⟪M', v c⟫ < y c := lt_of_le_of_ne (F' c) fun h => by
    have := (t' c).2 h; simp [hca, hcb, hcd] at this
  have s2 : ⟪M, v d⟫ < y d := lt_of_le_of_ne (F d) fun h => by
    have := (t d).2 h; simp [hda, hdb, hcd.symm] at this
  refine ⟨M - M', ?_, ?_, ?_, ?_⟩
  · rw [inner_sub_left, (t a).1 (by simp), (t' a).1 (by simp), sub_self]
  · rw [inner_sub_left, (t b).1 (by simp), (t' b).1 (by simp), sub_self]
  · rw [inner_sub_left, (t c).1 (by simp)]; linarith
  · rw [inner_sub_left, (t' d).1 (by simp)]; linarith

/-- Two triangles meet in the hull of their common corners: an edge, a vertex or nothing. -/
theorem triangles_meet {f g : Finset (Fin n)} (hf : f ∈ faces v y) (hg : g ∈ faces v y) :
    hullOf v f ∩ hullOf v g = hullOf v (f ∩ g) := by
  classical
  refine Subset.antisymm ?_ (subset_inter
    (convexHull_mono (image_mono (by simp))) (convexHull_mono (image_mono (by simp))))
  rintro x ⟨h1, h2⟩
  obtain ⟨k, k0, k1, hk⟩ := mem_hullOf.1 h1
  obtain ⟨l, l0, l1, hl⟩ := mem_hullOf.1 h2
  obtain ⟨F, T⟩ := vtx_spec hf
  obtain ⟨F', T'⟩ := vtx_spec hg
  set M := vtx v y f
  set M' := vtx v y g
  have e1 : ⟪M, x⟫ = ∑ i ∈ f, k i * y i := by
    rw [hk, inner_comb]
    exact Finset.sum_congr rfl fun i hi => by rw [← T] at hi; rw [mem_tight.1 hi]
  have e2 : ⟪M', x⟫ = ∑ i ∈ g, l i * y i := by
    rw [hl, inner_comb]
    exact Finset.sum_congr rfl fun i hi => by rw [← T'] at hi; rw [mem_tight.1 hi]
  have i1 : ⟪M, x⟫ ≤ ∑ i ∈ g, l i * y i := by
    rw [hl, inner_comb]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (F i) (l0 i)
  have h3 : ∑ i ∈ f, k i * (y i - ⟪M', v i⟫) = 0 := by
    have i2 := fun i (_ : i ∈ f) => mul_nonneg (k0 i) (sub_nonneg.2 (F' i))
    refine le_antisymm ?_ (Finset.sum_nonneg i2)
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← inner_comb, ← hk]; linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg
    fun i (_ : i ∈ f) => mul_nonneg (k0 i) (sub_nonneg.2 (F' i))).1 h3
  have hs : ∀ i ∈ f, i ∉ f ∩ g → k i = 0 := fun i hi h => by
    rcases mul_eq_zero.1 (h4 i hi) with h0 | h0
    · exact h0
    · exact absurd (Finset.mem_inter.2 ⟨hi, by rw [← T', mem_tight]; linarith⟩) h
  refine mem_hullOf.2 ⟨k, k0, ?_, ?_⟩
  · rw [← k1]; exact Finset.sum_subset Finset.inter_subset_left hs
  · rw [hk]; exact (Finset.sum_subset Finset.inter_subset_left fun i hi h => by
      rw [hs i hi h, zero_smul]).symm

namespace FanTri
variable (H : FanTri v y)
include H

omit H in
lemma ne3 {a b c : Fin n} (hf : ({a, b, c} : Finset (Fin n)) ∈ faces v y) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h3 := card3 hf
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := Finset.card_le_two (a := a) (b := c); simp at h3; omega
  · have := Finset.card_le_two (a := a) (b := b)
    rw [show ({a, b, a} : Finset (Fin n)) = {a, b} by ext; simp; tauto] at h3; omega
  · have := Finset.card_le_two (a := a) (b := b); simp at h3; omega

/-- the two triangles on an edge -/
lemma two_third {f : Finset (Fin n)} (hf : f ∈ faces v y) {x z : Fin n} (hx : x ∈ f) (hz : z ∈ f)
    (hxz : x ≠ z) : ∃ c d, c ≠ d ∧ ({x, z, c} : Finset (Fin n)) ∈ faces v y ∧
      ({x, z, d} : Finset (Fin n)) ∈ faces v y := by
  classical
  have he : ({x, z} : Finset (Fin n)) ⊆ f := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  obtain ⟨g, g', hne, h⟩ := Finset.card_eq_two.1 (edge_two H.gen hf he (Finset.card_pair hxz))
  have hth : ∀ g ∈ (faces v y).filter (({x, z} : Finset (Fin n)) ⊆ ·), ∃ c, g = {x, z, c} := by
    intro g hg
    obtain ⟨hg, hs⟩ := Finset.mem_filter.1 hg
    have : (g \ {x, z}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs, card3 hg, Finset.card_pair hxz]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 this
    refine ⟨c, ?_⟩
    rw [← Finset.sdiff_union_of_subset hs, hc]; ext i; simp; tauto
  have hg : g ∈ (faces v y).filter (({x, z} : Finset (Fin n)) ⊆ ·) := by rw [h]; simp
  have hg' : g' ∈ (faces v y).filter (({x, z} : Finset (Fin n)) ⊆ ·) := by rw [h]; simp
  obtain ⟨c, rfl⟩ := hth g hg
  obtain ⟨d, rfl⟩ := hth g' hg'
  exact ⟨c, d, fun e => hne (by rw [e]), (Finset.mem_filter.1 hg).1, (Finset.mem_filter.1 hg').1⟩

/-- An edge of the triangulation between two vertices of a hull face is an edge of a triangle
inside this face, on the side of any third vertex. -/
lemma extend {m : V3} (hm : Supp v m) {x z q : Fin n} (hx : x ∈ onPlane v m)
    (hz : z ∈ onPlane v m) (hq : q ∈ onPlane v m) (hxz : x ≠ z) (hqx : q ≠ x) (hqz : q ≠ z)
    {f : Finset (Fin n)} (hf : f ∈ faces v y) (hxf : x ∈ f) (hzf : z ∈ f) :
    ∃ c, ({x, z, c} : Finset (Fin n)) ∈ faces v y ∧ c ∈ onPlane v m := by
  classical
  obtain ⟨c, d, hcd, hc, hd⟩ := H.two_third hf hxf hzf hxz
  obtain ⟨-, hxc, hzc⟩ := ne3 hc
  obtain ⟨-, hxd, hzd⟩ := ne3 hd
  obtain ⟨w, w1, w2, w3, w4⟩ := opposite_sides hxc.symm hzc.symm hxd.symm hzd.symm hcd hc hd
  have hL := li_of_face H.unit H.inj hq hx hz hqx hqz hxz
  have h3 : ({q, x, z} : Finset (Fin n)).card = 3 :=
    Finset.card_eq_three.2 ⟨q, x, z, hqx, hqz, hxz, rfl⟩
  have key : ∀ e, ({x, z, e} : Finset (Fin n)) ∈ faces v y → 0 < ⟪w, v e⟫ * ⟪w, v q⟫ →
      e ∈ onPlane v m := by
    intro e he hs
    obtain ⟨k, hk⟩ := exists_comb hL h3 (v e)
    rw [Finset.sum_insert (by simp [hqx, hqz]), Finset.sum_insert (by simp [hxz]),
      Finset.sum_singleton] at hk
    obtain ⟨m', hs', hm'⟩ := H.sup _ he
    have a1 : ⟪w, v e⟫ = k q * ⟪w, v q⟫ := by
      rw [hk]; simp only [inner_add_right, inner_smul_right, w1, w2]; ring
    have hkq : 0 < k q := by
      rw [a1] at hs
      have h0 : 0 < ⟪w, v q⟫ ^ 2 := by
        refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
        have : ⟪w, v q⟫ = 0 := by
          exact pow_eq_zero_iff (two_ne_zero) |>.1 h.symm
        rw [this] at hs; simp at hs
      by_contra hneg; push Not at hneg
      nlinarith
    have t1 := mem_tight.1 (hs' (by simp : x ∈ ({x, z, e} : Finset (Fin n))))
    have t2 := mem_tight.1 (hs' (by simp : z ∈ ({x, z, e} : Finset (Fin n))))
    have t3 := mem_tight.1 (hs' (by simp : e ∈ ({x, z, e} : Finset (Fin n))))
    have s1 := mem_tight.1 hx
    have s2 := mem_tight.1 hz
    have s3 := mem_tight.1 hq
    have a2 : ⟪m', v e⟫ = k q * ⟪m', v q⟫ + k x + k z := by
      rw [hk]; simp only [inner_add_right, inner_smul_right, t1, t2]; ring
    have a3 : ⟪m, v e⟫ = k q + k x + k z := by
      rw [hk]; simp only [inner_add_right, inner_smul_right, s1, s2, s3]; ring
    have b1 := hm e
    have b2 := hm' q
    have := mul_le_mul_of_nonneg_left b2 hkq.le
    exact mem_tight.2 (le_antisymm b1 (by linarith))
  have hw : ⟪w, v q⟫ ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := exists_comb hL h3 (v c)
    rw [Finset.sum_insert (by simp [hqx, hqz]), Finset.sum_insert (by simp [hxz]),
      Finset.sum_singleton] at hk
    rw [hk] at w3
    simp only [inner_add_right, inner_smul_right, w1, w2, h0] at w3
    simp at w3
  rcases lt_or_gt_of_ne hw with h | h
  · exact ⟨d, hd, key d hd (mul_pos_of_neg_of_neg w4 h)⟩
  · exact ⟨c, hc, key c hc (mul_pos w3 h)⟩

/-- The first vertex of a hull face lies in every triangle inside it. -/
theorem first_mem {m : V3} {a : Fin n} (ha : a ∈ onPlane v m)
    (hmin : ∀ i ∈ onPlane v m, a ≤ i) {t : Finset (Fin n)} (ht : t ∈ faces v y)
    (hs : t ⊆ onPlane v m) : a ∈ t := by
  classical
  by_contra hat
  obtain ⟨k, hk⟩ := exists_comb (indep_face H.gen ht) (card3 ht) (v a)
  have h1 : ∑ i ∈ t, k i = 1 := by
    rw [← mem_tight.1 ha, hk, inner_comb]
    exact Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 (hs hi), mul_one]
  have h2 := H.fan a t (indep_face H.gen ht) (card3 ht)
    (fun i hi => lt_of_le_of_ne (hmin i (hs hi)) fun e => hat (e ▸ hi)) k h1 hk
  obtain ⟨F, T⟩ := vtx_spec ht
  have h3 := F a
  rw [hk, inner_comb, Finset.sum_congr rfl fun i hi => by
    rw [mem_tight.1 (T.symm ▸ hi : i ∈ tight v y (vtx v y t))]] at h3
  linarith

/-- The side of a triangle opposite the first vertex is an edge of the polygon. -/
theorem side_of_tri {m : V3} {a x z : Fin n} (hmin : ∀ i ∈ onPlane v m, a ≤ i)
    (ht : ({a, x, z} : Finset (Fin n)) ∈ faces v y)
    (hs : ({a, x, z} : Finset (Fin n)) ⊆ onPlane v m) : Side v (onPlane v m) x z := by
  classical
  obtain ⟨hax, haz, hxz⟩ := ne3 ht
  have ha : a ∈ onPlane v m := hs (by simp)
  have hx : x ∈ onPlane v m := hs (by simp)
  have hz : z ∈ onPlane v m := hs (by simp)
  have hL := indep_face H.gen ht
  obtain ⟨d, hd⟩ := prescribe hL (fun i => if i = a then -1 else 0)
  have d0 : ⟪d, v a⟫ = -1 := by rw [hd a (by simp)]; simp
  have d1 : ⟪d, v x⟫ = 0 := by rw [hd x (by simp)]; simp [hax.symm]
  have d2 : ⟪d, v z⟫ = 0 := by rw [hd z (by simp)]; simp [haz.symm]
  refine ⟨hx, hz, hxz, d, d1, d2, fun i hi hix hiz => ?_⟩
  by_contra hneg
  push Not at hneg
  have hia : i ≠ a := by rintro rfl; linarith
  obtain ⟨k, hk⟩ := exists_comb hL (card3 ht) (v i)
  rw [Finset.sum_insert (by simp [hax, haz]), Finset.sum_insert (by simp [hxz]),
    Finset.sum_singleton] at hk
  have e1 : ⟪d, v i⟫ = -k a := by
    rw [hk]; simp only [inner_add_right, inner_smul_right, d0, d1, d2]; ring
  have e2 : k a + k x + k z = 1 := by
    rw [← mem_tight.1 hi, hk]
    simp only [inner_add_right, inner_smul_right, mem_tight.1 ha, mem_tight.1 hx, mem_tight.1 hz]
    ring
  have h0 : k a ≠ 0 := fun h0 => by
    rw [h0, zero_smul, zero_add] at hk
    exact not_collinear H.unit H.inj hix hiz hxz (by linarith) hk
  have hn : k a < 0 := lt_of_le_of_ne (by linarith) h0
  -- the first vertex over the plane of the three others
  have hL' := li_of_face H.unit H.inj hi hx hz hix hiz hxz
  have hc : v a = ∑ j ∈ ({i, x, z} : Finset (Fin n)),
      (if j = i then (k a)⁻¹ else -(k a)⁻¹ * k j) • v j := by
    rw [Finset.sum_insert (by simp [hix, hiz]), Finset.sum_insert (by simp [hxz]),
      Finset.sum_singleton, ite_eq_left rfl, ite_eq_right hix.symm, ite_eq_right hiz.symm]
    have : v a = (k a)⁻¹ • (k a • v a) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [this, show k a • v a = v i - k x • v x - k z • v z by rw [hk]; abel]
    module
  have h1 := H.fan a _ hL' (Finset.card_eq_three.2 ⟨i, x, z, hix, hiz, hxz, rfl⟩) (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact lt_of_le_of_ne (hmin _ hi) hia.symm
    · exact lt_of_le_of_ne (hmin _ hx) hax
    · exact lt_of_le_of_ne (hmin _ hz) haz) _ (by
    rw [Finset.sum_insert (by simp [hix, hiz]), Finset.sum_insert (by simp [hxz]),
      Finset.sum_singleton, ite_eq_left rfl, ite_eq_right hix.symm, ite_eq_right hiz.symm]
    field_simp; linarith) hc
  rw [Finset.sum_insert (by simp [hix, hiz]), Finset.sum_insert (by simp [hxz]),
    Finset.sum_singleton, ite_eq_left rfl, ite_eq_right hix.symm, ite_eq_right hiz.symm] at h1
  obtain ⟨F, T⟩ := vtx_spec ht
  have T' : ∀ j ∈ ({a, x, z} : Finset (Fin n)), ⟪vtx v y {a, x, z}, v j⟫ = y j := fun j hj =>
    mem_tight.1 (T.symm ▸ hj)
  have h3 := F i
  rw [hk] at h3
  simp only [inner_add_right, inner_smul_right] at h3
  rw [T' a (by simp), T' x (by simp), T' z (by simp)] at h3
  have h4 : (k a)⁻¹ * y i + (-(k a)⁻¹ * k x * y x + -(k a)⁻¹ * k z * y z) =
      (y i - k x * y x - k z * y z) / k a := by field_simp; ring
  rw [h4, lt_div_iff_of_neg hn] at h1
  linarith

/-- An edge of the polygon of a hull face is an edge of the triangulation. -/
lemma side_edge {m : V3} (hm : Supp v m) {x z : Fin n} (hs : Side v (onPlane v m) x z) :
    ∃ f ∈ faces v y, x ∈ f ∧ z ∈ f := by
  classical
  obtain ⟨hx, hz, hxz, d, d1, d2, d3⟩ := hs
  obtain ⟨f, hf, k, k0, hk⟩ := cover_cone H.gen (v x + v z)
  obtain ⟨m', hs', hm'⟩ := H.sup f hf
  have e1 : ∑ i ∈ f, k i = ⟪m', v x + v z⟫ := by
    rw [hk, inner_comb]
    exact Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 (hs' hi), mul_one]
  have e2 : ⟪m, v x + v z⟫ = 2 := by
    rw [inner_add_right, mem_tight.1 hx, mem_tight.1 hz]; norm_num
  have e3 : ∑ i ∈ f, k i ≤ 2 := by
    rw [e1, inner_add_right]; have := hm' x; have := hm' z; linarith
  have hon := weights_on hm k0 (f := f) (by rw [← hk, e2]; exact e3)
  have hd : ∑ i ∈ f, k i * ⟪d, v i⟫ = 0 := by
    rw [← inner_comb, ← hk, inner_add_right, d1, d2, add_zero]
  have hle : ∀ i ∈ f, k i * ⟪d, v i⟫ ≤ 0 := fun i hi => by
    by_cases h0 : k i = 0
    · rw [h0, zero_mul]
    by_cases h1 : i = x
    · rw [h1, d1, mul_zero]
    by_cases h2 : i = z
    · rw [h2, d2, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (k0 i) (d3 i (hon i hi h0) h1 h2).le
  have hz0 := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hd
  have hk0 : ∀ i ∈ f, i ≠ x → i ≠ z → k i = 0 := fun i hi h1 h2 => by
    by_contra h0
    rcases mul_eq_zero.1 (hz0 i hi) with h | h
    · exact h0 h
    · have := d3 i (hon i hi h0) h1 h2; linarith
  refine ⟨f, hf, ?_⟩
  -- each end is needed
  have need : ∀ x z : Fin n, x ≠ z → v x + v z ≠ 0 → v x + v z = ∑ i ∈ f, k i • v i →
      (∀ i ∈ f, i ≠ x → i ≠ z → k i = 0) → x ∈ f := by
    intro x z hxz hne hk hk0
    by_contra hxf
    have hsum : ∑ i ∈ f, k i • v i = (if z ∈ f then k z else 0) • v z := by
      split_ifs with hzf
      · exact Finset.sum_eq_single_of_mem z hzf fun i hi h => by
          rw [hk0 i hi (fun e => hxf (e ▸ hi)) h, zero_smul]
      · rw [zero_smul]
        exact Finset.sum_eq_zero fun i hi => by
          rw [hk0 i hi (fun e => hxf (e ▸ hi)) (fun e => hzf (e ▸ hi)), zero_smul]
    rw [hsum] at hk
    set c := (if z ∈ f then k z else 0) with hc
    have hc0 : 0 ≤ c := by rw [hc]; split_ifs; exacts [k0 z, le_rfl]
    have hx' : v x = (c - 1) • v z := by rw [sub_smul, one_smul, ← hk]; abel
    have hn := congrArg norm hx'
    rw [norm_smul, H.unit, H.unit, mul_one, Real.norm_eq_abs] at hn
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hn.symm with h | h
    · exact H.inj x z hxz (by rw [hx', h, one_smul])
    · exact hne (by rw [hx', h]; module)
  have hne : v x + v z ≠ 0 := fun h => by rw [h, inner_zero_right] at e2; norm_num at e2
  exact ⟨need x z hxz hne hk hk0, need z x hxz.symm (by rwa [add_comm]) (by rw [add_comm]; exact hk)
    fun i hi h1 h2 => hk0 i hi h2 h1⟩

/-- **The diagonals from the first vertex of a face cut it into its triangles**: the triangles
inside a face are the first vertex together with the edges of the polygon not containing it. -/
theorem diagonals {m : V3} (hm : Supp v m) {a : Fin n} (ha : a ∈ onPlane v m)
    (hmin : ∀ i ∈ onPlane v m, a ≤ i) (t : Finset (Fin n)) :
    (t ∈ faces v y ∧ t ⊆ onPlane v m) ↔
      ∃ x z, x ≠ a ∧ z ≠ a ∧ Side v (onPlane v m) x z ∧ t = {a, x, z} := by
  classical
  constructor
  · rintro ⟨ht, hs⟩
    have hat := H.first_mem ha hmin ht hs
    obtain ⟨x, z, hxz, h⟩ := Finset.card_eq_two.1 (show (t.erase a).card = 2 by
      rw [Finset.card_erase_of_mem hat, card3 ht])
    have e : t = {a, x, z} := by rw [← Finset.insert_erase hat, h]
    rw [e] at ht hs
    obtain ⟨h1, h2, -⟩ := ne3 ht
    exact ⟨x, z, h1.symm, h2.symm, H.side_of_tri hmin ht hs, e⟩
  · rintro ⟨x, z, hxa, hza, hS, rfl⟩
    obtain ⟨f, hf, hxf, hzf⟩ := H.side_edge hm hS
    obtain ⟨c, hc, hcF⟩ := H.extend hm hS.1 hS.2.1 ha hS.2.2.1 hxa.symm hza.symm hf hxf hzf
    have hs : ({x, z, c} : Finset (Fin n)) ⊆ onPlane v m := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      exacts [hS.1, hS.2.1, hcF]
    have := H.first_mem ha hmin hc hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h.symm hxa
    · exact absurd h.symm hza
    · subst h
      have e : ({x, z, a} : Finset (Fin n)) = {a, x, z} := by ext; simp; tauto
      rw [e] at hc hs; exact ⟨hc, hs⟩

omit H in
lemma third {F : Finset (Fin n)} (h3 : 3 ≤ F.card) (x z : Fin n) : ∃ q ∈ F, q ≠ x ∧ q ≠ z := by
  classical
  by_contra h
  push Not at h
  have : F ⊆ {x, z} := fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases e : q = x
    · exact .inl e
    · exact .inr (h q hq e)
  have := (Finset.card_le_card this).trans Finset.card_le_two
  omega

/-- two vertices of a hull face joined by an edge are in a triangle inside the face -/
lemma edge_in {m : V3} (hm : Supp v m) (h3 : 3 ≤ (onPlane v m).card) {x z : Fin n}
    (hx : x ∈ onPlane v m) (hz : z ∈ onPlane v m) (hxz : x ≠ z) {f : Finset (Fin n)}
    (hf : f ∈ faces v y) (hxf : x ∈ f) (hzf : z ∈ f) :
    ∃ t ∈ faces v y, t ⊆ onPlane v m ∧ x ∈ t ∧ z ∈ t := by
  classical
  obtain ⟨q, hq, hqx, hqz⟩ := third h3 x z
  obtain ⟨c, hc, hcF⟩ := H.extend hm hx hz hq hxz hqx hqz hf hxf hzf
  refine ⟨_, hc, fun i hi => ?_, by simp, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [hx, hz, hcF]

/-- every vertex of a hull face is in a triangle inside the face -/
lemma vertex_in {m : V3} (hm : Supp v m) (h3 : 3 ≤ (onPlane v m).card) {x : Fin n}
    (hx : x ∈ onPlane v m) : ∃ t ∈ faces v y, t ⊆ onPlane v m ∧ x ∈ t := by
  classical
  obtain ⟨q, hq, hqx, -⟩ := third h3 x x
  obtain ⟨m₀, h₀, h1⟩ := H.gen.vert x
  obtain ⟨M, hM, hxM, hM3, hpos⟩ := exists_top H.gen (v q) (s := {x})
    ⟨m₀, h₀, by simpa [mem_tight] using h1⟩
  have hxt : x ∈ tight v y M := by simpa using hxM
  have ht : tight v y M ∈ faces v y := mem_faces.2 ⟨hM3, M, hM, rfl⟩
  obtain ⟨k, hk⟩ := exists_comb (H.gen.indep M) hM3 (v q)
  have hk0 := hpos k hk
  obtain ⟨m', hs', hm'⟩ := H.sup _ ht
  set t := tight v y M
  have e1 : ∑ i ∈ t, k i ≤ 1 := by
    refine le_trans (le_of_eq ?_) (hm' q)
    rw [hk, inner_comb]
    exact Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 (hs' hi), mul_one]
  have e2 : ∑ i ∈ t, k i * ⟪m, v i⟫ = 1 := by rw [← inner_comb, ← hk]; exact mem_tight.1 hq
  have hp : ∀ i ∈ t, 0 ≤ k i * (1 - ⟪m, v i⟫) := fun i hi => by
    by_cases h : i = x
    · rw [h, mem_tight.1 hx, sub_self, mul_zero]
    · exact mul_nonneg (hk0 i hi (by simpa using h)) (sub_nonneg.2 (hm i))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hp).1 (le_antisymm (by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one]; linarith) (Finset.sum_nonneg hp))
  obtain ⟨j, hj, hjx, hj0⟩ : ∃ j ∈ t, j ≠ x ∧ k j ≠ 0 := by
    by_contra h
    push Not at h
    have e : v q = k x • v x := by
      rw [hk]; exact Finset.sum_eq_single_of_mem x hxt fun i hi h1 => by rw [h i hi h1, zero_smul]
    have h2 := mem_tight.1 hq
    rw [e, inner_smul_right, mem_tight.1 hx, mul_one] at h2
    exact H.inj q x hqx (by rw [e, h2, one_smul])
  have hjF : j ∈ onPlane v m := mem_tight.2 (by
    rcases mul_eq_zero.1 (hz j hj) with h | h
    · exact absurd h hj0
    · linarith)
  obtain ⟨t', h1, h2, h4, -⟩ := H.edge_in hm h3 hx hjF hjx.symm ht hxt hj
  exact ⟨t', h1, h2, h4⟩

/-- The triangles inside a hull face fill it. -/
theorem union_face {m : V3} (hm : Supp v m) (h3 : 3 ≤ (onPlane v m).card) :
    hullOf v (onPlane v m) = ⋃ t ∈ faces v y, ⋃ (_ : t ⊆ onPlane v m), hullOf v t := by
  classical
  refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun t _ => iUnion_subset fun h =>
    convexHull_mono (image_mono (by exact_mod_cast h)))
  obtain ⟨l, l0, l1, hl⟩ := mem_hullOf.1 hx
  have hx1 : ⟪m, x⟫ = 1 := by
    rw [hl, inner_comb, ← l1]
    exact Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 hi, mul_one]
  obtain ⟨f, hf, k, k0, hk⟩ := cover_cone H.gen x
  obtain ⟨m', hs', hm'⟩ := H.sup f hf
  have e1 : ∑ i ∈ f, k i = ⟪m', x⟫ := by
    rw [hk, inner_comb]
    exact Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 (hs' hi), mul_one]
  have e2 : ⟪m', x⟫ ≤ 1 := by
    rw [hl, inner_comb, ← l1]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (l0 i) (hm' i)
  have hon := weights_on hm k0 (f := f) (by rw [← hk, hx1, e1]; exact e2)
  have e3 : ∑ i ∈ f, k i = 1 := by
    have : ⟪m, x⟫ ≤ ∑ i ∈ f, k i := by
      rw [hk, inner_comb]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (k0 i) (hm i)
    linarith
  -- a triangle inside the face that contains the corners in use
  obtain ⟨t, ht, htF, hS⟩ : ∃ t ∈ faces v y, t ⊆ onPlane v m ∧ ∀ i ∈ f, k i ≠ 0 → i ∈ t := by
    by_cases hall : ∀ i ∈ f, k i ≠ 0
    · exact ⟨f, hf, fun i hi => hon i hi (hall i hi), fun i hi _ => hi⟩
    push Not at hall
    obtain ⟨b, hb, hb0⟩ := hall
    obtain ⟨c, d, hcd, he⟩ := Finset.card_eq_two.1 (show (f.erase b).card = 2 by
      rw [Finset.card_erase_of_mem hb, card3 hf])
    have hcf : c ∈ f := Finset.mem_of_mem_erase (a := b) (by rw [he]; simp)
    have hdf : d ∈ f := Finset.mem_of_mem_erase (a := b) (by rw [he]; simp)
    have hm3 : ∀ i ∈ f, k i ≠ 0 → i = c ∨ i = d := fun i hi h => by
      have : i ∈ f.erase b := Finset.mem_erase.2 ⟨fun e => h (e ▸ hb0), hi⟩
      rw [he] at this; simpa using this
    by_cases hc0 : k c = 0
    · by_cases hd0 : k d = 0
      · have : ∑ i ∈ f, k i = 0 := Finset.sum_eq_zero fun i hi => by
          by_contra h
          rcases hm3 i hi h with rfl | rfl
          exacts [h hc0, h hd0]
        linarith
      · obtain ⟨t, h1, h2, h4⟩ := H.vertex_in hm h3 (hon d hdf hd0)
        refine ⟨t, h1, h2, fun i hi h => ?_⟩
        rcases hm3 i hi h with rfl | rfl
        exacts [absurd hc0 h, h4]
    · by_cases hd0 : k d = 0
      · obtain ⟨t, h1, h2, h4⟩ := H.vertex_in hm h3 (hon c hcf hc0)
        refine ⟨t, h1, h2, fun i hi h => ?_⟩
        rcases hm3 i hi h with rfl | rfl
        exacts [h4, absurd hd0 h]
      · obtain ⟨t, h1, h2, h4, h5⟩ := H.edge_in hm h3 (hon c hcf hc0) (hon d hdf hd0) hcd hf hcf hdf
        refine ⟨t, h1, h2, fun i hi h => ?_⟩
        rcases hm3 i hi h with rfl | rfl
        exacts [h4, h5]
  simp only [mem_iUnion]
  refine ⟨t, ht, htF, mem_hullOf.2 ⟨fun i => if i ∈ f then k i else 0, fun i => ?_, ?_, ?_⟩⟩
  · simp only; split_ifs; exacts [k0 i, le_rfl]
  · rw [← e3, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    exact Finset.sum_subset Finset.inter_subset_right fun i hi h => by
      by_contra h0; exact h (Finset.mem_inter.2 ⟨hS i hi h0, hi⟩)
  · rw [hk]
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    exact (Finset.sum_subset Finset.inter_subset_right fun i hi h => by
      by_cases h0 : k i = 0
      · rw [h0, zero_smul]
      · exact absurd (Finset.mem_inter.2 ⟨hS i hi h0, hi⟩) h).symm

/-- The triangles fill the boundary of the hull. -/
theorem frontier_eq (h0 : (0 : V3) ∈ interior (convexHull ℝ (range v))) :
    frontier (convexHull ℝ (range v)) = ⋃ t ∈ faces v y, hullOf v t := by
  classical
  have hcl : IsClosed (convexHull ℝ (range v)) := (finite_range v).isClosed_convexHull ℝ
  have hle : ∀ m, Supp v m → ∀ x ∈ convexHull ℝ (range v), ⟪m, x⟫ ≤ 1 := fun m hm x hx =>
    convexHull_min (t := {z | ⟪m, z⟫ ≤ 1}) (by rintro _ ⟨i, rfl⟩; exact hm i)
      (convex_halfSpace_le (innerₛₗ ℝ m).isLinear 1) hx
  rw [hcl.frontier_eq]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨hx, hxi⟩
    obtain ⟨f, hf, k, k0, hk⟩ := cover_cone H.gen x
    obtain ⟨m', hs', hm'⟩ := H.sup f hf
    have e1 : ∑ i ∈ f, k i = ⟪m', x⟫ := by
      rw [hk, inner_comb]
      exact Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 (hs' hi), mul_one]
    have hs := e1.trans_le (hle m' hm' x hx)
    have hnn := Finset.sum_nonneg fun i (_ : i ∈ f) => k0 i
    rcases hs.eq_or_lt with h1 | h1
    · exact ⟨f, hf, mem_hullOf.2 ⟨k, k0, h1, hk⟩⟩
    refine absurd ?_ hxi
    rcases hnn.eq_or_lt with h2 | h2
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ f) => k0 i).1 h2.symm
      rw [hk, Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_smul]]
      exact h0
    set s := ∑ i ∈ f, k i with hsd
    have hx' : s⁻¹ • x ∈ convexHull ℝ (range v) := by
      refine convexHull_mono (image_subset_range v f) (mem_hullOf.2 ⟨fun i => s⁻¹ * k i,
        fun i => mul_nonneg (inv_pos.2 h2).le (k0 i), ?_, ?_⟩)
      · rw [← Finset.mul_sum, ← hsd, inv_mul_cancel₀ h2.ne']
      · rw [hk, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    have := (convex_convexHull ℝ (range v)).combo_self_interior_mem_interior hx' h0 h2.le
      (sub_pos.2 h1) (add_sub_cancel s 1)
    rwa [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ h2.ne', one_smul] at this
  · rintro ⟨f, hf, hx⟩
    refine ⟨convexHull_mono (image_subset_range v f) hx, fun hxi => ?_⟩
    obtain ⟨m', hs', hm'⟩ := H.sup f hf
    obtain ⟨k, k0, k1, hk⟩ := mem_hullOf.1 hx
    have e1 : ⟪m', x⟫ = 1 := by
      rw [hk, inner_comb, ← k1]
      exact Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 (hs' hi), mul_one]
    have hc : Filter.Tendsto (fun t : ℝ => x + t • m') (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => x + t • m' := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((hc.eventually (isOpen_interior.mem_nhds hxi)).and
      self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    have := hle m' hm' _ (interior_subset ht)
    rw [inner_add_right, inner_smul_right, e1, real_inner_self_eq_norm_sq] at this
    have hm0 : m' ≠ 0 := by rintro rfl; rw [inner_zero_left] at e1; norm_num at e1
    have := mul_pos ht0 (pow_pos (norm_pos_iff.2 hm0) 2)
    linarith

end FanTri

/-- Covering puts the origin inside the hull, with a ball of radius `h₀`. -/
theorem ball_sub {h₀ : ℝ} (hcov : ∀ u : V3, ‖u‖ = 1 → ∃ i, h₀ < ⟪u, v i⟫) :
    ball 0 h₀ ⊆ convexHull ℝ (range v) := by
  intro x hx
  by_contra hn
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range v))
    ((finite_range v).isClosed_convexHull ℝ) hn
  set w := (InnerProductSpace.toDual ℝ V3).symm f with hw
  have hf : ∀ z, f z = ⟪w, z⟫ := fun z => by rw [hw, InnerProductSpace.toDual_symm_apply]
  have hwx := real_inner_le_norm w x
  have hx' : ‖x‖ < h₀ := by simpa using hx
  by_cases h0 : w = 0
  · obtain ⟨i, -⟩ := hcov (EuclideanSpace.single 0 1) (by simp)
    have := h1 _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [hf, h0, inner_zero_left] at this
    rw [hf, h0, inner_zero_left] at h2; linarith
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h0
  obtain ⟨i, hi⟩ := hcov (‖w‖⁻¹ • w) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne'])
  rw [inner_smul_left, conj_trivial, lt_inv_mul_iff₀ hw0] at hi
  have h3 := h1 _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  rw [hf] at h2 h3
  have := mul_lt_mul_of_pos_left hx' hw0
  linarith

/-- Radial projection maps the boundary of the hull homeomorphically to the sphere. -/
theorem radial {K : Set V3} (hK : Convex ℝ K) (hb : Bornology.IsBounded K) (h0 : K ∈ 𝓝 (0 : V3)) :
    ∃ e : frontier K ≃ₜ sphere (0 : V3) 1, ∀ x, (e x : V3) = ‖(x : V3)‖⁻¹ • (x : V3) := by
  have hB : ball (0 : V3) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  let g := gaugeRescaleHomeomorph K (ball (0 : V3) 1) hK h0
    ((NormedSpace.isVonNBounded_iff ℝ).2 hb) (convex_ball _ _) hB
    ((NormedSpace.isVonNBounded_iff ℝ).2 isBounded_ball)
  have hg : ∀ x, g x = (gauge K x / ‖x‖) • x := fun x => by
    show gaugeRescale K (ball 0 1) x = _
    rw [gaugeRescale_def, gauge_unit_ball]
  have hs : frontier K = g ⁻¹' sphere 0 1 := by
    ext x
    rw [← gauge_eq_one_iff_mem_frontier hK h0, mem_preimage, mem_sphere_zero_iff_norm, hg,
      norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (gauge_nonneg _)]
    by_cases hx : x = 0
    · simp [hx]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
  refine ⟨g.sets hs, fun x => ?_⟩
  show g x = _
  rw [hg, (gauge_eq_one_iff_mem_frontier hK h0).2 x.2, one_div]

/-- Everything the paragraph "The triangulation" says of the triangulation `T` of the hull of the
unit vectors `v`. -/
structure Triangulation (v : Fin n → V3) (T : SphereTri n) : Prop where
  /-- the plane of each triangle is a supporting plane of the hull -/
  supp : ∀ f ∈ T.faces, ∃ m : V3, f ⊆ onPlane v m ∧ Supp v m
  /-- no plane of a triangle contains the origin -/
  indep : ∀ f ∈ T.faces, LinearIndepOn ℝ v (f : Set (Fin n))
  /-- the diagonals from one vertex cut each face of the hull into its triangles -/
  fan : ∀ m, Supp v m → 3 ≤ (onPlane v m).card → ∃ a ∈ onPlane v m, ∀ t,
    (t ∈ T.faces ∧ t ⊆ onPlane v m) ↔
      ∃ x z, x ≠ a ∧ z ≠ a ∧ Side v (onPlane v m) x z ∧ t = {a, x, z}
  /-- and the triangles fill the face -/
  fill : ∀ m, Supp v m → 3 ≤ (onPlane v m).card →
    hullOf v (onPlane v m) = ⋃ t ∈ T.faces, ⋃ (_ : t ⊆ onPlane v m), hullOf v t
  /-- two triangles meet in a common edge, a common vertex or not at all -/
  meet : ∀ f ∈ T.faces, ∀ g ∈ T.faces, hullOf v f ∩ hullOf v g = hullOf v (f ∩ g)
  /-- the triangles fill the boundary of the hull -/
  boundary : frontier (convexHull ℝ (range v)) = ⋃ t ∈ T.faces, hullOf v t
  /-- the third vertices on an edge lie on opposite sides of the plane through it and the origin -/
  opposite : ∀ a b c d, c ≠ d → ({a, b, c} : Finset (Fin n)) ∈ T.faces →
    ({a, b, d} : Finset (Fin n)) ∈ T.faces →
    ∃ w : V3, ⟪w, v a⟫ = 0 ∧ ⟪w, v b⟫ = 0 ∧ 0 < ⟪w, v c⟫ ∧ ⟪w, v d⟫ < 0
  /-- every edge lies in exactly two triangles -/
  two : ∀ e ∈ T.edges, (T.faces.filter (e ⊆ ·)).card = 2
  /-- `3f = 2e`, `n - e + f = 2`, `f = 2n - 4` -/
  counts : 3 * T.faces.card = 2 * T.edges.card ∧ n + T.faces.card = T.edges.card + 2 ∧
    T.faces.card + 4 = 2 * n

theorem FanTri.triangulation (H : FanTri v y) (h0 : (0 : V3) ∈ interior (convexHull ℝ (range v))) :
    Triangulation v (tri H.gen) := by
  classical
  refine ⟨H.sup, fun f hf => indep_face H.gen hf, fun m hm h3 => ?_, fun m hm h3 =>
    H.union_face hm h3, fun f hf g hg => triangles_meet hf hg, H.frontier_eq h0, ?_,
    fun e he => SphereTri.edge_faces he, ?_⟩
  · have hne : (onPlane v m).Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨_, Finset.min'_mem _ hne, H.diagonals hm (Finset.min'_mem _ hne)
      fun i hi => Finset.min'_le _ i hi⟩
  · intro a b c d hcd hc hd
    obtain ⟨-, h1, h2⟩ := FanTri.ne3 hc
    obtain ⟨-, h3, h4⟩ := FanTri.ne3 hd
    exact opposite_sides h1.symm h2.symm h3.symm h4.symm hcd hc hd
  · have h1 := (tri H.gen).card_edges
    have h2 := (tri H.gen).card_faces
    omega

/-- **The triangulation of Section 2.1**, for unit vectors with a covering property. -/
theorem triangulation (hv : ∀ i, ‖v i‖ = 1) (hinj : ∀ i j, i ≠ j → v i ≠ v j) {h₀ : ℝ} (hh : 0 < h₀)
    (hcov : ∀ u : V3, ‖u‖ = 1 → ∃ i, h₀ < ⟪u, v i⟫) :
    (∃ T : SphereTri n, Triangulation v T) ∧ (convexHull ℝ (range v)).extremePoints ℝ = range v ∧
    (0 : V3) ∈ interior (convexHull ℝ (range v)) ∧
    ∃ e : frontier (convexHull ℝ (range v)) ≃ₜ sphere (0 : V3) 1,
      ∀ x, (e x : V3) = ‖(x : V3)‖⁻¹ • (x : V3) := by
  have h0 : convexHull ℝ (range v) ∈ 𝓝 (0 : V3) :=
    Filter.mem_of_superset (ball_mem_nhds _ hh) (ball_sub hcov)
  obtain ⟨y, G, hF, hs⟩ := exists_fan hv hinj hh hcov
  have H : FanTri v y := ⟨G, hF, hv, hinj, fun f hf => by
    obtain ⟨m, h1, h2⟩ := hs f hf
    exact ⟨m, fun i hi => mem_tight.2 (h1 i hi), h2⟩⟩
  exact ⟨⟨_, H.triangulation (mem_interior_iff_mem_nhds.2 h0)⟩, extreme_eq hv,
    mem_interior_iff_mem_nhds.2 h0, radial (convex_convexHull ℝ _)
      (isBounded_convexHull.2 (finite_range v).isBounded) h0⟩

end KeplerHand.Hull

namespace KeplerHand
open Hull

/-- The directions of a configuration are distinct. -/
theorem dir_inj {n : ℕ} {p : Fin n → V3} (hp : IsLocal p) : ∀ i j, i ≠ j → dir p i ≠ dir p j := by
  have hpos : ∀ i, 0 < ‖p i‖ := fun i => by linarith [hp.one_le i]
  set v : Fin n → V3 := dir p with hvd
  have hv : ∀ i, ‖v i‖ = 1 := fun i => by
    rw [hvd, dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i).ne']
  have h : ∀ i j, i ≠ j → v i ≠ v j := by
    intro i j hij h
    have h1 := hp.sep i j hij
    have e : ∀ i, p i = ‖p i‖ • v i := fun i => by
      rw [hvd, dir, smul_smul, mul_inv_cancel₀ (hpos i).ne', one_smul]
    rw [e i, e j, h, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs] at h1
    have : |‖p i‖ - ‖p j‖| ≤ 0.26 := by
      rw [abs_le]
      constructor <;> linarith [hp.one_le i, hp.le i, hp.one_le j, hp.le j]
    linarith
  exact h

/-- For a configuration that covers, the triangulation by diagonals is also of the kind used in the
proofs of Theorems A and B (`IsHullTri`: heights above `.63`, angles, signed angles). -/
theorem triangulation_local {n : ℕ} (p : Fin n → V3) (hp : IsLocal p) (hcov : Covers p) :
    ∃ T : SphereTri n, IsHullTri p T ∧ Triangulation (dir p) T := by
  classical
  set v : Fin n → V3 := dir p with hvd
  have hv : ∀ i, ‖v i‖ = 1 := fun i => by
    have hpos : 0 < ‖p i‖ := by linarith [hp.one_le i]
    rw [hvd, dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hinj : ∀ i j, i ≠ j → v i ≠ v j := dir_inj hp
  obtain ⟨y, G, hF, hs⟩ := exists_fan hv hinj (by norm_num : (0 : ℝ) < 0.63) hcov
  have H : FanTri v y := ⟨G, hF, hv, hinj, fun f hf => by
    obtain ⟨m, h1, h2⟩ := hs f hf
    exact ⟨m, fun i hi => mem_tight.2 (h1 i hi), h2⟩⟩
  refine ⟨tri G, ?_, H.triangulation (mem_interior_iff_mem_nhds.2
    (Filter.mem_of_superset (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 0.63)) (ball_sub hcov)))⟩
  have hsup := hs
  have hsupport : ∀ f ∈ faces v y, ∃ (m : V3) (h : ℝ), ‖m‖ = 1 ∧ 0.63 < h ∧
      (∀ i ∈ f, ⟪m, v i⟫ = h) ∧ (∀ i, ⟪m, v i⟫ ≤ h) := by
    intro f hf
    obtain ⟨m, h1, h2⟩ := hsup f hf
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [card3 hf]; norm_num : 0 < f.card)
    have h0 : m ≠ 0 := by
      rintro rfl
      have := h1 i hi
      rw [inner_zero_left] at this; norm_num at this
    have hm0 : 0 < ‖m‖ := norm_pos_iff.2 h0
    have hn : ‖‖m‖⁻¹ • m‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne']
    have hle : ∀ i, ⟪‖m‖⁻¹ • m, v i⟫ ≤ ‖m‖⁻¹ := fun i => by
      rw [inner_smul_left, conj_trivial]
      exact mul_le_of_le_one_right (inv_pos.2 hm0).le (h2 i)
    obtain ⟨j, hj⟩ := hcov _ hn
    exact ⟨‖m‖⁻¹ • m, ‖m‖⁻¹, hn, hj.trans_le (hle j), fun i hi => by
      rw [inner_smul_left, conj_trivial, h1 i hi, mul_one], hle⟩
  refine ⟨hsupport, ?_, fun x => angle_sum G hv x, ?_⟩
  · intro i j k hij hjk hik hf
    have hf : ({i, j, k} : Finset (Fin n)) ∈ faces v y := hf
    obtain ⟨m, h, hm, hh, h1, -⟩ := hsupport _ hf
    have e : ({i, j, k} : Finset (Fin n)) = {j, k, i} := by ext t; simp; tauto
    have hL := indep_face G hf
    rw [e] at hL
    exact heightGe_of (li3 hjk hik.symm hij.symm hL) (hv j) (hv k) (hv i) hm hh
      (h1 j (by simp)) (h1 k (by simp)) (h1 i (by simp))
  · intro a b c d hab hcd hca hcb hda hdb hf hf'
    have hf : ({a, b, c} : Finset (Fin n)) ∈ faces v y := hf
    have hf' : ({a, b, d} : Finset (Fin n)) ∈ faces v y := hf'
    obtain ⟨m, h1, h2⟩ := hsup _ hf
    obtain ⟨F, T⟩ := vtx_spec hf
    obtain ⟨F', T'⟩ := vtx_spec hf'
    set M := vtx v y {a, b, c}
    set M' := vtx v y {a, b, d}
    have t : ∀ i, i ∈ ({a, b, c} : Finset (Fin n)) ↔ ⟪M, v i⟫ = y i := fun i => by
      rw [← T, mem_tight]
    have t' : ∀ i, i ∈ ({a, b, d} : Finset (Fin n)) ↔ ⟪M', v i⟫ = y i := fun i => by
      rw [← T', mem_tight]
    have s1 : ⟪M', v c⟫ < y c := lt_of_le_of_ne (F' c) fun h => by
      have := (t' c).2 h; simp [hca, hcb, hcd] at this
    have s2 : ⟪M, v d⟫ < y d := lt_of_le_of_ne (F d) fun h => by
      have := (t d).2 h; simp [hda, hdb, hcd.symm] at this
    refine signed_nonneg (m := m) (w := M' - M) (t := 1) (li3 hab hcb.symm hca.symm (indep_face G hf))
      (li3 hab hdb.symm hda.symm (indep_face G hf')) (hv a) (hv b) (hv c) (hv d) one_pos
      (h1 a (by simp)) (h1 b (by simp)) (h1 c (by simp)) (h2 d) ?_ ?_ ?_ ?_
    · rw [inner_sub_left, (t a).1 (by simp), (t' a).1 (by simp), sub_self]
    · rw [inner_sub_left, (t b).1 (by simp), (t' b).1 (by simp), sub_self]
    · rw [inner_sub_left, (t c).1 (by simp)]; linarith
    · rw [inner_sub_left, (t' d).1 (by simp)]; linarith

end KeplerHand
