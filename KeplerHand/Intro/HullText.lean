module

public import KeplerHand.Hull
public import KeplerHand.Hull.Printed

/-! Section 2.1, "The triangulation": the claims of that paragraph, for the triangulation used in
the proof. The triangles are chosen by a small tilt of the support values (Hull.lean, see
issues/Hull.md) instead of by diagonals of the flat faces; every statement below is about the
convex hull of the directions themselves.

* `dirs_distinct`, `extreme_points`: the directions are distinct, and they are the vertices of the hull.
* `plane_circle`: a plane meets the sphere in a circle.
* `Paragraph`, `hull_paragraph`: the triangles make up the boundary of the hull; two of them meet in
  the hull of their common vertices; every edge lies in two of them, on opposite sides of the
  plane through the edge and the origin; no plane of a triangle contains the origin; every plane of a triangle
  supports the hull; the counts.
* `radial`: radial projection is a homeomorphism from the boundary of the hull to the sphere. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory
namespace KeplerHand.HullText
open Hull

/-- `hullTriExists` with the construction kept: the same proof as in Hull.lean. -/
theorem exists_gen : ∀ (n : ℕ) (p : Fin n → V3), IsLocal p → Covers p →
    ∃ (y : Fin n → ℝ) (G : Gen (dir p) y), IsHullTri p (tri G) := by
  classical
  intro n p hp hcov
  set v : Fin n → V3 := dir p with hvd
  have hpos : ∀ i, 0 < ‖p i‖ := fun i => by linarith [hp.one_le i]
  have hv : ∀ i, ‖v i‖ = 1 := fun i => by
    rw [hvd, dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i).ne']
  have hinj : ∀ i j, i ≠ j → v i ≠ v j := by
    intro i j hij h
    have h1 := hp.sep i j hij
    have e : ∀ i, p i = ‖p i‖ • v i := fun i => by
      rw [hvd, dir, smul_smul, mul_inv_cancel₀ (hpos i).ne', one_smul]
    rw [e i, e j, h, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs] at h1
    have : |‖p i‖ - ‖p j‖| ≤ 0.26 := by
      rw [abs_le]
      constructor <;> linarith [hp.one_le i, hp.le i, hp.one_le j, hp.le j]
    linarith
  have hlt : ∀ i j, i ≠ j → ⟪v i, v j⟫ < 1 := fun i j hij => by
    have h := norm_pos_iff.2 (sub_ne_zero.2 (hinj i j hij))
    have h2 := norm_sub_sq_real (v i) (v j)
    rw [hv, hv] at h2
    have := pow_pos h 2
    linarith
  -- choose the perturbation
  have E1 : ∀ᶠ y : Fin n → ℝ in 𝓝 (fun _ => 1), ∀ i, 0 < y i ∧ y i < 2 := by
    refine Filter.eventually_all.2 fun i => ?_
    have h := (continuous_apply (A := fun _ : Fin n => ℝ) i).tendsto (fun _ => 1)
    exact (h.eventually (eventually_gt_nhds one_pos)).and
      (h.eventually (eventually_lt_nhds one_lt_two))
  have E2 : ∀ᶠ y : Fin n → ℝ in 𝓝 (fun _ => 1), ∀ i j, i ≠ j → y i * ⟪v i, v j⟫ < y j := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · have hc : Continuous fun y : Fin n → ℝ => y j - y i * ⟪v i, v j⟫ := by fun_prop
      have := (hc.tendsto (fun _ => 1)).eventually
        (eventually_gt_nhds (b := 0) (by simpa using hlt i j hij))
      filter_upwards [this] with y hy _ using by linarith
  have E3 : ∀ᶠ y : Fin n → ℝ in 𝓝 (fun _ => 1), ∀ f : Finset (Fin n),
      LinearIndepOn ℝ v (f : Set (Fin n)) → f.card = 3 → (∃ m, Feas v y m ∧ tight v y m = f) →
      ∃ m₁ : V3, (∀ i ∈ f, ⟪m₁, v i⟫ = 1) ∧ ∀ i, ⟪m₁, v i⟫ ≤ 1 := by
    refine Filter.eventually_all.2 fun f => ?_
    by_cases hf : LinearIndepOn ℝ v (f : Set (Fin n)) ∧ f.card = 3
    · obtain ⟨m₁, h1, h2⟩ := near_support hf.1 hf.2
      filter_upwards [h2] with y hy _ _ hm
      obtain ⟨m, hm, rfl⟩ := hm
      exact ⟨m₁, h1, hy m (fun i hi => mem_tight.1 hi) hm⟩
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hf
  obtain ⟨y, hI, ⟨hy1, hy2⟩, hy3⟩ :=
    ((mem_closure_iff_frequently.1 (Measure.dense_of_ae (ae_indep v) (fun _ => 1))).and_eventually
      ((E1.and E2).and E3)).exists
  have G : Gen v y := by
    refine ⟨⟨4, fun m hm => ?_⟩, hI, fun i => ⟨y i • v i, fun j => ?_, ?_⟩,
      ⟨0, fun i => by rw [inner_zero_left]; exact (hy1 i).1.le⟩⟩
    · by_cases h0 : m = 0
      · rw [h0, norm_zero]; norm_num
      · have hm0 : 0 < ‖m‖ := norm_pos_iff.2 h0
        obtain ⟨i, hi⟩ := hcov (‖m‖⁻¹ • m) (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne'])
        rw [inner_smul_left, conj_trivial, lt_inv_mul_iff₀ hm0] at hi
        have := hm i
        have := (hy1 i).2
        linarith
    · rw [inner_smul_left, conj_trivial]
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, hv]; simp
      · exact (hy2 i j hij).le
    · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hv]; simp
  have hsup : ∀ f ∈ faces v y, ∃ m₁ : V3, (∀ i ∈ f, ⟪m₁, v i⟫ = 1) ∧ ∀ i, ⟪m₁, v i⟫ ≤ 1 :=
    fun f hf => hy3 f (indep_face G hf) (card3 hf) (exists_vtx hf)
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
  refine ⟨y, G, hsupport, ?_, fun x => angle_sum G hv x, ?_⟩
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

variable {n : ℕ} {p : Fin n → V3}

lemma norm_dir (hp : IsLocal p) (i : Fin n) : ‖dir p i‖ = 1 := by
  have : 0 < ‖p i‖ := by linarith [hp.one_le i]
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']

/-- "The directions are distinct because all pair dots are less than `.686`" (at most, by
`HarmonicPrinted.geometry`). -/
theorem dirs_distinct (hp : IsLocal p) (h : ∀ i j, i ≠ j → dot p i j ≤ 0.686) :
    Function.Injective (dir p) := by
  intro i j hij
  by_contra hne
  have := h i j hne
  rw [dot, hij, real_inner_self_eq_norm_sq, norm_dir hp] at this
  norm_num at this

/-- the convex hull of the directions -/
noncomputable def hull (p : Fin n → V3) : Set V3 := convexHull ℝ (Set.range (dir p))

/-- "A point of the unit sphere is not a convex combination of other points of the sphere." -/
theorem not_mem_hull_others {s : Set V3} (hs : s ⊆ Metric.sphere 0 1) {x : V3} (hx : ‖x‖ = 1)
    (hxs : x ∉ s) : x ∉ convexHull ℝ s := by
  intro h
  have hb : convexHull ℝ s ⊆ {y | ⟪x, y⟫ < 1} := by
    refine convexHull_min (fun y hy => ?_) ?_
    · have hy1 : ‖y‖ = 1 := by simpa using hs hy
      have h1 : ⟪x, y⟫ ≤ 1 := by have := real_inner_le_norm x y; rwa [hx, hy1, one_mul] at this
      refine lt_of_le_of_ne h1 fun e => hxs ?_
      rw [(inner_eq_one_iff_of_norm_eq_one hx hy1).1 e]; exact hy
    · exact convex_halfSpace_lt (innerSL ℝ x).isBoundedLinearMap.toIsLinearMap 1
  have := hb h
  simp only [Set.mem_ofPred_eq, real_inner_self_eq_norm_sq, hx] at this
  norm_num at this

/-- "the vertices of the hull are exactly the `n` directions" -/
theorem extreme_points (hp : IsLocal p) : (hull p).extremePoints ℝ = Set.range (dir p) := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨i, rfl⟩
  have hsub : hull p ⊆ Metric.closedBall 0 1 := convexHull_min
    (by rintro _ ⟨j, rfl⟩; simp [norm_dir hp]) (convex_closedBall _ _)
  refine inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, ?_⟩
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  simp [norm_dir hp]

/-- "A supporting plane meets the sphere in a circle": center `h m`, radius `√(1-h²)`. -/
theorem plane_circle {m x : V3} {h : ℝ} (hm : ‖m‖ = 1) (h1 : ⟪m, x⟫ = h) (h0 : |h| ≤ 1) :
    ‖x‖ = 1 ↔ dist x (h • m) = √(1 - h ^ 2) := by
  have e : dist x (h • m) ^ 2 = ‖x‖ ^ 2 - h ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, inner_smul_right, real_inner_comm, h1, norm_smul, hm,
      Real.norm_eq_abs, mul_one, sq_abs]; ring
  have hh : 0 ≤ 1 - h ^ 2 := by nlinarith [sq_abs h, abs_nonneg h]
  constructor
  · intro hx
    rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := h • m)), e, hx]; norm_num
  · intro hd
    rw [hd, Real.sq_sqrt hh] at e
    have : ‖x‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg x]

/-- "The three vertices of each triangle lie in an open hemisphere and on a small circle of angular
radius less than `arccos(.63)`." -/
theorem small_circle {T : SphereTri n} (hp : IsLocal p) (hT : IsHullTri p T) {f} (hf : f ∈ T.faces) :
    ∃ m : V3, ‖m‖ = 1 ∧ ∃ r < Real.arccos 0.63, ∀ i ∈ f, 0 < ⟪m, dir p i⟫ ∧
      InnerProductGeometry.angle m (dir p i) = r := by
  obtain ⟨m, h, hm, hh, h1, -⟩ := hT.support f hf
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (by rw [T.card_face f hf]; norm_num : 0 < f.card)
  have hle : h ≤ 1 := by
    have := real_inner_le_norm m (dir p j)
    rwa [h1 j hj, hm, norm_dir hp, one_mul] at this
  refine ⟨m, hm, Real.arccos h, Real.arccos_lt_arccos (by norm_num) hh hle, fun i hi => ⟨?_, ?_⟩⟩
  · rw [h1 i hi]; linarith
  · rw [InnerProductGeometry.angle, h1 i hi, hm, norm_dir hp]; norm_num

/-! ### The triangles -/

/-- The geometric claims of the paragraph for a triangulation `T`. -/
structure Paragraph (p : Fin n → V3) (T : SphereTri n) : Prop where
  /-- the triangles make up the boundary of the hull -/
  cover : frontier (hull p) = ⋃ f ∈ T.faces, convexHull ℝ (dir p '' (f : Set (Fin n)))
  /-- two of them meet in the hull of their common vertices: an edge, a vertex or nothing -/
  meet : ∀ f ∈ T.faces, ∀ g ∈ T.faces, convexHull ℝ (dir p '' (f : Set (Fin n))) ∩
    convexHull ℝ (dir p '' (g : Set (Fin n))) = convexHull ℝ (dir p '' ((f ∩ g : Finset (Fin n)) : Set (Fin n)))
  /-- "every edge lies in exactly two of them" -/
  edge_two : ∀ f ∈ T.faces, ∀ e ⊆ f, e.card = 2 → (T.faces.filter (e ⊆ ·)).card = 2
  /-- "No plane of a triangle contains the origin": the three directions are independent, so "the
  third vertex of a triangle is off the plane through an edge and the origin" -/
  indep : ∀ f ∈ T.faces, LinearIndepOn ℝ (dir p) (f : Set (Fin n))
  /-- the two triangles on an edge "lie on opposite sides" of the plane through it and the origin -/
  opposite : ∀ a b c d, c ≠ d → c ≠ a → c ≠ b → d ≠ a → d ≠ b → {a, b, c} ∈ T.faces →
    {a, b, d} ∈ T.faces → ∃ w : V3, ⟪w, dir p a⟫ = 0 ∧ ⟪w, dir p b⟫ = 0 ∧ 0 < ⟪w, dir p c⟫ ∧
      ⟪w, dir p d⟫ < 0
  /-- "The plane of each triangle is a supporting plane of the hull, also when two neighboring
  triangles are coplanar." -/
  support : ∀ f ∈ T.faces, ∃ (m : V3) (h : ℝ), ‖m‖ = 1 ∧ 0.63 < h ∧ (∀ i ∈ f, ⟪m, dir p i⟫ = h) ∧
    ∀ x ∈ hull p, ⟪m, x⟫ ≤ h
  /-- "`f = 2n - 4`" -/
  count : T.faces.card = 2 * n - 4

section
variable {v : Fin n → V3} {y : Fin n → ℝ}

/-- a point with nonnegative coefficients in two faces has them on the common vertices only -/
lemma common (G : Gen v y) {f g : Finset (Fin n)} (hf : f ∈ faces v y) (hg : g ∈ faces v y)
    {k l : Fin n → ℝ} (hk : ∀ i ∈ f, 0 ≤ k i) (hl : ∀ i ∈ g, 0 ≤ l i)
    (h : ∑ i ∈ f, k i • v i = ∑ i ∈ g, l i • v i) : ∀ i ∈ f, i ∉ g → k i = 0 := by
  obtain ⟨F, T⟩ := vtx_spec hf
  obtain ⟨F', T'⟩ := vtx_spec hg
  set M := vtx v y f
  set M' := vtx v y g
  have a : ∑ i ∈ g, l i * ⟪M, v i⟫ ≤ ∑ i ∈ g, l i * y i :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (F i) (hl i hi)
  have e : ∀ m : V3, ∑ i ∈ f, k i * ⟪m, v i⟫ = ∑ i ∈ g, l i * ⟪m, v i⟫ := fun m => by
    have := congrArg (fun x => ⟪m, x⟫) h
    simpa only [inner_sum, inner_smul_right] using this
  have e1 : ∑ i ∈ f, k i * ⟪M, v i⟫ = ∑ i ∈ f, k i * y i :=
    Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 (T ▸ hi : i ∈ tight v y M)]
  have e2 : ∑ i ∈ g, l i * ⟪M', v i⟫ = ∑ i ∈ g, l i * y i :=
    Finset.sum_congr rfl fun i hi => by rw [mem_tight.1 (T' ▸ hi : i ∈ tight v y M')]
  have key : ∑ i ∈ f, k i * (y i - ⟪M', v i⟫) = 0 := by
    apply le_antisymm
    · simp only [mul_sub, Finset.sum_sub_distrib]
      rw [e M', e2, ← e1, e M]; linarith
    · exact Finset.sum_nonneg fun i hi => mul_nonneg (hk i hi) (sub_nonneg.2 (F' i))
  intro i hi hig
  have := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (hk i hi) (sub_nonneg.2 (F' i)))).1 key i hi
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd (T' ▸ mem_tight.2 (by linarith) : i ∈ g) hig

/-- every point lies in the cone over some face -/
lemma exists_cone (G : Gen v y) (x : V3) : ∃ f ∈ faces v y, ∃ k : Fin n → ℝ,
    (∀ i ∈ f, 0 ≤ k i) ∧ x = ∑ i ∈ f, k i • v i := by
  obtain ⟨m0, hm0⟩ := G.ne
  obtain ⟨m, hF, -, h3, hpos⟩ := exists_top G x (s := ∅) ⟨m0, hm0, Finset.empty_subset _⟩
  obtain ⟨k, hk⟩ := exists_comb (G.indep m) h3 x
  exact ⟨_, mem_faces.2 ⟨h3, m, hF, rfl⟩, k, fun i hi => hpos k hk i hi (by simp), hk⟩

lemma mem_hull_image {f : Finset (Fin n)} {x : V3} :
    x ∈ convexHull ℝ (v '' (f : Set (Fin n))) ↔
      ∃ k : Fin n → ℝ, (∀ i ∈ f, 0 ≤ k i) ∧ ∑ i ∈ f, k i = 1 ∧ x = ∑ i ∈ f, k i • v i := by
  classical
  constructor
  · intro h
    refine convexHull_min (t := {x | ∃ k : Fin n → ℝ, (∀ i ∈ f, 0 ≤ k i) ∧ ∑ i ∈ f, k i = 1 ∧
      x = ∑ i ∈ f, k i • v i}) ?_ ?_ h
    · rintro _ ⟨i, hi, rfl⟩
      have hi : i ∈ f := hi
      refine ⟨fun j => if j = i then 1 else 0, fun j _ => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
      · simp [hi]
      · simp [ite_smul, hi]
    · rintro x ⟨k, k0, k1, rfl⟩ z ⟨l, l0, l1, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * k i + b * l i, fun i hi => ?_, ?_, ?_⟩
      · have := k0 i hi; have := l0 i hi; positivity
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, k1, l1]; linarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro ⟨k, k0, k1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem k0 k1
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
end

lemma zero_interior (hp : IsLocal p) (hc : Covers p) : (0 : V3) ∈ interior (hull p) := by
  have h := (covers_iff_ball p).1 hc
  exact h (by simp; norm_num)

/-- **The paragraph "The triangulation"**, for the triangulation used in the proof. -/
theorem hull_paragraph (hp : IsLocal p) (hc : Covers p) :
    ∃ T : SphereTri n, IsHullTri p T ∧ Paragraph p T := by
  classical
  obtain ⟨y, G, hT⟩ := exists_gen n p hp hc
  have hsup : ∀ f ∈ faces (dir p) y, ∃ (m : V3) (h : ℝ), ‖m‖ = 1 ∧ 0.63 < h ∧
      (∀ i ∈ f, ⟪m, dir p i⟫ = h) ∧ ∀ x ∈ hull p, ⟪m, x⟫ ≤ h := by
    intro f hf
    obtain ⟨m, h, hm, hh, h1, h2⟩ := hT.support f hf
    refine ⟨m, h, hm, hh, h1, fun x hx => ?_⟩
    have : hull p ⊆ {x | ⟪m, x⟫ ≤ h} := convexHull_min
      (by rintro _ ⟨i, rfl⟩; exact h2 i)
      (convex_halfSpace_le (innerSL ℝ m).isBoundedLinearMap.toIsLinearMap h)
    exact this hx
  have himg : ∀ f : Finset (Fin n), convexHull ℝ (dir p '' (f : Set (Fin n))) ⊆ hull p :=
    fun f => convexHull_mono (Set.image_subset_range _ _)
  have hclosed : IsClosed (hull p) := (Set.finite_range _).isCompact_convexHull ℝ |>.isClosed
  refine ⟨tri G, hT, ?_, ?_, (tri G).edge_two, fun f hf => indep_face G hf, ?_, hsup, ?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      have hxh : x ∈ hull p := hclosed.frontier_subset hx
      obtain ⟨f, hf, k, k0, hk⟩ := exists_cone G x
      obtain ⟨m, h, hm, hh, h1, h2⟩ := hsup f hf
      have hs : ⟪m, x⟫ = h * ∑ i ∈ f, k i := by
        rw [hk, inner_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [inner_smul_right, h1 i hi]; ring
      have hle : ∑ i ∈ f, k i ≤ 1 := by
        have := h2 x hxh
        rw [hs] at this
        nlinarith
      have h1' : ∑ i ∈ f, k i = 1 := by
        by_contra hne
        have hlt : ∑ i ∈ f, k i < 1 := lt_of_le_of_ne hle hne
        set s := ∑ i ∈ f, k i with hsdef
        have hs0 : 0 ≤ s := Finset.sum_nonneg k0
        -- then `x` is a proper multiple of a point of the hull, hence interior
        have hz : ∃ z ∈ hull p, x = s • z := by
          rcases eq_or_lt_of_le hs0 with h0 | h0
          · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg k0).1 (hsdef ▸ h0.symm)
            refine ⟨0, interior_subset (zero_interior hp hc), ?_⟩
            rw [smul_zero, hk]
            exact Finset.sum_eq_zero fun i hi => by rw [hk0 i hi, zero_smul]
          · refine ⟨s⁻¹ • x, himg f (mem_hull_image.2 ⟨fun i => s⁻¹ * k i, fun i hi => ?_, ?_, ?_⟩), ?_⟩
            · exact mul_nonneg (inv_nonneg.2 hs0) (k0 i hi)
            · rw [← Finset.mul_sum, inv_mul_cancel₀ h0.ne']
            · rw [hk, Finset.smul_sum]; simp only [smul_smul]
            · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
        obtain ⟨z, hz, rfl⟩ := hz
        have := (convex_convexHull ℝ (Set.range (dir p))).combo_interior_closure_subset_interior
          (a := 1 - s) (b := s) (by linarith) hs0 (by ring)
          (Set.add_mem_add (Set.smul_mem_smul_set (zero_interior hp hc))
            (Set.smul_mem_smul_set (subset_closure hz)))
        rw [smul_zero, zero_add] at this
        exact hx.2 this
      exact Set.mem_biUnion hf (mem_hull_image.2 ⟨k, k0, h1', hk⟩)
    · intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨f, hf, hx⟩ := hx
      obtain ⟨m, h, hm, hh, h1, h2⟩ := hsup f hf
      have hxh := himg f hx
      obtain ⟨k, k0, k1, hk⟩ := mem_hull_image.1 hx
      have hs : ⟪m, x⟫ = h := by
        rw [hk, inner_sum]
        rw [Finset.sum_congr rfl fun i hi => show ⟪m, k i • dir p i⟫ = k i * h by
          rw [inner_smul_right, h1 i hi], ← Finset.sum_mul, k1, one_mul]
      refine ⟨subset_closure hxh, fun hin => ?_⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hin
      obtain ⟨ε, hε, hb⟩ := hin
      have := h2 (x + (ε / 2) • m) (hb (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hm, Real.norm_eq_abs,
          abs_of_pos (by linarith)]; linarith))
      rw [inner_add_right, inner_smul_right, hs, real_inner_self_eq_norm_sq, hm] at this
      linarith
  · intro f hf g hg
    apply Set.Subset.antisymm
    · rintro x ⟨hxf, hxg⟩
      obtain ⟨k, k0, k1, hk⟩ := mem_hull_image.1 hxf
      obtain ⟨l, l0, l1, hl⟩ := mem_hull_image.1 hxg
      have h0 := common G hf hg k0 l0 (hk.symm.trans hl)
      refine mem_hull_image.2 ⟨k, fun i hi => k0 i (Finset.mem_inter.1 hi).1, ?_, ?_⟩
      · rw [← k1]
        exact Finset.sum_subset Finset.inter_subset_left fun i hi hni =>
          h0 i hi fun h => hni (Finset.mem_inter.2 ⟨hi, h⟩)
      · rw [hk]
        exact (Finset.sum_subset Finset.inter_subset_left fun i hi hni => by
          rw [h0 i hi fun h => hni (Finset.mem_inter.2 ⟨hi, h⟩), zero_smul]).symm
    · refine Set.subset_inter (convexHull_mono (Set.image_mono ?_))
        (convexHull_mono (Set.image_mono ?_))
      · exact_mod_cast Finset.inter_subset_left
      · exact_mod_cast Finset.inter_subset_right
  · intro a b c d hcd hca hcb hda hdb hf hf'
    have hf : ({a, b, c} : Finset (Fin n)) ∈ faces (dir p) y := hf
    have hf' : ({a, b, d} : Finset (Fin n)) ∈ faces (dir p) y := hf'
    obtain ⟨F, T⟩ := vtx_spec hf
    obtain ⟨F', T'⟩ := vtx_spec hf'
    set M := vtx (dir p) y {a, b, c}
    set M' := vtx (dir p) y {a, b, d}
    have t : ∀ i, i ∈ ({a, b, c} : Finset (Fin n)) ↔ ⟪M, dir p i⟫ = y i := fun i => by
      rw [← T, mem_tight]
    have t' : ∀ i, i ∈ ({a, b, d} : Finset (Fin n)) ↔ ⟪M', dir p i⟫ = y i := fun i => by
      rw [← T', mem_tight]
    have s1 : ⟪M', dir p c⟫ < y c := lt_of_le_of_ne (F' c) fun h => by
      have := (t' c).2 h; simp [hca, hcb, hcd] at this
    have s2 : ⟪M, dir p d⟫ < y d := lt_of_le_of_ne (F d) fun h => by
      have := (t d).2 h; simp [hda, hdb, hcd.symm] at this
    refine ⟨M - M', ?_, ?_, ?_, ?_⟩
    · rw [inner_sub_left, (t a).1 (by simp), (t' a).1 (by simp), sub_self]
    · rw [inner_sub_left, (t b).1 (by simp), (t' b).1 (by simp), sub_self]
    · rw [inner_sub_left, (t c).1 (by simp)]; linarith
    · rw [inner_sub_left, (t' d).1 (by simp)]; linarith
  · have := (tri G).card_faces; omega

/-! ### Radial projection -/

/-- "radial projection maps the boundary homeomorphically to the sphere" -/
theorem radial (hp : IsLocal p) (hc : Covers p) :
    ∃ e : frontier (hull p) ≃ₜ Metric.sphere (0 : V3) 1, ∀ x, (e x : V3) = ‖(x : V3)‖⁻¹ • (x : V3) := by
  set K := hull p with hK
  have hKc : IsCompact K := (Set.finite_range _).isCompact_convexHull ℝ
  have hconv : Convex ℝ K := convex_convexHull ℝ _
  have h0 : (0 : V3) ∈ interior K := zero_interior hp hc
  have hnb : K ∈ 𝓝 (0 : V3) := mem_interior_iff_mem_nhds.1 h0
  have hcl : closure K = K := hKc.isClosed.closure_eq
  have hne : ∀ x ∈ frontier K, x ≠ 0 := fun x hx h => hx.2 (h ▸ h0)
  have hgauge : ∀ x, x ∈ frontier K ↔ gauge K x = 1 := fun x =>
    (gauge_eq_one_iff_mem_frontier hconv hnb).symm
  let f : frontier K → Metric.sphere (0 : V3) 1 := fun x => ⟨‖(x : V3)‖⁻¹ • (x : V3), by
    have := norm_pos_iff.2 (hne x x.2)
    simp [norm_smul, inv_mul_cancel₀ this.ne']⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x x.2)).smul
      continuous_subtype_val
  have hinj : Function.Injective f := by
    intro x z h
    have h : ‖(x : V3)‖⁻¹ • (x : V3) = ‖(z : V3)‖⁻¹ • (z : V3) := congrArg Subtype.val h
    have hx := norm_pos_iff.2 (hne x x.2)
    have hz := norm_pos_iff.2 (hne z z.2)
    have g := congrArg (gauge K) h
    rw [gauge_smul_of_nonneg (inv_nonneg.2 hx.le), gauge_smul_of_nonneg (inv_nonneg.2 hz.le),
      (hgauge x).1 x.2, (hgauge z).1 z.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at g
    rw [g] at h
    exact Subtype.ext (smul_right_injective V3 (inv_pos.2 hz).ne' h)
  have hsurj : Function.Surjective f := by
    intro w
    have hw : ‖(w : V3)‖ = 1 := by simpa using w.2
    have hw0 : (w : V3) ≠ 0 := norm_pos_iff.1 (by rw [hw]; norm_num)
    have hg : 0 < gauge K (w : V3) :=
      (gauge_pos (absorbent_nhds_zero hnb) ((NormedSpace.isVonNBounded_iff ℝ).2 hKc.isBounded)).2 hw0
    refine ⟨⟨(gauge K (w : V3))⁻¹ • (w : V3), (hgauge _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [gauge_smul_of_nonneg (inv_nonneg.2 hg.le), smul_eq_mul, inv_mul_cancel₀ hg.ne']
    · simp only [f]
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg), smul_smul, inv_inv,
        mul_inv_cancel₀ hg.ne', one_smul]
  haveI : CompactSpace (frontier K) :=
    isCompact_iff_compactSpace.1 (hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset)
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun x => rfl⟩

end KeplerHand.HullText
