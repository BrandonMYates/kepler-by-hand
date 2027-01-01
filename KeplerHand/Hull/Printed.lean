module

public import KeplerHand.Defs

/-! Three statements printed in Chapters 1 and 2 that no later proof uses.
* `covers_iff_min`: Chapter 1, "Passing down by one neighbor", `min max v·vᵢ > .63`.
* `covers_iff_ball`: Chapter 1, the hull of the directions contains the closed ball of radius `.63`
  in its interior; by the nearest-point argument of the text.
* `gram_eq_area`, `height_circumradius`, `circumradius_formula`, `gram_formula`, `dot_lower`:
  Chapter 2 section 1, formula (1) from the volume and circumradius formulas. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
open Set Metric InnerProductGeometry
namespace KeplerHand
variable {n : ℕ}

/-- The larger dot of `v` with a direction. -/
noncomputable def maxDot (p : Fin n → V3) (v : V3) : ℝ := ⨆ i, ⟪v, dir p i⟫

private lemma le_maxDot (p : Fin n → V3) (v : V3) (i : Fin n) : ⟪v, dir p i⟫ ≤ maxDot p v :=
  le_ciSup (f := fun i => ⟪v, dir p i⟫) (Set.finite_range _).bddAbove i

private lemma exists_maxDot [Nonempty (Fin n)] (p : Fin n → V3) (v : V3) :
    ∃ i, ⟪v, dir p i⟫ = maxDot p v := exists_eq_ciSup_of_finite

private lemma continuous_maxDot [Nonempty (Fin n)] (p : Fin n → V3) : Continuous (maxDot p) := by
  have h : maxDot p = fun v => Finset.univ.sup' Finset.univ_nonempty fun i => ⟪v, dir p i⟫ := by
    funext v; rw [Finset.sup'_univ_eq_ciSup]; rfl
  rw [h]
  exact Continuous.finset_sup'_apply _ fun i _ => by fun_prop

private lemma sphere_nonempty : (sphere (0 : V3) 1).Nonempty :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The minimum over the unit sphere exists. -/
theorem exists_min [Nonempty (Fin n)] (p : Fin n → V3) :
    ∃ m, IsLeast (maxDot p '' sphere 0 1) m :=
  ((isCompact_sphere _ _).image (continuous_maxDot p)).exists_isLeast (sphere_nonempty.image _)

theorem Covers.nonempty {p : Fin n → V3} (h : Covers p) : Nonempty (Fin n) := by
  obtain ⟨v, hv⟩ := sphere_nonempty
  exact ⟨(h v (by simpa using hv)).choose⟩

/-- `min_{|v|=1} max_i v·vᵢ > .63`. -/
theorem covers_iff_min [Nonempty (Fin n)] (p : Fin n → V3) :
    Covers p ↔ ∃ m, IsLeast (maxDot p '' sphere 0 1) m ∧ 0.63 < m := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_min p
    refine ⟨m, hm, ?_⟩
    obtain ⟨v, hv, rfl⟩ := hm.1
    obtain ⟨i, hi⟩ := h v (by simpa using hv)
    exact hi.trans_le (le_maxDot p v i)
  · rintro ⟨m, hm, h⟩ v hv
    obtain ⟨i, hi⟩ := exists_maxDot p v
    exact ⟨i, by rw [hi]; exact h.trans_le (hm.2 ⟨v, by simpa using hv, rfl⟩)⟩

/-- A point of norm less than the minimum lies in the hull: otherwise the unit direction from its
nearest point in the hull would separate it. -/
private lemma ball_subset_hull {p : Fin n → V3} [Nonempty (Fin n)] {m : ℝ}
    (hm : IsLeast (maxDot p '' sphere 0 1) m) : ball 0 m ⊆ convexHull ℝ (range (dir p)) := by
  intro x hx
  by_contra hxK
  set K := convexHull ℝ (range (dir p)) with hK
  have hne : K.Nonempty := (range_nonempty _).convexHull
  have hc : IsCompact K := (finite_range _).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete
    (convex_convexHull ℝ _) x
  have hsep := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hy).1 hmin
  have h0 : x - y ≠ 0 := fun h => hxK (by rw [sub_eq_zero.1 h]; exact hy)
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 h0
  set u := ‖x - y‖⁻¹ • (x - y) with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  obtain ⟨i, hi⟩ := exists_maxDot p u
  have h1 : m ≤ ⟪u, dir p i⟫ := by rw [hi]; exact hm.2 ⟨u, by simpa using hun, rfl⟩
  have h2 : ⟪u, dir p i - y⟫ ≤ 0 := by
    rw [hu, inner_smul_left, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hpos).le
      (hsep _ (subset_convexHull ℝ _ (mem_range_self i)))
  have h3 : 0 < ⟪u, x - y⟫ := by
    rw [hu, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]; positivity
  have h4 := real_inner_le_norm u x
  rw [hun, one_mul] at h4
  rw [inner_sub_right] at h2 h3
  have := mem_ball_zero_iff.1 hx
  linarith

/-- "Equivalently the convex hull of the directions contains the closed ball of radius `.63` in
its interior." -/
theorem covers_iff_ball (p : Fin n → V3) :
    Covers p ↔ closedBall 0 0.63 ⊆ interior (convexHull ℝ (range (dir p))) := by
  constructor
  · intro h
    have := h.nonempty
    obtain ⟨m, hm, hlt⟩ := (covers_iff_min p).1 h
    exact (closedBall_subset_ball hlt).trans (interior_maximal (ball_subset_hull hm) isOpen_ball)
  · intro h v hv
    have hmem : (0.63 : ℝ) • v ∈ interior (convexHull ℝ (range (dir p))) := h (by
      rw [mem_closedBall_zero_iff, norm_smul, hv]; norm_num)
    obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hmem)
    have hin : (0.63 + ε / 2) • v ∈ convexHull ℝ (range (dir p)) := hb (by
      rw [mem_ball, dist_eq_norm, ← sub_smul, norm_smul, hv, Real.norm_eq_abs]
      rw [show (0.63 + ε / 2 - 0.63 : ℝ) = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    by_contra hno
    push Not at hno
    have hconv : Convex ℝ {w : V3 | ⟪v, w⟫ ≤ 0.63} :=
      convex_halfSpace_le (innerₛₗ ℝ v).isLinear _
    have hsub := convexHull_min (s := range (dir p)) (by rintro _ ⟨i, rfl⟩; exact hno i) hconv hin
    have hsub : ⟪v, (0.63 + ε / 2) • v⟫ ≤ 0.63 := hsub
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hv] at hsub
    linarith

/-! ### Formula (1) -/

/-- Planar area of the triangle `a b c`. -/
noncomputable def area (a b c : V3) : ℝ := ‖b - a‖ * ‖c - a‖ * Real.sin (angle (b - a) (c - a)) / 2

theorem area_nonneg (a b c : V3) : 0 ≤ area a b c := by
  have := sin_angle_nonneg (b - a) (c - a)
  unfold area; positivity

private lemma four_area_sq (a b c : V3) :
    4 * area a b c ^ 2 = ‖b - a‖ ^ 2 * ‖c - a‖ ^ 2 - ⟪b - a, c - a⟫ ^ 2 := by
  have h1 := cos_angle_mul_norm_mul_norm (b - a) (c - a)
  have h2 := Real.sin_sq_add_cos_sq (angle (b - a) (c - a))
  rw [← h1]; unfold area
  linear_combination ‖b - a‖ ^ 2 * ‖c - a‖ ^ 2 * h2

private lemma inner3 (x y : V3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- The determinant formula for volume, squared: `u, w` span a plane with unit normal `m`. -/
private lemma volume_sq {q u w m : V3} (hm : ⟪m, m⟫ = 1) (hu : ⟪m, u⟫ = 0) (hw : ⟪m, w⟫ = 0) :
    ⟪q, q⟫ * ⟪u, u⟫ * ⟪w, w⟫ + 2 * ⟪q, u⟫ * ⟪u, w⟫ * ⟪q, w⟫ - ⟪q, q⟫ * ⟪u, w⟫ ^ 2
      - ⟪u, u⟫ * ⟪q, w⟫ ^ 2 - ⟪w, w⟫ * ⟪q, u⟫ ^ 2
      = ⟪m, q⟫ ^ 2 * (⟪u, u⟫ * ⟪w, w⟫ - ⟪u, w⟫ ^ 2) := by
  -- `k = u × w`
  set k0 := u 1 * w 2 - u 2 * w 1 with h0
  set k1 := u 2 * w 0 - u 0 * w 2 with h1
  set k2 := u 0 * w 1 - u 1 * w 0 with h2
  set l := m 0 * k0 + m 1 * k1 + m 2 * k2 with hl
  simp only [inner3] at hm hu hw ⊢
  -- `k × m = 0`
  have c0 : k1 * m 2 = k2 * m 1 := by
    rw [h1, h2]; linear_combination w 0 * hu - u 0 * hw
  have c1 : k2 * m 0 = k0 * m 2 := by
    rw [h0, h2]; linear_combination w 1 * hu - u 1 * hw
  have c2 : k0 * m 1 = k1 * m 0 := by
    rw [h0, h1]; linear_combination w 2 * hu - u 2 * hw
  have e0 : k0 = l * m 0 := by
    rw [hl]; linear_combination -k0 * hm + m 1 * c2 - m 2 * c1
  have e1 : k1 = l * m 1 := by
    rw [hl]; linear_combination -k1 * hm + m 2 * c0 - m 0 * c2
  have e2 : k2 = l * m 2 := by
    rw [hl]; linear_combination -k2 * hm + m 0 * c1 - m 1 * c0
  have hvol : q 0 * k0 + q 1 * k1 + q 2 * k2 = l * (m 0 * q 0 + m 1 * q 1 + m 2 * q 2) := by
    rw [e0, e1, e2]; ring
  have harea : k0 ^ 2 + k1 ^ 2 + k2 ^ 2 = l ^ 2 := by
    rw [e0, e1, e2]; linear_combination l ^ 2 * hm
  have a1 : (q 0 * k0 + q 1 * k1 + q 2 * k2) ^ 2 =
      (m 0 * q 0 + m 1 * q 1 + m 2 * q 2) ^ 2 * (k0 ^ 2 + k1 ^ 2 + k2 ^ 2) := by
    rw [hvol, harea]; ring
  rw [h0, h1, h2] at a1
  linear_combination a1

section
variable {a b c m : V3} {h r : ℝ}

/-- `D = 4 h² Δ²`. -/
theorem gram_eq_area (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hm : ‖m‖ = 1)
    (h1 : ⟪m, a⟫ = h) (h2 : ⟪m, b⟫ = h) (h3 : ⟪m, c⟫ = h) :
    gramD ⟪b, c⟫ ⟪c, a⟫ ⟪a, b⟫ = 4 * h ^ 2 * area a b c ^ 2 := by
  have sq : ∀ x : V3, ‖x‖ = 1 → ⟪x, x⟫ = 1 := fun x hx => by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have H := volume_sq (q := a) (u := b - a) (w := c - a) (sq m hm)
    (by rw [inner_sub_right, h1, h2, sub_self]) (by rw [inner_sub_right, h1, h3, sub_self])
  have A := four_area_sq a b c
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at A
  rw [← A, h1] at H
  simp only [inner_sub_left, inner_sub_right, sq a ha, sq b hb, sq c hc, real_inner_comm a b,
    real_inner_comm a c, real_inner_comm b c] at H ⊢
  unfold gramD
  linear_combination H

/-- The foot `h m` of the perpendicular is at one distance `r` from the corners, `h² + r² = 1`. -/
theorem height_circumradius (ha : ‖a‖ = 1) (hm : ‖m‖ = 1) (h1 : ⟪m, a⟫ = h) :
    h ^ 2 + dist (h • m) a ^ 2 = 1 := by
  rw [dist_eq_norm, norm_sub_sq_real, inner_smul_left, conj_trivial, h1, norm_smul, hm, ha,
    Real.norm_eq_abs, mul_one, sq_abs]; ring

/-- The circumradius formula: the product of the sides is `4 r Δ`. -/
theorem circumradius_formula (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hm : ‖m‖ = 1)
    (h1 : ⟪m, a⟫ = h) (h2 : ⟪m, b⟫ = h) (h3 : ⟪m, c⟫ = h) (hr : dist (h • m) a = r) :
    ‖a - b‖ * ‖b - c‖ * ‖c - a‖ = 4 * r * area a b c := by
  have sq : ∀ x : V3, ‖x‖ = 1 → ⟪x, x⟫ = 1 := fun x hx => by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hr0 : 0 ≤ r := hr ▸ dist_nonneg
  have hr2 : h ^ 2 + r ^ 2 = 1 := hr ▸ height_circumradius ha hm h1
  refine (pow_left_inj₀ (by positivity)
    (mul_nonneg (by positivity) (area_nonneg a b c)) two_ne_zero).1 ?_
  have H := volume_sq (q := h • m - a) (u := b - a) (w := c - a) (sq m hm)
    (by rw [inner_sub_right, h1, h2, sub_self]) (by rw [inner_sub_right, h1, h3, sub_self])
  have A := four_area_sq a b c
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at A
  have h1' : ⟪a, m⟫ = h := by rw [real_inner_comm]; exact h1
  have e : (‖a - b‖ * ‖b - c‖ * ‖c - a‖) ^ 2 =
      ⟪a - b, a - b⟫ * ⟪b - c, b - c⟫ * ⟪c - a, c - a⟫ := by
    simp only [real_inner_self_eq_norm_sq]; ring
  have e' : (4 * r * area a b c) ^ 2 = 4 * r ^ 2 * (4 * area a b c ^ 2) := by ring
  rw [e, e', A, show r ^ 2 = 1 - h ^ 2 by linarith]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
    sq a ha, sq b hb, sq c hc, sq m hm, h1, h2, h3, h1', real_inner_comm a b,
    real_inner_comm a c, real_inner_comm b c] at H ⊢
  linear_combination (-4) * H

/-- Formula (1), `D = 2h²/(1-h²) ∏ (1 - tᵢ)`, from the last three statements. -/
theorem gram_formula (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hm : ‖m‖ = 1)
    (h1 : ⟪m, a⟫ = h) (h2 : ⟪m, b⟫ = h) (h3 : ⟪m, c⟫ = h) (hh : h ^ 2 < 1) :
    gramD ⟪b, c⟫ ⟪c, a⟫ ⟪a, b⟫ =
      2 * h ^ 2 / (1 - h ^ 2) * ((1 - ⟪b, c⟫) * (1 - ⟪c, a⟫) * (1 - ⟪a, b⟫)) := by
  have hD := gram_eq_area ha hb hc hm h1 h2 h3
  have hr := height_circumradius ha hm h1
  have hC := circumradius_formula ha hb hc hm h1 h2 h3 rfl
  have side : ∀ x y : V3, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by
    intro x y hx hy; rw [norm_sub_sq_real, hx, hy]; ring
  have hC2 := congrArg (· ^ 2) hC
  simp only [mul_pow, side a b ha hb, side b c hb hc, side c a hc ha] at hC2
  rw [div_mul_eq_mul_div, eq_div_iff (by linarith), hD]
  linear_combination (-4 * h ^ 2 * area a b c ^ 2) * hr - h ^ 2 / 4 * hC2

/-- The lower dot bound, from `|vⱼ - vₖ| ≤ 2r`. -/
theorem dot_lower (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hm : ‖m‖ = 1) (h1 : ⟪m, a⟫ = h)
    (h2 : ⟪m, b⟫ = h) (hh : 0.63 < h) : -0.207 < ⟪a, b⟫ := by
  have ea := height_circumradius ha hm h1
  have eb := height_circumradius hb hm h2
  have hab : ‖a - b‖ ^ 2 = 2 - 2 * ⟪a, b⟫ := by rw [norm_sub_sq_real, ha, hb]; ring
  have tri := dist_triangle_left a b (h • m)
  rw [dist_eq_norm a b] at tri
  have := norm_nonneg (a - b)
  have := sq_nonneg (dist (h • m) a - dist (h • m) b)
  nlinarith
end

end KeplerHand
