module

public import KeplerHand.Hull.Triangulation
public import KeplerHand.Hull.Printed
public import KeplerHand.Trig.Signed
public import KeplerHand.Trig.Bounds

/-! Section 2.1 "The signed angle": the printed statements that no later proof uses in this form.
* `side_length`: the chord sides are `√(2(1-tᵢ))`; `side_le`: `|vⱼ-vₖ| ≤ 2r`.
* `small_circle`: the corners of a triangle are in an open hemisphere, on a circle of angular radius
  `< arccos .63`.
* `formula21`, `formula21_const`: formula (2.1) on every triangle; `dot_686`: `tᵢ < .686`.
* `proj_inner`, `proj_area`, `triple_eq`, `cos_sin_angle`: the projections perpendicular to `vᵢ`,
  the parallelogram, the triple product, and the angle between them.
* `deriv_opposite`, `deriv_adjacent`: the two derivatives as displayed.
* `coef_antitone`, `coef_range`, `contact_convex`, `contact_chord`, `contact_partial_le`: the reasons
  given for the elementary bounds on the contact dot. -/

@[expose] public section

open scoped RealInnerProductSpace
open Real InnerProductGeometry
namespace KeplerHand.Sec21
variable {a b c m u v w : V3} {h : ℝ}

theorem side_length (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ‖v - w‖ = √(2 * (1 - ⟪v, w⟫)) := by
  rw [← Real.sqrt_sq (norm_nonneg (v - w)), norm_sub_sq_real, hv, hw]; congr 1; ring

/-- `|vⱼ - vₖ| ≤ 2r`, `r = √(1-h²)` the circumradius. -/
theorem side_le (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hm : ‖m‖ = 1) (h1 : ⟪m, v⟫ = h) (h2 : ⟪m, w⟫ = h) :
    dist (h • m) v = √(1 - h ^ 2) ∧ ‖v - w‖ ≤ 2 * √(1 - h ^ 2) := by
  have key : ∀ x : V3, ‖x‖ = 1 → ⟪m, x⟫ = h → dist (h • m) x = √(1 - h ^ 2) := fun x hx h1 => by
    rw [← height_circumradius hx hm h1, add_sub_cancel_left, Real.sqrt_sq dist_nonneg]
  refine ⟨key v hv h1, ?_⟩
  have := dist_triangle_left v w (h • m)
  rw [key v hv h1, key w hw h2, dist_eq_norm] at this
  linarith

/-- The corners of a triangle lie in an open hemisphere and on a small circle of angular radius less
than `arccos .63`. -/
theorem small_circle {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p) (H : IsHullTri p T)
    {f : Finset (Fin n)} (hf : f ∈ T.faces) : ∃ m : V3, ‖m‖ = 1 ∧ (∀ i ∈ f, 0 < ⟪m, dir p i⟫) ∧
      ∃ ρ < arccos 0.63, ∀ i ∈ f, angle m (dir p i) = ρ := by
  obtain ⟨m, h, hm, hh, h1, -⟩ := H.support f hf
  have hu : ∀ i, ‖dir p i‖ = 1 := fun i => by
    have hpos : 0 < ‖p i‖ := by linarith [hp.one_le i]
    rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (by rw [T.card_face f hf]; norm_num : 0 < f.card)
  have hh1 : h ≤ 1 := by
    have := real_inner_le_norm m (dir p j)
    rw [hm, hu, h1 j hj] at this; linarith
  refine ⟨m, hm, fun i hi => by rw [h1 i hi]; linarith, arccos h,
    arccos_lt_arccos (by norm_num) hh hh1, fun i hi => ?_⟩
  unfold angle; rw [hm, hu, h1 i hi, mul_one, div_one]

/-! ### Formula (2.1) -/

/-- `2h²/(1-h²) > 1.316` for `h > .63`. -/
theorem formula21_const (h1 : 0.63 < h) (h2 : h ^ 2 < 1) : 1.316 < 2 * h ^ 2 / (1 - h ^ 2) := by
  rw [lt_div_iff₀ (by linarith)]; nlinarith

/-- All pair dots of a configuration are less than `.686`. -/
theorem dot_686 {n : ℕ} {p : Fin n → V3} (hp : IsLocal p) {i j : Fin n} (hij : i ≠ j) :
    dot p i j < 0.686 := by
  have h1 := dotLeContact n p hp i j hij
  have h2 := (contactBounds (lift p i) (lift p j) (sub_nonneg.2 (hp.one_le i))
    (by have := hp.le i; unfold lift; linarith) (sub_nonneg.2 (hp.one_le j))
    (by have := hp.le j; unfold lift; linarith)).2.2.2.2.2
  exact h1.trans_lt h2

/-- **Formula (2.1)** on every triangle of the triangulated hull, `h` the height of its plane. -/
theorem formula21 {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p) (H : IsHullTri p T)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hf : {i, j, k} ∈ T.faces) :
    let t₁ := dot p j k; let t₂ := dot p k i; let t₃ := dot p i j
    ∃ h, 0.63 < h ∧ h < 1 ∧
      gramD t₁ t₂ t₃ = 2 * h ^ 2 / (1 - h ^ 2) * ((1 - t₁) * (1 - t₂) * (1 - t₃)) ∧
      gramD t₁ t₂ t₃ = 4 * h ^ 2 * area (dir p i) (dir p j) (dir p k) ^ 2 ∧
      1.316 * ((1 - t₁) * (1 - t₂) * (1 - t₃)) < gramD t₁ t₂ t₃ ∧
      (-0.207 < t₁ ∧ t₁ < 0.686) ∧ (-0.207 < t₂ ∧ t₂ < 0.686) ∧ (-0.207 < t₃ ∧ t₃ < 0.686) := by
  intro t₁ t₂ t₃
  obtain ⟨m, h, hm, hh, h1, -⟩ := H.support _ hf
  have hu : ∀ i, ‖dir p i‖ = 1 := fun i => by
    have hpos : 0 < ‖p i‖ := by linarith [hp.one_le i]
    rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have ei := h1 i (by simp)
  have ej := h1 j (by simp)
  have ek := h1 k (by simp)
  have b1 := dot_686 hp hjk
  have b2 := dot_686 hp hik.symm
  have b3 := dot_686 hp hij
  have hl : h ^ 2 < 1 := by
    have hr := height_circumradius (hu i) hm ei
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg (dist (h • m) (dir p i))]) fun e => ?_
    have hs := (side_le (hu i) (hu j) hm ei ej).2
    rw [e, sub_self, Real.sqrt_zero, mul_zero] at hs
    have h0 := sub_eq_zero.1 (norm_le_zero_iff.1 hs)
    have : dot p i j = 1 := by
      unfold dot; rw [← h0]; exact TrigSigned.self_one (hu i)
    linarith
  have hh1 : h < 1 := by nlinarith
  have G := gram_formula (hu i) (hu j) (hu k) hm ei ej ek hl
  have hP : 0 < (1 - t₁) * (1 - t₂) * (1 - t₃) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  exact ⟨h, hh, hh1, G, gram_eq_area (hu i) (hu j) (hu k) hm ei ej ek,
    (mul_lt_mul_of_pos_right (formula21_const hh hl) hP).trans_eq G.symm,
    ⟨dot_lower (hu j) (hu k) hm ej ek hh, b1⟩, ⟨dot_lower (hu k) (hu i) hm ek ei hh, b2⟩,
    ⟨dot_lower (hu i) (hu j) hm ei ej hh, b3⟩⟩

/-! ### The angle at a corner -/

/-- projection to the plane perpendicular to the unit vector `u` -/
noncomputable def proj (u x : V3) : V3 := x - ⟪u, x⟫ • u

theorem proj_perp (hu : ‖u‖ = 1) (x : V3) : ⟪u, proj u x⟫ = 0 := by
  rw [proj, inner_sub_right, inner_smul_right, TrigSigned.self_one hu]; ring

/-- The projections of `vⱼ, vₖ` have scalar product `tᵢ - tⱼ tₖ`. -/
theorem proj_inner (hu : ‖u‖ = 1) (v w : V3) : ⟪proj u v, proj u w⟫ = ⟪v, w⟫ - ⟪w, u⟫ * ⟪u, v⟫ := by
  simp only [proj, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
    TrigSigned.self_one hu, real_inner_comm u v, real_inner_comm u w]
  ring

theorem proj_norm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖proj u v‖ = √(1 - ⟪u, v⟫ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, proj_inner hu,
    TrigSigned.self_one hv, real_inner_comm u v]
  congr 1; ring

/-- The parallelogram spanned by the projections has area `√D`. -/
theorem proj_area (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖proj u v‖ * ‖proj u w‖ * sin (angle (proj u v) (proj u w)) =
      √(gramD ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫) := by
  have h1 := cos_angle_mul_norm_mul_norm (proj u v) (proj u w)
  have h2 := sin_sq_add_cos_sq (angle (proj u v) (proj u w))
  have h3 := sin_angle_nonneg (proj u v) (proj u w)
  have n1 : ‖proj u v‖ ^ 2 = 1 - ⟪u, v⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, proj_inner hu, TrigSigned.self_one hv, real_inner_comm u v]
    ring
  have n2 : ‖proj u w‖ ^ 2 = 1 - ⟪w, u⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, proj_inner hu, TrigSigned.self_one hw, real_inner_comm w u]
    ring
  rw [proj_inner hu] at h1
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖proj u v‖ * ‖proj u w‖ *
    sin (angle (proj u v) (proj u w)))]
  congr 1
  have e : gramD ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫ =
      ‖proj u v‖ ^ 2 * ‖proj u w‖ ^ 2 - (⟪v, w⟫ - ⟪w, u⟫ * ⟪u, v⟫) ^ 2 := by
    rw [n1, n2]; unfold gramD; ring
  rw [e, ← h1]
  linear_combination ‖proj u v‖ ^ 2 * ‖proj u w‖ ^ 2 * h2

/-- The scalar triple product `u · (v × w)`. -/
noncomputable def triple (u v w : V3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The absolute scalar triple product is `√D`. -/
theorem triple_eq (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |triple u v w| = √(gramD ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫) := by
  have i3 : ∀ x y : V3, ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y => by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  have e1 := TrigSigned.self_one hu
  have e2 := TrigSigned.self_one hv
  have e3 := TrigSigned.self_one hw
  have hd : gramD ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫ = ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫ + 2 * ⟪v, w⟫ * ⟪w, u⟫ * ⟪u, v⟫
      - ⟪u, u⟫ * ⟪v, w⟫ ^ 2 - ⟪v, v⟫ * ⟪w, u⟫ ^ 2 - ⟪w, w⟫ * ⟪u, v⟫ ^ 2 := by
    rw [e1, e2, e3]; unfold gramD; ring
  rw [hd]; simp only [i3, triple]; ring

/-- The spherical angle at `u` is the angle between the projections, with the displayed cosine and
sine. -/
theorem cos_sin_angle (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (H : TriDots ⟪v, w⟫ ⟪w, u⟫ ⟪u, v⟫) :
    let α := angle (proj u v) (proj u w)
    let t₁ := ⟪v, w⟫; let t₂ := ⟪w, u⟫; let t₃ := ⟪u, v⟫
    α = ang t₁ t₂ t₃ ∧
    cos α = (t₁ - t₂ * t₃) / √((1 - t₂ ^ 2) * (1 - t₃ ^ 2)) ∧
    sin α = √(gramD t₁ t₂ t₃) / √((1 - t₂ ^ 2) * (1 - t₃ ^ 2)) := by
  intro α t₁ t₂ t₃
  have e : α = ang t₁ t₂ t₃ := by
    show angle _ _ = _
    unfold angle ang
    rw [proj_inner hu, proj_norm hu hv, proj_norm hu hw, real_inner_comm w u, mul_comm (√_) (√_)]
  refine ⟨e, ?_, ?_⟩
  · rw [e, cosAng _ _ _ H, Real.sqrt_mul H.sq₂.le]
  · rw [e, sinAng _ _ _ H, Real.sqrt_mul H.sq₂.le]

/-- `√D ∂αᵢ/∂tᵢ = -1`, the other two dots fixed. -/
theorem deriv_opposite {t₁ t₂ t₃ : ℝ} (H : TriDots t₁ t₂ t₃) :
    DifferentiableAt ℝ (fun x => ang x t₂ t₃) t₁ ∧
    √(gramD t₁ t₂ t₃) * deriv (fun x => ang x t₂ t₃) t₁ = -1 := by
  have h := angDeriv₁ _ _ _ H
  exact ⟨h.differentiableAt, by rw [h.deriv, mul_div_cancel₀ _ H.sqrt_pos.ne']⟩

/-- `√D ∂αᵢ/∂tⱼ = (tₖ - tᵢ tⱼ)/(1 - tⱼ²)`, for both adjacent dots. -/
theorem deriv_adjacent {t₁ t₂ t₃ : ℝ} (H : TriDots t₁ t₂ t₃) :
    (DifferentiableAt ℝ (fun x => ang t₁ x t₃) t₂ ∧
      √(gramD t₁ t₂ t₃) * deriv (fun x => ang t₁ x t₃) t₂ = (t₃ - t₁ * t₂) / (1 - t₂ ^ 2)) ∧
    (DifferentiableAt ℝ (fun x => ang t₁ t₂ x) t₃ ∧
      √(gramD t₁ t₂ t₃) * deriv (fun x => ang t₁ t₂ x) t₃ = (t₂ - t₁ * t₃) / (1 - t₃ ^ 2)) := by
  have h := angDeriv₂ _ _ _ H
  have h' := angDeriv₃ _ _ _ H
  have hs := H.sqrt_pos.ne'
  have h2 := H.sq₂.ne'
  have h3 := H.sq₃.ne'
  refine ⟨⟨h.differentiableAt, ?_⟩, h'.differentiableAt, ?_⟩
  · rw [h.deriv]; field_simp
  · rw [h'.deriv]; field_simp

/-! ### The elementary bounds -/

/-- the coefficient of `ab` in the expansion of `c(1+a,1+b)` -/
noncomputable def coef (a b : ℝ) : ℝ := (3 + a + b) / (2 * (1 + a) * (1 + b))

theorem expansion {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    contact (1 + a) (1 + b) = 1 / 2 * (1 + a + b) - a * b * coef a b := by
  rw [contactExpand a b ha hb]; unfold coef; ring

theorem coef_comm (a b : ℝ) : coef a b = coef b a := by unfold coef; congr 1 <;> ring

/-- The coefficient decreases in each argument. -/
theorem coef_antitone {a a' b : ℝ} (ha : 0 ≤ a) (h : a ≤ a') (hb : 0 ≤ b) :
    coef a' b ≤ coef a b ∧ coef b a' ≤ coef b a := by
  have key : coef a' b ≤ coef a b := by
    unfold coef
    have ha0 : 0 ≤ a' := ha.trans h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) hb, mul_nonneg (mul_nonneg (sub_nonneg.2 h) hb) hb]
  exact ⟨key, by rwa [coef_comm b a', coef_comm b a]⟩

/-- so it lies between its values at the corners, `1.10 < c(.26,.26)` and `c(0,0) = 1.5` -/
theorem coef_range {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.26) (hb : 0 ≤ b) (hb' : b ≤ 0.26) :
    coef 0 0 = 1.5 ∧ 1.10 < coef 0.26 0.26 ∧ coef 0.26 0.26 ≤ coef a b ∧ coef a b ≤ coef 0 0 :=
  ⟨by norm_num [coef], by norm_num [coef],
    ((coef_antitone ha ha' (by norm_num : (0:ℝ) ≤ 0.26)).1).trans (coef_antitone hb hb' ha).2,
    ((coef_antitone le_rfl ha hb).1).trans (coef_antitone le_rfl hb le_rfl).2⟩

/-- `a ↦ c(1+a, 1.26)` is convex. -/
theorem contact_convex : ConvexOn ℝ (Set.Icc 0 0.26) (fun a => contact (1 + a) 1.26) := by
  refine ⟨convex_Icc _ _, fun x hx y hy s t hs ht hst => ?_⟩
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hy1 : 0 < 1 + y := by linarith [hy.1]
  have hz1 : 0 < 1 + (s * x + t * y) := by
    have := mul_nonneg hs hx.1; have := mul_nonneg ht hy.1; linarith
  have e : ∀ z : ℝ, 0 < z → contact z 1.26 = z / 2.52 + 0.5876 / 2.52 * z⁻¹ := fun z hz => by
    unfold contact; field_simp; ring
  simp only [smul_eq_mul]
  rw [e _ hx1, e _ hy1, e _ hz1]
  have hc := ((convexOn_zpow (𝕜 := ℝ) (-1)).2) (Set.mem_Ioi.2 hx1) (Set.mem_Ioi.2 hy1) hs ht hst
  simp only [smul_eq_mul, zpow_neg_one] at hc
  have e2 : s * (1 + x) + t * (1 + y) = 1 + (s * x + t * y) := by linear_combination hst
  rw [e2] at hc
  have : t = 1 - s := by linarith
  subst this
  linear_combination (0.5876 / 2.52 : ℝ) * hc

/-- the chord of that function lies below `.63 + .216a`, and `c(1+a,1+b) ≤ c(1+a,1.26)` -/
theorem contact_chord {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.26) (hb : 0 ≤ b) (hb' : b ≤ 0.26) :
    contact (1 + a) (1 + b) ≤ contact (1 + a) 1.26 ∧
    contact (1 + a) 1.26 ≤ (1 - a / 0.26) * contact 1 1.26 + a / 0.26 * contact 1.26 1.26 ∧
    (1 - a / 0.26) * contact 1 1.26 + a / 0.26 * contact 1.26 1.26 ≤ 0.63 + 0.216 * a := by
  refine ⟨?_, ?_, ?_⟩
  · have := (contactSlope (1 + b) 1.26 (1 + a) (by linarith) (by linarith) le_rfl (by linarith)
      (by linarith)).1
    rw [contact_comm 1.26, contact_comm (1 + b)] at this; linarith
  · have := contact_convex.2 (Set.left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 0.26))
      (Set.right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 0.26)) (sub_nonneg.2 ((div_le_one (by norm_num)).2 ha'))
      (div_nonneg ha (by norm_num) : 0 ≤ a / 0.26) (by ring)
    simp only [smul_eq_mul] at this
    norm_num at this ⊢
    exact this
  · norm_num [contact]; linarith

/-- `c_x = (1 - (y²-1)/x²)/(2y) ≤ .5`; the other partial by symmetry. -/
theorem contact_partial_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    HasDerivAt (fun x => contact x y) ((1 - (y ^ 2 - 1) / x ^ 2) / (2 * y)) x ∧
    HasDerivAt (fun x => contact y x) ((1 - (y ^ 2 - 1) / x ^ 2) / (2 * y)) x ∧
    (1 - (y ^ 2 - 1) / x ^ 2) / (2 * y) ≤ 0.5 := by
  have h := contactDeriv x y (by linarith) (by linarith)
  refine ⟨h, by simpa only [contact_comm] using h, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ (y ^ 2 - 1) / x ^ 2 := div_nonneg (by nlinarith) (sq_nonneg _)
  linarith

end KeplerHand.Sec21
