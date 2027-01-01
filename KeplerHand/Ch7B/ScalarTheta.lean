module

public import KeplerHand.Ch7B.Defs
public import KeplerHand.CircleCube

/-! Chapter 7 ("The insertion"), Section 4 "A scalar inequality": the derivative in `θ` and the
interpolation criterion.

* `curv_nonneg`: `1.79 Y_h''(θ) + 2.218 Y_h''(r) ≤ 0` for `r = q - θ`, with the three cases of the
  text: both angles nonnegative; `θ < 0`, where `r > |θ|`; `r < 0`, where `|r| < .081`, `θ > .699`
  and the values `.193`, `.280` are used.
* `insV_theta`: hence `V_θθ ≤ 4(.78) p cos 2θ`, stated as convexity of `(K/2) θ² - V`.
* `interp`: the square-root interpolation criterion.
* `interp_eighth`: the ordinary interpolation cost `K ℓ² / 8`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

section
variable {h : ℝ} (h0 : 0.63 ≤ h) (h1 : h ≤ 0.834)
include h0 h1

theorem q_ge : 0.699 < insQ h := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have s0 := sqrt_pos.2 p0
  have s1 : √(1 - h ^ 2) ≤ √0.6031 := sqrt_le_sqrt (by nlinarith)
  have : arcsin (0.5 / √0.6031) ≤ insQ h := by
    unfold insQ; apply monotone_arcsin; gcongr
  exact lt_of_lt_of_le (by num_bound) this

theorem q_le : insQ h < 1.15 := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have s1 : √0.3044 ≤ √(1 - h ^ 2) := sqrt_le_sqrt (by nlinarith)
  have : insQ h ≤ arcsin (0.5 / √0.3044) := by
    unfold insQ; apply monotone_arcsin; gcongr
  exact lt_of_le_of_lt this (by num_bound)

omit h0 in
/-- `q ≤ .78` implies `h < .71` -/
theorem h_lt_of_q (hq : insQ h ≤ 0.78) : h < 0.71 := by
  by_contra H
  push Not at H
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have s0 := sqrt_pos.2 p0
  have s1 : √(1 - h ^ 2) ≤ √0.4959 := sqrt_le_sqrt (by nlinarith)
  have : arcsin (0.5 / √0.4959) ≤ insQ h := by
    unfold insQ; apply monotone_arcsin; gcongr
  have k : (0.78 : ℝ) < arcsin (0.5 / √0.4959) := by num_bound
  linarith

theorem curv_nonneg {θ : ℝ} (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    0 ≤ 1.79 * curvJ (1/3) h θ + 2.218 * curvJ (1/3) h (insQ h - θ) := by
  have q0 := q_ge h0 h1
  have q1 := q_le h0 h1
  have hh : h < 1 := by linarith
  have pp := pi_gt_d2
  rcases le_total 0 θ with a | a
  · rcases le_total 0 (insQ h - θ) with b | b
    · have := curvJ_third_nonneg h0 hh a (by linarith)
      have := curvJ_third_nonneg h0 hh b (by linarith)
      positivity
    · have h7 := h_lt_of_q h1 (by linarith)
      have hp : 0 < h * (1 - h ^ 2) := mul_pos (by linarith) (by nlinarith)
      have e : curvJ (1/3) h (insQ h - θ) = -curvJ (1/3) h (θ - insQ h) := by
        rw [← curvJ_neg]; congr 1; ring
      have c1 : cubeG h (θ - insQ h) ≤ 0.193 :=
        ((cubeG_mono h0 hh (by linarith) (by linarith : θ - insQ h ≤ 0.3) (by linarith)).trans
          (curvJ_third_div_anti le_rfl h0 hh (by norm_num) (by linarith))).trans circle_table.1
      have c2 : 0.280 ≤ cubeG h θ :=
        circle_table.2.1.trans ((curvJ_third_div_anti h0 (by linarith : h ≤ 0.83) (by norm_num)
          (by norm_num) (by linarith)).trans
          (cubeG_mono h0 hh (by norm_num) (by linarith) (by linarith)))
      rw [e, curvJ_eq_cubeG (by linarith) hh, curvJ_eq_cubeG (by linarith) hh]
      have : 0 ≤ h * (1 - h ^ 2) * (1.79 * cubeG h θ - 2.218 * cubeG h (θ - insQ h)) :=
        mul_nonneg hp.le (by linarith)
      linarith
  · have e : curvJ (1/3) h θ = -curvJ (1/3) h (-θ) := by rw [curvJ_neg, neg_neg]
    have m := (curvJ_third_strictMono h0 hh).monotoneOn (a := -θ) (b := insQ h - θ)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have := curvJ_third_nonneg h0 hh (x := -θ) (by linarith) (by linarith)
    rw [e]; linarith

theorem insV_theta {a b K : ℝ} (ha : -0.4 ≤ a) (hb : b ≤ 0.78)
    (hK : ∀ θ, a ≤ θ → θ ≤ b → 3.12 * (1 - h ^ 2) * cos (2 * θ) ≤ K) :
    ConvexOn ℝ (Set.Icc a b) (fun θ => K / 2 * θ ^ 2 - insV h θ) := by
  have h0' : 0 < h := by linarith
  have hh : h < 1 := by linarith
  have q0 := q_ge h0 h1
  have q1 := q_le h0 h1
  have pp := pi_gt_d2
  have d1 : ∀ θ, a ≤ θ → θ ≤ b → HasDerivAt (fun θ => K / 2 * θ ^ 2 - insV h θ)
      (K * θ - (1.79 * Y1 (1/3) h θ - 2.218 * Y1 (1/3) h (insQ h - θ)
        + 1.56 * (1 - h ^ 2) * sin (2 * θ))) θ := by
    intro θ i j
    have c1 : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have c2 : 0 < cos (insQ h - θ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have y1 := (hasDerivAt_Y h0' hh c1 (1/3)).const_mul 1.79
    have y2 := ((hasDerivAt_Y h0' hh c2 (1/3)).comp θ
      ((hasDerivAt_id θ).const_sub (insQ h))).const_mul 2.218
    have y3 := ((((hasDerivAt_sin θ).pow 2).const_mul (2 * (1 - h ^ 2))).const_add
      (2 * h ^ 2 - 1.5)).const_mul 0.78
    have y0 := ((hasDerivAt_id θ).pow 2).const_mul (K / 2)
    have := y0.sub ((((y1.const_add (2.46 * arctan (√(3 - 4 * h ^ 2) / h))).add y2).sub_const
      (3.46 * Astar)).add y3)
    refine (this.congr_deriv ?_)
    rw [sin_two_mul]
    simp only [id]
    push_cast; ring
  have d2 : ∀ θ, a ≤ θ → θ ≤ b → HasDerivAt (fun θ => K * θ - (1.79 * Y1 (1/3) h θ
        - 2.218 * Y1 (1/3) h (insQ h - θ) + 1.56 * (1 - h ^ 2) * sin (2 * θ)))
      (K - 3.12 * (1 - h ^ 2) * cos (2 * θ)
        + (1.79 * curvJ (1/3) h θ + 2.218 * curvJ (1/3) h (insQ h - θ))) θ := by
    intro θ i j
    have c1 : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have c2 : 0 < cos (insQ h - θ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have y1 := (hasDerivAt_Y1 h0' hh c1 (1/3)).const_mul 1.79
    have y2 := ((hasDerivAt_Y1 h0' hh c2 (1/3)).comp θ
      ((hasDerivAt_id θ).const_sub (insQ h))).const_mul 2.218
    have y3 := (hasDerivAt_sin2 θ).const_mul (1.56 * (1 - h ^ 2))
    refine (((hasDerivAt_id θ).const_mul K).sub ((y1.sub y2).add y3)).congr_deriv ?_
    ring
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
    (fun θ i => (d1 θ i.1 i.2).continuousAt.continuousWithinAt)
    (fun θ i => (d1 θ (interior_subset i).1 (interior_subset i).2).hasDerivWithinAt)
    (fun θ i => (d2 θ (interior_subset i).1 (interior_subset i).2).hasDerivWithinAt)
  intro θ i
  have i := interior_subset i
  have := hK θ i.1 i.2
  have := curv_nonneg h0 h1 (ha.trans i.1) (i.2.trans hb)
  linarith

end

/-- subtract `(K/2) ℓ² s (1-s)` from the chord -/
theorem chord {f : ℝ → ℝ} {a b K x u v : ℝ} (ab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun x => K / 2 * x ^ 2 - f x)) (x0 : a ≤ x) (x1 : x ≤ b)
    (hu : u ≤ f a) (hv : v ≤ f b) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ (1 - s) * u + s * v - K / 2 * (b - a) ^ 2 * (s * (1 - s)) ≤ f x := by
  have l : 0 < b - a := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (x - a) / (b - a) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) l.le
  have s1 : s ≤ 1 := by rw [hs, div_le_one l]; linarith
  have e : x = (1 - s) * a + s * b := by rw [hs]; field_simp; ring
  refine ⟨s, s0, s1, ?_⟩
  have := hf.2 (Set.left_mem_Icc.2 ab.le) (Set.right_mem_Icc.2 ab.le) (sub_nonneg.2 s1) s0 (by ring)
  simp only [smul_eq_mul] at this
  rw [← e] at this
  have k1 := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 s1)
  have k2 := mul_le_mul_of_nonneg_left hv s0
  have e2 : (1 - s) * a ^ 2 + s * b ^ 2 - x ^ 2 = (b - a) ^ 2 * (s * (1 - s)) := by rw [e]; ring
  have e3 := congrArg (K / 2 * ·) e2
  beta_reduce at e3
  linarith

/-- the interpolation criterion `√(u-A₀) + √(v-A₀) > ℓ √(K/2)` -/
theorem interp {f : ℝ → ℝ} {a b K x u v A : ℝ} (ab : a < b) (hK : 0 ≤ K)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun x => K / 2 * x ^ 2 - f x)) (x0 : a ≤ x) (x1 : x ≤ b)
    (hu : u ≤ f a) (hv : v ≤ f b) (uA : A < u) (vA : A < v)
    (cr : (b - a) * √(K / 2) < √(u - A) + √(v - A)) : A < f x := by
  obtain ⟨s, s0, s1, H⟩ := chord ab hf x0 x1 hu hv
  refine lt_of_lt_of_le ?_ H
  have p1 := sq_sqrt (sub_nonneg.2 uA.le)
  have p2 := sq_sqrt (sub_nonneg.2 vA.le)
  have p3 := sq_sqrt (by positivity : 0 ≤ K / 2)
  rcases s0.eq_or_lt with rfl | s0
  · simpa using uA
  rcases s1.eq_or_lt with rfl | s1
  · simpa using vA
  have ss : 0 < s * (1 - s) := mul_pos s0 (sub_pos.2 s1)
  have c2 : ((b - a) * √(K / 2)) ^ 2 < (√(u - A) + √(v - A)) ^ 2 :=
    pow_lt_pow_left₀ cr (mul_nonneg (by linarith) (sqrt_nonneg _)) two_ne_zero
  rw [mul_pow, p3] at c2
  have c3 := mul_lt_mul_of_pos_right c2 ss
  have : (1 - s) * (u - A) + s * (v - A) - (√(u - A) + √(v - A)) ^ 2 * (s * (1 - s)) =
      ((1 - s) * √(u - A) - s * √(v - A)) ^ 2 := by
    nth_rewrite 1 [← p1]; nth_rewrite 1 [← p2]; ring
  nlinarith [sq_nonneg ((1 - s) * √(u - A) - s * √(v - A))]

/-- ordinary interpolation: the cost is at most `K ℓ² / 8` -/
theorem interp_eighth {f : ℝ → ℝ} {a b K x A : ℝ} (ab : a < b) (hK : 0 ≤ K)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun x => K / 2 * x ^ 2 - f x)) (x0 : a ≤ x) (x1 : x ≤ b)
    (hu : A ≤ f a) (hv : A ≤ f b) : A - K * (b - a) ^ 2 / 8 ≤ f x := by
  obtain ⟨s, s0, s1, H⟩ := chord ab hf x0 x1 hu hv
  refine le_trans ?_ H
  have : 0 ≤ K / 2 * (b - a) ^ 2 * (s - 1 / 2) ^ 2 := by positivity
  linarith

end KeplerHand.Ch7B
