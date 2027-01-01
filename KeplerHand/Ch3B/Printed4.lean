module

public import KeplerHand.Ch3B.Below
public import KeplerHand.Ch3B.FreeHH

/-! Section 3, "Motion on either side of the right position": the printed intermediate claims.
`W = 1+v`, `r = √(H/(2W))`, `s = |b_i|`, `z = r sin s`, `x = t - v`, `y = (b+c)/2`. -/

@[expose] public section

open Real MeasureTheory
namespace KeplerHand.Supported
variable {a b c X Y t : ℝ}

theorem r_formula (h : Two a b c X Y) :
    rr X Y = √((1 - X) * (1 - Y) / (2 * (1 + (X + Y - 1)))) ∧
    √(gramD (X + Y - 1) X Y) = 2 * (1 + (X + Y - 1)) * rr X Y := by
  rw [show 1 + (X + Y - 1) = X + Y by ring]; exact ⟨rfl, h.r2.2.2.2⟩

/-! ### `t > v` -/
theorem T_range {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 0.13) (ht : t ≤ 0.4522 + 1.072 * y) : t ≤ 0.592 := by
  linarith

/-- `sin² s ≤ (.592-v)²/(1.592(.5-v)) < sin²(.73)` -/
theorem above_sin (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) (hvt : X + Y - 1 ≤ t)
    (h2 : t ≤ 0.592) :
    sin (sgnAng t X Y) ^ 2 ≤ (0.592 - (X + Y - 1)) ^ 2 / (1.592 * (0.5 - (X + Y - 1))) ∧
    (0.592 - (X + Y - 1)) ^ 2 / (1.592 * (0.5 - (X + Y - 1))) < sin 0.73 ^ 2 := by
  have hv0 := h.v0; have hv1 := h.v1
  have hss := sin_sq T ht
  have hH := h.H1
  have hH0 := h.H0
  have h1 : 0 < 1 + t := by linarith
  generalize sin (sgnAng t X Y) = S at *
  generalize (1 - X) * (1 - Y) = H at *
  generalize X + Y - 1 = v at *
  have h5 : 0 < 0.5 - v := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have a1 : (t - v) ^ 2 * 1.592 ≤ (0.592 - v) ^ 2 * (1 + t) := by
      have b1 : 0 ≤ (0.592 - t) * (t - v) := mul_nonneg (by linarith) (by linarith)
      have b2 : 0 ≤ (0.592 - t) * (0.592 - v) := mul_nonneg (by linarith) (by linarith)
      have b3 : 0 ≤ (0.592 - t) * (t - v) * (0.592 - v) := mul_nonneg b1 (by linarith)
      have b4 : 0 ≤ (0.592 - t) * (t - v) * v := mul_nonneg b1 hv0
      have b5 : 0 ≤ (0.592 - t) * (0.592 - v) * v := mul_nonneg b2 hv0
      nlinarith
    have a2 : S ^ 2 * (2 * (1 + t) * (0.25 - 0.5 * v)) ≤ (t - v) ^ 2 := by
      rw [← hss]; gcongr
    have a3 : S ^ 2 * (1.592 * (0.5 - v)) * (1 + t) ≤ (0.592 - v) ^ 2 * (1 + t) := by linarith
    exact le_of_mul_le_mul_right a3 h1
  · have k : (0.73:ℝ) - 0.73 ^ 3 / 6 ≤ sin 0.73 := sin_ge_sub_cube (by norm_num)
    have k2 : (0.73 - 0.73 ^ 3 / 6 : ℝ) ^ 2 ≤ sin 0.73 ^ 2 := by gcongr
    refine lt_of_lt_of_le ?_ k2
    rw [div_lt_iff₀ (by positivity)]; norm_num; nlinarith
/-- the middle term decreases in `v` -/
theorem above_sin_mono {v v' : ℝ} (hv : v ≤ v') (hv1 : v' ≤ 0.26) :
    (0.592 - v') ^ 2 / (1.592 * (0.5 - v')) ≤ (0.592 - v) ^ 2 / (1.592 * (0.5 - v)) := by
  have h1 : 0 < 0.5 - v := by linarith
  have h2 : 0 < 0.5 - v' := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (0.592 - v) ^ 2 * (1.592 * (0.5 - v')) - (0.592 - v') ^ 2 * (1.592 * (0.5 - v))
      = 1.592 * (v' - v) * ((0.592 - v) * (0.5 - v') - 0.092 * (0.592 - v')
          - (0.592 - v') * 0 + 0.092 * 0) := by ring
  have : 0 ≤ 1.592 * (v' - v) * ((0.592 - v) * (0.5 - v') - 0.092 * (0.592 - v')
          - (0.592 - v') * 0 + 0.092 * 0) := by
    apply mul_nonneg (mul_nonneg (by norm_num) (by linarith)); nlinarith [mul_pos h1 h2]
  linarith

/-- `x ≤ min(.592-v, .73092-2.072v) ≤ 2.5H` -/
theorem above_x (h : Two a b c X Y) (h2 : t ≤ 0.4522 + 1.072 * ((b + c) / 2)) :
    t - (X + Y - 1) ≤ min (0.592 - (X + Y - 1)) (0.73092 - 2.072 * (X + Y - 1)) ∧
    min (0.592 - (X + Y - 1)) (0.73092 - 2.072 * (X + Y - 1)) ≤ 2.5 * ((1 - X) * (1 - Y)) := by
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  have hyv := h.yv
  have hH := h.H1
  refine ⟨le_min (by linarith) (by linarith), ?_⟩
  rcases le_total (X + Y - 1) 0.13 with hc | hc
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- `r/sin s = H√(1+x/W)/x ≥ .4√(1+2.5H/W) > .44` -/
theorem above_ratio (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) (hvt : X + Y - 1 < t)
    (hx : t - (X + Y - 1) ≤ 2.5 * ((1 - X) * (1 - Y))) :
    rr X Y / sin (sgnAng t X Y) = (1 - X) * (1 - Y) * √(1 + (t - (X + Y - 1)) / (X + Y))
        / (t - (X + Y - 1)) ∧
    0.4 * √(1 + 2.5 * ((1 - X) * (1 - Y)) / (X + Y)) ≤ rr X Y / sin (sgnAng t X Y) ∧
    0.44 < 0.4 * √(1 + 2.5 * ((1 - X) * (1 - Y)) / (X + Y)) := by
  have hW := h.W0
  have hH0 := h.H0
  have hH := h.H1
  have hv1 := h.v1
  have hr2 := h.r2.2.1
  have hr := h.r2.1
  have ht1 : 0 < 1 + t := by linarith [h.v0]
  have hx0 : 0 < t - (X + Y - 1) := by linarith
  have e : rr X Y / sin (sgnAng t X Y) = (1 - X) * (1 - Y) * √(1 + (t - (X + Y - 1)) / (X + Y))
        / (t - (X + Y - 1)) := by
    have k := rho_eq T h ht
    have e1 : 1 + (t - (X + Y - 1)) / (X + Y) = (1 + t) / (X + Y) := by field_simp; ring
    have hS : 0 < √((X + Y) * (1 + t)) := by positivity
    have e2 : √((1 + t) / (X + Y)) = √((X + Y) * (1 + t)) / (X + Y) := by
      rw [show (1 + t) / (X + Y) = (X + Y) * (1 + t) / (X + Y) ^ 2 by field_simp,
        sqrt_div (by positivity), sqrt_sq hW.le]
    have e3 : sin (sgnAng t X Y) = (t - (X + Y - 1)) / (2 * √((X + Y) * (1 + t))) / rr X Y := by
      rw [← k]; field_simp
    rw [e1, e2, e3]
    have e4 : (1 - X) * (1 - Y) = 2 * (X + Y) * rr X Y ^ 2 := by rw [hr2]; field_simp
    rw [e4]; field_simp
  refine ⟨e, ?_, ?_⟩
  · rw [e, le_div_iff₀ hx0]
    generalize (1 - X) * (1 - Y) = H at *
    generalize t - (X + Y - 1) = x at *
    -- square
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    have a1 : x ^ 2 ≤ (2.5 * H) ^ 2 := by gcongr
    have a2 : x ^ 2 * (2.5 * H / (X + Y)) ≤ (2.5 * H) ^ 2 * (x / (X + Y)) := by
      have : x * (2.5 * H) * x ≤ x * (2.5 * H) * (2.5 * H) := by gcongr
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hW.le
    linarith
  · have : (1.21:ℝ) < 1 + 2.5 * ((1 - X) * (1 - Y)) / (X + Y) := by
      have : 0.21 < 2.5 * ((1 - X) * (1 - Y)) / (X + Y) := by rw [lt_div_iff₀ hW]; linarith
      linarith
    have : (1.1:ℝ) < √(1 + 2.5 * ((1 - X) * (1 - Y)) / (X + Y)) := by
      apply lt_sqrt_of_sq_lt; norm_num at this ⊢; linarith
    linarith

/-- `z > .44 sin² s > .36 s²` -/
theorem above_z {s r : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 0.73) (hr : 0.44 < r / sin s) :
    0.44 * sin s ^ 2 < r * sin s ∧ 0.36 * s ^ 2 < 0.44 * sin s ^ 2 := by
  have hS := n_sinl hs0.le hs1
  have hS0 : 0 < sin s := by linarith
  rw [lt_div_iff₀ hS0] at hr
  constructor
  · have := mul_lt_mul_of_pos_right hr hS0; linarith
  · have a2 : (s * 0.911) ^ 2 ≤ sin s ^ 2 := by gcongr
    have : 0 < s ^ 2 := by positivity
    linarith

/-- `u/r ≤ 1.10/.44 + .256 < 2.76`, `u < .83`, for `u = s + A` -/
theorem above_u (h : Two a b c X Y) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 0.73)
    (hr : 0.44 < rr X Y / sin s) :
    s / sin s ≤ 1.10 ∧ Ar (rr X Y) s ≤ 0.256 * rr X Y ∧
    (s + Ar (rr X Y) s) / rr X Y ≤ 1.10 / 0.44 + 0.256 ∧ (1.10 / 0.44 + 0.256 : ℝ) < 2.76 ∧
    s + Ar (rr X Y) s < 0.83 := by
  obtain ⟨r0, -, r8, -⟩ := h.r2
  have r1 := n_r1 r8
  have hS := n_sinl hs0.le hs1
  have hS0 : 0 < sin s := by linarith
  have hA1 := Ar_le r0.le r8 hs0.le hs1
  have hA : Ar (rr X Y) s ≤ 0.256 * rr X Y := by
    have : rr X Y * (1 - cos s) ≤ rr X Y * 0.256 := by gcongr; exact n_cos73 hs0.le hs1
    have : 0 ≤ s * (rr X Y * sin s) ^ 3 / 9 := by positivity
    linarith
  rw [lt_div_iff₀ hS0] at hr
  refine ⟨by rw [div_le_iff₀ hS0]; linarith, hA, ?_, by norm_num, by linarith⟩
  rw [div_le_iff₀ r0]; norm_num; linarith

/-- `u - sin u ≤ u³/6 ≤ r(1-cos u)` and `1 - cos u ≥ u²/2 - u⁴/24` -/
theorem above_cos {r u : ℝ} (hr : 0 < r) (hu0 : 0 ≤ u) (u1 : u ≤ 2.76 * r) (u2 : u ≤ 0.83) :
    u - sin u ≤ u ^ 3 / 6 ∧ u ^ 3 / 6 ≤ r * (1 - cos u) ∧ u ^ 2 / 2 - u ^ 4 / 24 ≤ 1 - cos u := by
  have c1 := cos_le_one_sub_sq_div_two_add_pow_four u
  have s1 := sin_ge_sub_cube hu0
  have h1 : r * (u ^ 2 / 2 - u ^ 4 / 24) ≤ r * (1 - cos u) :=
    mul_le_mul_of_nonneg_left (by linarith) hr.le
  have h2 : u ^ 2 ≤ 0.6889 := by nlinarith
  have h3 : 0 ≤ r * (0.24 - u ^ 2 / 4) := mul_nonneg hr.le (by linarith)
  have h4 : 0 ≤ u ^ 2 * (r * (3 - u ^ 2 / 4) - u) := mul_nonneg (by positivity) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `x + F₀L = ∫₀ˣ (1 - F₀/F(v+w)) dw` -/
theorem above_integral (T : TrigLib) (h : Two a b c X Y) (hvt : X + Y - 1 ≤ t) (ht6 : t ≤ 0.63) :
    t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * (ang t X Y - ang (X + Y - 1) X Y)
      = ∫ w in (0:ℝ)..(t - (X + Y - 1)),
          (1 - √(gramD (X + Y - 1) X Y) / √(gramD (X + Y - 1 + w) X Y)) := by
  have hseg := tri_above h ht6
  have hx : 0 ≤ t - (X + Y - 1) := by linarith
  have mem : ∀ w ∈ Set.uIcc 0 (t - (X + Y - 1)), TriDots (X + Y - 1 + w) X Y := by
    intro w hw; rw [Set.uIcc_of_le hx] at hw
    exact hseg _ ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w => w + √(gramD (X + Y - 1) X Y) * ang (X + Y - 1 + w) X Y)
    (f' := fun w => 1 - √(gramD (X + Y - 1) X Y) / √(gramD (X + Y - 1 + w) X Y))
    (a := 0) (b := t - (X + Y - 1))
    (fun w hw => by
      have d := (T.angDeriv₁ _ X Y (mem w hw)).comp w ((hasDerivAt_id w).const_add (X + Y - 1))
      refine ((hasDerivAt_id w).add (d.const_mul (√(gramD (X + Y - 1) X Y)))).congr_deriv ?_
      ring)
    (by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.sub continuousOn_const
      apply ContinuousOn.div continuousOn_const
      · unfold gramD; fun_prop
      · intro w hw; exact (sqrt_pos.2 (mem w hw).pos).ne')
  rw [key]
  rw [show X + Y - 1 + (t - (X + Y - 1)) = t by ring, add_zero]; ring

/-- the tangent bound under the integral, from (S2) -/
theorem above_tangent (h : Two a b c X Y) {w : ℝ} (hw : 0 ≤ w)
    (ht : TriDots (X + Y - 1 + w) X Y) :
    1 - √(gramD (X + Y - 1) X Y) / √(gramD (X + Y - 1 + w) X Y)
      ≤ (2 * ((1 - X) * (1 - Y)) * w - w ^ 2) / (2 * √(gramD (X + Y - 1) X Y) ^ 2) := by
  have h0 : 0 < √(gramD (X + Y - 1) X Y) := sqrt_pos.2 (tri_v h).pos
  have h1 : 0 < √(gramD (X + Y - 1 + w) X Y) := sqrt_pos.2 ht.pos
  have e : √(gramD (X + Y - 1 + w) X Y) ^ 2 - √(gramD (X + Y - 1) X Y) ^ 2
      = 2 * ((1 - X) * (1 - Y)) * w - w ^ 2 := by
    rw [sq_sqrt ht.pos.le, sq_sqrt (tri_v h).pos.le, gram_eq, gram_eq]; ring
  rw [← e]
  generalize √(gramD (X + Y - 1) X Y) = F0 at *
  generalize √(gramD (X + Y - 1 + w) X Y) = F at *
  have k : (F ^ 2 - F0 ^ 2) / (2 * F0 ^ 2) - (1 - F0 / F)
      = (F - F0) ^ 2 * (F + 2 * F0) / (2 * F0 ^ 2 * F) := by field_simp; ring
  have : 0 ≤ (F - F0) ^ 2 * (F + 2 * F0) / (2 * F0 ^ 2 * F) := by positivity
  linarith

/-- `x + F₀L ≤ x²/(4W)(1 - x/(3H)) ≤ 1/48` -/
theorem above_48 (T : TrigLib) (h : Two a b c X Y) (hvt : X + Y - 1 ≤ t) (ht6 : t ≤ 0.63) :
    t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * (ang t X Y - ang (X + Y - 1) X Y)
      ≤ (t - (X + Y - 1)) ^ 2 / (4 * (X + Y)) * (1 - (t - (X + Y - 1)) / (3 * ((1 - X) * (1 - Y)))) ∧
    (t - (X + Y - 1)) ^ 2 / (4 * (X + Y)) * (1 - (t - (X + Y - 1)) / (3 * ((1 - X) * (1 - Y)))) ≤ 1 / 48 := by
  have hW := h.W0
  have hH0 := h.H0
  have hv0 := h.v0
  have hHu := @Two.H3 X Y
  have hH4 : (1 - X) * (1 - Y) ≤ 1 / 4 := by nlinarith [h.v1]
  have hx : 0 ≤ t - (X + Y - 1) := by linarith
  have hseg := tri_above h ht6
  constructor
  · have mem : ∀ w ∈ Set.Icc 0 (t - (X + Y - 1)), TriDots (X + Y - 1 + w) X Y := by
      intro w hw; exact hseg _ ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [above_integral T h hvt ht6]
    have mono := intervalIntegral.integral_mono_on (μ := volume) hx
      (f := fun w => 1 - √(gramD (X + Y - 1) X Y) / √(gramD (X + Y - 1 + w) X Y))
      (g := fun w => (2 * ((1 - X) * (1 - Y)) * w - w ^ 2) / (2 * √(gramD (X + Y - 1) X Y) ^ 2))
      (by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hx]
        apply ContinuousOn.sub continuousOn_const
        apply ContinuousOn.div continuousOn_const
        · unfold gramD; fun_prop
        · intro w hw; exact (sqrt_pos.2 (mem w hw).pos).ne')
      (by apply Continuous.intervalIntegrable; fun_prop)
      (fun w hw => above_tangent h hw.1 (mem w hw))
    refine mono.trans (le_of_eq ?_)
    have hF : √(gramD (X + Y - 1) X Y) ^ 2 = 2 * (X + Y) * ((1 - X) * (1 - Y)) := by
      rw [sq_sqrt (tri_v h).pos.le, F0_sq]
    have hd : ∀ w ∈ Set.uIcc 0 (t - (X + Y - 1)), HasDerivAt
        (fun w : ℝ => ((1 - X) * (1 - Y) * w ^ 2 - w ^ 3 / 3) / (2 * √(gramD (X + Y - 1) X Y) ^ 2))
        ((2 * ((1 - X) * (1 - Y)) * w - w ^ 2) / (2 * √(gramD (X + Y - 1) X Y) ^ 2)) w := by
      intro w _
      refine ((((hasDerivAt_pow 2 w).const_mul ((1 - X) * (1 - Y))).sub
        ((hasDerivAt_pow 3 w).div_const 3)).div_const _).congr_deriv ?_
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop), hF]
    have hX : 1 - X ≠ 0 := by linarith [h.X1]
    have hY : 1 - Y ≠ 0 := by linarith [h.Y1]
    field_simp; ring
  · generalize t - (X + Y - 1) = x at *
    generalize (1 - X) * (1 - Y) = H at *
    have hW1 : 1 ≤ X + Y := by linarith
    generalize X + Y = W at *
    rcases le_total (1 - x / (3 * H)) 0 with hn | hn
    · have : x ^ 2 / (4 * W) * (1 - x / (3 * H)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
      linarith
    · have a1 : x ^ 2 / (4 * W) ≤ x ^ 2 / 4 := by gcongr; linarith
      have a2 : 1 - x / (3 * H) ≤ 1 - 4 * x / 3 := by
        have : 4 * x / 3 ≤ x / (3 * H) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        linarith
      have a3 : x ^ 2 / (4 * W) * (1 - x / (3 * H)) ≤ x ^ 2 / 4 * (1 - 4 * x / 3) := by gcongr
      have a4 : 0 ≤ (x - 1 / 2) ^ 2 * (x + 1 / 4) := by positivity
      linarith
/-- the maximum of `x²(1-4x/3)/4` is `1/48`, at `x = 1/2` -/
theorem max_48 {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * (1 - 4 * x / 3) / 4 ≤ 1 / 48 ∧ (1 / 2 : ℝ) ^ 2 * (1 - 4 * (1 / 2) / 3) / 4 = 1 / 48 := by
  have a4 : 0 ≤ (x - 1 / 2) ^ 2 * (x + 1 / 4) := by positivity
  exact ⟨by linarith, by norm_num⟩

/-- `x/F₀ ≤ (.4522+1.072y-v)/(.707-.61v) < .74` -/
theorem above_74 (h : Two a b c X Y) (hvt : X + Y - 1 ≤ t)
    (h2 : t ≤ 0.4522 + 1.072 * ((b + c) / 2)) :
    (t - (X + Y - 1)) / √(gramD (X + Y - 1) X Y)
      ≤ (0.4522 + 1.072 * ((b + c) / 2) - (X + Y - 1)) / (0.707 - 0.61 * (X + Y - 1)) ∧
    (0.4522 + 1.072 * ((b + c) / 2) - (X + Y - 1)) / (0.707 - 0.61 * (X + Y - 1)) < 0.74 := by
  have hv1 := h.v1
  have hF := (F0_bounds h).1
  have h0 : 0 < 0.707 - 0.61 * (X + Y - 1) := by linarith
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  constructor
  · exact div_le_div₀ (by linarith) (by linarith) h0 hF
  · rw [div_lt_iff₀ h0]; linarith [h.vy]
/-- "taking `v = y`, then `y = .13`" -/
theorem above_74_steps {y v : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 0.13) (hv : y ≤ v) (hv1 : v ≤ 0.26) :
    (0.4522 + 1.072 * y - v) / (0.707 - 0.61 * v) ≤ (0.4522 + 1.072 * y - y) / (0.707 - 0.61 * y) ∧
    (0.4522 + 1.072 * y - y) / (0.707 - 0.61 * y)
      ≤ (0.4522 + 1.072 * 0.13 - 0.13) / (0.707 - 0.61 * 0.13) ∧
    (0.4522 + 1.072 * 0.13 - 0.13) / (0.707 - 0.61 * 0.13) < (0.74:ℝ) := by
  have h1 : 0 < 0.707 - 0.61 * v := by linarith
  have h2 : 0 < 0.707 - 0.61 * y := by linarith
  refine ⟨?_, ?_, by norm_num⟩
  · rw [div_le_div_iff₀ h1 h2]
    nlinarith [mul_nonneg (sub_nonneg.2 hv) (by linarith : 0 ≤ 0.13 - y)]
  · rw [div_le_div_iff₀ h2 (by norm_num)]; nlinarith

/-! ### `t < v` -/
/-- `s ≤ arctan(tan(.398)/.63)`, by the cap on the planar complement -/
theorem below_arctan (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (hh : HeightGe 0.63 t X Y) :
    -sgnAng t X Y ≤ arctan (tan 0.398 / 0.63) := by
  have hX := h.X1; have hY := h.Y1; have ht : t < 1 := by linarith [h.v1]
  clear h h1
  obtain ⟨h, x, y, w, h63, h1, hc, rfl, rfl, rfl⟩ :=
    circleExists 0.63 t X Y (by norm_num) (by norm_num) ht (by linarith) (by linarith) hh
  have h0 : 0 < h := by linarith
  have p := pi_gt_three
  have t398 : 0 ≤ tan (0.398:ℝ) :=
    tan_nonneg_of_nonneg_of_le_pi_div_two (by norm_num) (by linarith)
  rw [(circleFormulas h x y w h0 h1 hc).2.2.1]
  unfold circB
  have hx := abs_lt.1 hc.1
  rcases le_total 0 x with hx0 | hx0
  · have : 0 ≤ arctan (tan x / h) := arctan_nonneg.2
      (div_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two hx0 hx.2.le) h0.le)
    have : 0 ≤ arctan (tan 0.398 / 0.63) := arctan_nonneg.2 (div_nonneg t398 (by norm_num))
    linarith
  · obtain ⟨s, rfl⟩ : ∃ s, x = -s := ⟨-x, by ring⟩
    have s0 : 0 ≤ s := by linarith
    have hs := (neg_partner h63 h1 s0 hc hX hY).2.2.1
    rw [tan_neg, neg_div, arctan_neg, neg_neg]
    refine arctan_mono ?_
    have t0 : 0 ≤ tan s := tan_nonneg_of_nonneg_of_le_pi_div_two s0 (by linarith)
    have t1 : tan s ≤ tan 0.398 :=
      (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hs).le
    exact div_le_div₀ (t0.trans t1) t1 (by norm_num) h63

/-- Cauchy's inequality on the components parallel to the face: `n` is the unit normal, `f` the
direction of the free corner, `p`, `q` the two endpoint directions, `h'` the height. -/
theorem cauchy_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n f p q : E} {h' : ℝ}
    (hn : ‖n‖ = 1) (hf : ‖f‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (nf : inner ℝ n f = h') (np : inner ℝ n p = h') (nq : inner ℝ n q = h') :
    ((inner ℝ f p + inner ℝ f q) - 2 * h' ^ 2) ^ 2
      ≤ (1 - h' ^ 2) * (2 + 2 * inner ℝ p q - 4 * h' ^ 2) := by
  have k := real_inner_mul_inner_self_le (f - h' • n) ((p + q) - (2 * h') • n)
  have nn : inner ℝ n n = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have ff : inner ℝ f f = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hf]; norm_num
  have pp : inner ℝ p p = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have qq : inner ℝ q q = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  have fn : inner ℝ f n = h' := by rw [real_inner_comm]; exact nf
  have pn : inner ℝ p n = h' := by rw [real_inner_comm]; exact np
  have qn : inner ℝ q n = h' := by rw [real_inner_comm]; exact nq
  have qp : inner ℝ q p = inner ℝ p q := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, nn, ff, pp, qq, fn, pn, qn, nf, np, nq, qp] at k
  linarith

/-- `(v-t)/W` is at most its value at `v = .26`, which is below `.228`. The critical point is
exactly `v = .26`, since `.7938·2 = 1.26²`. -/
theorem below_228 {v : ℝ} (hv0 : 0 ≤ v) (ht : -0.2062 + (0.2062 + v) ^ 2 / 1.2062 ≤ t) :
    (v - t) / (1 + v) ≤ (0.26 - (-0.2062 + (0.2062 + 0.26) ^ 2 / 1.2062)) / (1 + 0.26) ∧
    (0.26 - (-0.2062 + (0.2062 + 0.26) ^ 2 / 1.2062)) / (1 + 0.26) < (0.228:ℝ) := by
  refine ⟨?_, by norm_num⟩
  rw [div_le_iff₀ (by linarith)]
  have h1 : (0.2062 + v) ^ 2 ≤ (t + 0.2062) * 1.2062 := by
    rw [← div_le_iff₀ (by norm_num)]; linarith
  norm_num
  nlinarith [sq_nonneg (v - 0.26)]

/-- `φ(-z) ≥ 1 - z/2` for `φ(x) = exp(ν arsinh x)`, `ν = 1/2` -/
theorem phi_ge {z : ℝ} (hz : 0 ≤ z) : 1 - z / 2 ≤ exp (1 / 2 * arsinh (-z)) := by
  have h1 : arsinh z ≤ z := by
    have := le_of_deriv_nonneg (f := fun x => x - arsinh x) (f' := fun x => 1 - (√(1 + x ^ 2))⁻¹) hz
      (fun x _ => (hasDerivAt_id x).sub (hasDerivAt_arsinh x))
      (fun x _ => by
        have : (√(1 + x ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (by nlinarith [sq_nonneg x]))
        linarith)
    simp at this; linarith
  have := add_one_le_exp (1 / 2 * arsinh (-z))
  rw [arsinh_neg] at this ⊢; linarith

/-- `tan(s/2)/s ≥ 1/2 + s²/24` -/
theorem tan_half {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 0.81) : 1 / 2 + s ^ 2 / 24 ≤ tan (s / 2) / s := by
  have hS : 0 < sin s := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])
  have hC : 0 < cos (s / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have e : tan (s / 2) * sin s = 1 - cos s := by
    have a1 : sin s = 2 * sin (s / 2) * cos (s / 2) := by rw [← sin_two_mul]; congr 1; ring
    have a2 : cos s = 1 - 2 * sin (s / 2) ^ 2 := by
      rw [show s = 2 * (s / 2) by ring, cos_two_mul, show 2 * (s / 2) / 2 = s / 2 by ring]
      linarith [sin_sq_add_cos_sq (s / 2)]
    rw [a1, a2, tan_eq_sin_div_cos]; field_simp; ring
  have k := le_one_sub_cos h0.le h1
  rw [le_div_iff₀ h0]
  rw [← e] at k
  exact le_of_mul_le_mul_right (by linarith) hS

/-- `A ≥ r(1-cos s)/√(1+z²) ≥ sz/2`, and `z² ≤ s²/8` -/
theorem below_A {r s : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 ≤ 1 / 8) (h0 : 0 ≤ s) (h1 : s ≤ 0.73) :
    r * (1 - cos s) / √(1 + (r * sin s) ^ 2) ≤ Ar r s ∧
    s * (r * sin s) / 2 ≤ r * (1 - cos s) / √(1 + (r * sin s) ^ 2) ∧ (r * sin s) ^ 2 ≤ s ^ 2 / 8 := by
  have hs : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_gt_three])
  have z2 : (r * sin s) ^ 2 ≤ s ^ 2 / 8 := by
    have : sin s ^ 2 ≤ s ^ 2 := by gcongr; exact sin_le h0
    rw [mul_pow]; nlinarith [sq_nonneg (sin s), sq_nonneg r]
  have hp : 0 < √(1 + (r * sin s) ^ 2) := sqrt_pos.2 (by positivity)
  refine ⟨?_, ?_, z2⟩
  · rw [div_le_iff₀ hp]; linarith [le_Ar_sqrt hr h0 (by linarith : s ≤ 0.81)]
  · rw [le_div_iff₀ hp]
    have b := mul_le_mul_of_nonneg_left (le_one_sub_cos h0 (by linarith)) hr
    have q : √(1 + (r * sin s) ^ 2) ≤ 1 + s ^ 2 / 12 := by
      rw [sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (s ^ 2), sq_nonneg s]
    have k := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ s * (r * sin s) / 2)
    linarith

/-- the printed product -/
theorem num_0069 :
    2.66 * 1.061 * 0.589 * 0.13 * (0.13 / 8 + 0.045 * 0.589 ^ 2) < (0.0069:ℝ) := by norm_num
theorem below_J (T : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) :
    (1 + t) ^ (1 / 4 : ℝ) * sgnAng t X Y
        + (X + Y) ^ (1 / 4 : ℝ) * (ang t X Y - ang (X + Y - 1) X Y) ≤ 0 ∧
    2.66 * |(1 + t) ^ (1 / 4 : ℝ) * sgnAng t X Y
        + (X + Y) ^ (1 / 4 : ℝ) * (ang t X Y - ang (X + Y - 1) X Y)| ≤ 0.0069 := by
  refine ⟨?_, (below_core T h h1 ht0 hh).1⟩
  obtain ⟨s, z, D⟩ := below_data T h h1 ht0 hh
  have hW := h.W0
  have ht1 : 0 < 1 + t := by linarith
  have hWq : 0 < (X + Y) ^ (1 / 4 : ℝ) := rpow_pos_of_pos hW _
  obtain ⟨q, hq⟩ : ∃ q, q = ((1 + t) / (X + Y)) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hq0' : 0 ≤ q := by rw [hq]; positivity
  have hq4 : q ^ 4 = (1 + t) / (X + Y) := by
    rw [hq, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hqe : (1 + t) ^ (1 / 4 : ℝ) = (X + Y) ^ (1 / 4 : ℝ) * q := by
    rw [hq, div_rpow ht1.le hW.le]; field_simp
  have g1 := mul_le_mul_of_nonneg_left (root4_lo D.z0 D.z1 hq0' (hq4.trans D.w)) D.s0
  rw [D.hs, hqe, D.L]
  have : 0 ≤ (X + Y) ^ (1 / 4 : ℝ) * (q * s - (s - Ar (rr X Y) s)) :=
    mul_nonneg hWq.le (by linarith [D.A0])
  linarith

/-- the third displayed bound of this part: `.295(t-v+F₀L) ≤ .295W{(rL)²+(rL)L²/3} < .0098W` -/
theorem below_transfer (T : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) :
    let L := ang t X Y - ang (X + Y - 1) X Y
    0 ≤ 0.295 * (t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * L) ∧
    0.295 * (t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * L)
      ≤ 0.295 * (X + Y) * ((rr X Y * L) ^ 2 + rr X Y * L * L ^ 2 / 3) ∧
    0.295 * (X + Y) * ((rr X Y * L) ^ 2 + rr X Y * L * L ^ 2 / 3) < 0.0098 * (X + Y) ∧
    0 ≤ L ∧ L ≤ -sgnAng t X Y ∧ rr X Y * L < 0.13 := by
  intro L
  obtain ⟨-, c1, -, hL0, -⟩ := below_core T h h1 ht0 hh
  obtain ⟨s, z, D⟩ := below_data T h h1 ht0 hh
  have hW := h.W0
  obtain ⟨hr, hr2, hr8, hF0⟩ := h.r2
  have s0 := D.s0; have s1 := D.s1; have z0 := D.z0; have z1 := D.z1
  have hL : L = s - Ar (rr X Y) s := D.L
  change 0 ≤ L at hL0
  have hA0 : 0 ≤ Ar (rr X Y) s := by have := mul_nonneg s0 z0; linarith [D.A0]
  have hLs : L ≤ s := by linarith
  have hrL : rr X Y * L < 0.13 := by
    rw [hL]
    obtain ⟨k1, k2⟩ := b_rL s0 s1 z0 z1 hr.le D.hz
      (le_Ar97 hr.le s0 (by linarith) (by rw [← D.hz]; exact z0) (by rw [← D.hz]; exact z1))
    linarith
  have hS7 : (t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * L) / √(gramD (X + Y - 1) X Y)
      = rr X Y * (1 - cos L) + L - sin L := S7 T h D.tri
  have hF0p : 0 < √(gramD (X + Y - 1) X Y) := by rw [hF0]; positivity
  rw [div_eq_iff hF0p.ne'] at hS7
  change 0 ≤ t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * L at c1
  have hr0 : 0 ≤ rr X Y * L := by positivity
  refine ⟨by linarith, ?_, ?_, hL0, by rw [D.hs]; linarith, hrL⟩
  · rw [hS7, hF0]
    have a1 := one_sub_sq_div_two_le_cos (x := L)
    have a2 := sin_ge_sub_cube hL0
    have a3 : rr X Y * (1 - cos L) + L - sin L ≤ rr X Y * (L ^ 2 / 2) + L ^ 3 / 6 := by
      have : rr X Y * (1 - cos L) ≤ rr X Y * (L ^ 2 / 2) := by gcongr; linarith
      linarith
    have a4 := mul_le_mul_of_nonneg_right a3 (by positivity : 0 ≤ 2 * (X + Y) * rr X Y)
    linarith
  · have b1 : (rr X Y * L) ^ 2 ≤ 0.13 ^ 2 := by gcongr
    have b2 : rr X Y * L * L ^ 2 ≤ 0.13 * 0.589 ^ 2 := by gcongr; linarith
    have : 0.295 * ((rr X Y * L) ^ 2 + rr X Y * L * L ^ 2 / 3) < 0.0098 := by
      norm_num at b1 b2 ⊢; linarith
    have := mul_lt_mul_of_pos_right this hW
    linarith

/-- `.13/r ≤ .26√((1.26-y)/(.24+y))` -/
theorem below_r (h : Two a b c X Y) :
    0.13 / rr X Y ≤ 0.26 * √((1.26 - (b + c) / 2) / (0.24 + (b + c) / 2)) := by
  obtain ⟨hr, hr2, -, -⟩ := h.r2
  have hW := h.W0
  have hH := h.H1
  have hyv := h.yv
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  have e : (1 - X) * (1 - Y) = rr X Y ^ 2 * (2 * (X + Y)) := by rw [hr2]; field_simp
  rw [e] at hH
  generalize (b + c) / 2 = y at *
  generalize rr X Y = r at *
  rw [div_le_iff₀ hr]
  have hq : 0 < 1.26 - y := by linarith
  have k : (0.5 / r) ^ 2 ≤ (1.26 - y) / (0.24 + y) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : r ^ 2 * (2 * (X + Y)) ≤ r ^ 2 * (2 * (1.26 - y)) := by gcongr; linarith
    norm_num; linarith
  have k2 : 0.5 / r ≤ √((1.26 - y) / (0.24 + y)) := le_sqrt_of_sq_le k
  rw [div_le_iff₀ hr] at k2
  linarith
/-- `(.60-1.08y)²(.24+y)` is concave on `[0,.13]` -/
theorem below_concave :
    ConcaveOn ℝ (Set.Icc 0 0.13) (fun y : ℝ => (0.60 - 1.08 * y) ^ 2 * (0.24 + y)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy p q hp hq hpq
  simp only [smul_eq_mul]
  obtain ⟨x0, x1⟩ := hx; obtain ⟨y0, y1⟩ := hy
  have hq' : q = 1 - p := by linarith
  subst hq'
  -- the defect is `p(1-p)(x-y)²` times a positive number
  have e : (0.60 - 1.08 * (p * x + (1 - p) * y)) ^ 2 * (0.24 + (p * x + (1 - p) * y))
      - (p * ((0.60 - 1.08 * x) ^ 2 * (0.24 + x)) + (1 - p) * ((0.60 - 1.08 * y) ^ 2 * (0.24 + y)))
      = p * (1 - p) * (x - y) ^ 2 * (1.016064 - 1.1664 * (x + y + (p * x + (1 - p) * y))) := by ring
  have m : p * x + (1 - p) * y ≤ 0.13 := by nlinarith
  have : 0 ≤ p * (1 - p) * (x - y) ^ 2 * (1.016064 - 1.1664 * (x + y + (p * x + (1 - p) * y))) := by
    apply mul_nonneg (by positivity); linarith
  linarith
theorem below_endpoints :
    0.26 ^ 2 * (1.26 - 0) < (0.60 - 1.08 * 0) ^ 2 * (0.24 + (0:ℝ)) ∧
    0.26 ^ 2 * (1.26 - 0.13) < (0.60 - 1.08 * 0.13) ^ 2 * (0.24 + (0.13:ℝ)) := by norm_num
/-- `.26√((1.26-y)/(.24+y)) < .60 - 1.08y`, by the endpoints and concavity -/
theorem below_60 {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 0.13) :
    0.26 * √((1.26 - y) / (0.24 + y)) < 0.60 - 1.08 * y := by
  have h1 : 0 < 0.60 - 1.08 * y := by linarith
  obtain ⟨e0, e1⟩ := below_endpoints
  obtain ⟨-, cc⟩ := below_concave
  have c := cc (show (0:ℝ) ∈ Set.Icc 0 0.13 from ⟨le_rfl, by norm_num⟩)
    (show (0.13:ℝ) ∈ Set.Icc 0 0.13 from ⟨by norm_num, le_rfl⟩)
    (show 0 ≤ 1 - y / 0.13 by rw [sub_nonneg, div_le_one (by norm_num)]; exact hy)
    (show 0 ≤ y / 0.13 by positivity) (by ring)
  simp only [smul_eq_mul] at c
  have ey : (1 - y / 0.13) * 0 + y / 0.13 * 0.13 = y := by ring
  rw [ey] at c
  obtain ⟨m, hm⟩ : ∃ m, m = y / 0.13 := ⟨_, rfl⟩
  have hym : y = 0.13 * m := by rw [hm]; ring
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have m1 : m ≤ 1 := by rw [hm, div_le_one (by norm_num)]; exact hy
  rw [← hm] at c
  have key : 0.26 ^ 2 * (1.26 - y) < (0.60 - 1.08 * y) ^ 2 * (0.24 + y) := by
    refine lt_of_lt_of_le ?_ c
    have a0 := mul_nonneg (by linarith : 0 ≤ 1 - m) (sub_nonneg.2 e0.le)
    have a1 := mul_nonneg m0 (sub_nonneg.2 e1.le)
    rw [hym]; norm_num at a0 a1 ⊢; nlinarith
  have : √((1.26 - y) / (0.24 + y)) < (0.60 - 1.08 * y) / 0.26 := by
    rw [sqrt_lt' (by positivity), div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [lt_div_iff₀ (by norm_num)] at this; linarith

end KeplerHand.Supported
