module

public import KeplerHand.Ch2TwoContacts
public import KeplerHand.Ch2C.Beyond
public import KeplerHand.Numerics

/-! Section 2.3, "Two contacts suffice", as printed. The proof is in `Ch2Switch`, `Circle`,
`CircleCurv`, `CircleCube`, `Ch2TwoContacts`; here are the displayed formulas and side numbers that
those files use in another form. `S = circS h x`, `β = circB h`, `p = 1 - h²`, `J = curvJ (1/3) h`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ch2Printed
open Ch2 Ch2A Lab

/-! ### The switch -/

/-- `C` vanishes for `t ≥ T`, and only there -/
theorem Cedge_eq_zero_iff {l m : Lab} {b c t : ℝ} (hK : 0 ≤ W l b + W m c) (hl : 0 < lam l m b c)
    (ht : -1 ≤ t) : Cedge l m b c t = 0 ↔ TE l m b c ≤ t := by
  have t1 : 0 ≤ 1 + t := by linarith
  rw [Cedge, max_eq_right_iff, sub_nonpos, TE, sub_le_iff_le_add, div_pow, div_le_iff₀ (by positivity)]
  constructor
  · intro h
    have := pow_le_pow_left₀ hK h 3
    rw [mul_pow, cube_root_cube t1] at this; linarith
  · intro h
    refine le_of_cube (by positivity) ?_
    rw [mul_pow, cube_root_cube t1]; linarith

/-- on `HH`, `T` itself increases with `y`, with derivative above `1` -/
theorem HH_T_mono {y y' : ℝ} (y0 : 0 ≤ y) (h : y ≤ y') (y1 : y' ≤ 0.26) : HH.T y ≤ HH.T y' := by
  have := HH.mono ⟨y0, h.trans y1⟩ ⟨y0.trans h, y1⟩ h
  simp only at this; linarith

/-- on `FL`, `λ ≤ B/(1+.30y) < 2.251` -/
theorem lam_FL {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    lam F L b c ≤ FL.B b c / (1 + 0.30 * ((b + c) / 2)) ∧
      FL.B b c / (1 + 0.30 * ((b + c) / 2)) < 2.251 := by
  have y0 : 0 ≤ (b + c) / 2 := by linarith
  have y1 : (b + c) / 2 ≤ 0.26 := by linarith
  have h := cbrt_ge y0 y1
  have p : 0 < 1 + 0.30 * ((b + c) / 2) := by positivity
  constructor
  · exact div_le_div_of_nonneg_left (FL.B_pos b0 c0).le p h
  · rw [div_lt_iff₀ p]; unfold FL.B; linarith

/-- on `c = .26` the contact dot's `b` derivative is at most `1/(2·1.26³) < .26` -/
theorem contact_deriv_top {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) :
    HasDerivAt (fun b => ct b 0.26) ((1 - (1.26 ^ 2 - 1) / (1 + b) ^ 2) / (2 * 1.26)) b ∧
    (1 - (1.26 ^ 2 - 1) / (1 + b) ^ 2) / (2 * 1.26) ≤ 1 / (2 * 1.26 ^ 3) ∧
    (1 : ℝ) / (2 * 1.26 ^ 3) < 0.26 := by
  have x0 : 0 < 1 + b := by linarith
  refine ⟨?_, ?_, by norm_num⟩
  · have h := (hasDerivAt_id b).const_add 1
    have := (((h.pow 2).add_const (1.26 ^ 2 : ℝ)).sub_const 1).div ((h.const_mul 2).mul_const 1.26)
      (by simp only [id]; positivity)
    have e : (fun b : ℝ => ct b 0.26) =
        fun b => ((1 + b) ^ 2 + 1.26 ^ 2 - 1) / (2 * (1 + b) * 1.26) := by
      funext b; unfold ct contact; norm_num
    rw [e]
    refine this.congr_deriv ?_
    simp; field_simp; ring
  · have : (1.26 ^ 2 - 1) / 1.26 ^ 2 ≤ (1.26 ^ 2 - 1) / (1 + b) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      apply pow_le_pow_left₀ x0.le; linarith
    calc _ ≤ (1 - (1.26 ^ 2 - 1) / 1.26 ^ 2) / (2 * 1.26 : ℝ) := by gcongr
      _ = _ := by norm_num

/-! ### The circle -/

/-- `Σ θᵢ = π/2`, so `θᵢ = π/2 -` (planar angle): cosine law for the chords, whose squared lengths
are `2(1-tᵢ)`; the planar angle opposite the first side has cosine `sin θ₁`. -/
theorem planar_angle {h x₁ x₂ x₃ : ℝ} (h0 : 0 < h) (h1 : h < 1) (H : IsComp x₁ x₂ x₃) :
    arccos ((2 * (1 - circT h x₂) + 2 * (1 - circT h x₃) - 2 * (1 - circT h x₁)) /
      (2 * √(2 * (1 - circT h x₂)) * √(2 * (1 - circT h x₃)))) = π / 2 - x₁ := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have c2 := cos_pos_of_abs H.2.1
  have c3 := cos_pos_of_abs H.2.2.1
  have q (x : ℝ) (c : 0 < cos x) : √(2 * (1 - circT h x)) = 2 * √(1 - h ^ 2) * cos x := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by unfold circT; ring_nf; nlinarith [mul_pos p0 (pow_pos c 2)])
      (by positivity)]
    unfold circT; linear_combination (-4 * cos x ^ 2) * Real.sq_sqrt p0.le
  have key : (2 * (1 - circT h x₂) + 2 * (1 - circT h x₃) - 2 * (1 - circT h x₁)) /
      (2 * √(2 * (1 - circT h x₂)) * √(2 * (1 - circT h x₃))) = cos (π / 2 - x₁) := by
    rw [q _ c2, q _ c3, cos_pi_div_two_sub, div_eq_iff (by positivity)]
    linear_combination 2 * circT_id (h := h) H - 8 * sin x₁ * cos x₂ * cos x₃ * Real.sq_sqrt p0.le
  rw [key, arccos_cos (by linarith [(abs_lt.1 H.1).2]) (by linarith [(abs_lt.1 H.1).1])]

/-- "Conversely the prescribed planar angles realize every point of this polygon on the circle":
three unit vectors in one plane at height `h`. -/
theorem realize {h x₁ x₂ x₃ : ℝ} (h0 : 0 < h) (h1 : h < 1) (H : x₁ + x₂ + x₃ = π / 2) :
    ∃ m a b c : V3, ‖m‖ = 1 ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧
      inner ℝ m a = h ∧ inner ℝ m b = h ∧ inner ℝ m c = h ∧
      inner ℝ b c = circT h x₁ ∧ inner ℝ c a = circT h x₂ ∧ inner ℝ a b = circT h x₃ := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  set r := √(1 - h ^ 2) with hr
  have r2 : r ^ 2 = 1 - h ^ 2 := Real.sq_sqrt p0.le
  let P (s : ℝ) : V3 := !₂[r * cos s, r * sin s, h]
  have inn (s t : ℝ) : inner ℝ (P s) (P t) = 1 - 2 * (1 - h ^ 2) * sin ((s - t) / 2) ^ 2 := by
    have e : cos (s - t) = 1 - 2 * sin ((s - t) / 2) ^ 2 := by
      have := cos_two_mul ((s - t) / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      rw [this, cos_sq']; ring
    have : inner ℝ (P s) (P t) = r ^ 2 * cos (s - t) + h ^ 2 := by
      simp only [P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, cos_sub]
      simp; ring
    rw [this, e, r2]; ring
  have nP (s : ℝ) : ‖P s‖ = 1 := by
    have : ‖P s‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inn]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have mP (s : ℝ) : inner ℝ (!₂[0, 0, 1] : V3) (P s) = h := by
    simp [P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  refine ⟨!₂[0, 0, 1], P 0, P (2 * (π / 2 - x₃)), P (-(2 * (π / 2 - x₂))), ?_, nP _, nP _, nP _,
    mP _, mP _, mP _, ?_, ?_, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · rw [inn, circT, show (2 * (π / 2 - x₃) - -(2 * (π / 2 - x₂))) / 2 = π / 2 + x₁ by linarith,
      add_comm, sin_add_pi_div_two]
  · rw [inn, circT, show (-(2 * (π / 2 - x₂)) - 0) / 2 = -(π / 2 - x₂) by ring, sin_neg, neg_sq,
      sin_pi_div_two_sub]
  · rw [inn, circT, show (0 - 2 * (π / 2 - x₃)) / 2 = -(π / 2 - x₃) by ring, sin_neg, neg_sq,
      sin_pi_div_two_sub]

/-- the polygon: `t ≤ c` is `|θ| ≤ φ = arccos √((1-c)/(2p))` -/
theorem cap_iff {h x c : ℝ} (h0 : 0 < h) (h1 : h < 1) (hx : |x| < π / 2)
    (hq : 1 - c ≤ 2 * (1 - h ^ 2)) :
    circT h x ≤ c ↔ |x| ≤ arccos √((1 - c) / (2 * (1 - h ^ 2))) := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have c0 := cos_pos_of_abs hx
  have e : circT h x ≤ c ↔ √((1 - c) / (2 * (1 - h ^ 2))) ≤ cos |x| := by
    rw [cos_abs, Real.sqrt_le_left c0.le, div_le_iff₀ (by positivity), circT]
    constructor <;> intro <;> linarith
  rw [e]
  constructor
  · intro k
    rw [← arccos_cos (abs_nonneg x) (by linarith [pi_pos])]
    exact arccos_le_arccos k
  · intro k
    have q : √((1 - c) / (2 * (1 - h ^ 2))) ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one, one_pow, div_le_one (by positivity)]; exact hq
    have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (arccos_le_pi _) k
    rwa [cos_arccos (by linarith [Real.sqrt_nonneg ((1 - c) / (2 * (1 - h ^ 2)))]) q] at this

/-- `φ < 1.036`, with every contact dot at most `.686` -/
theorem cap_lt {p c : ℝ} (p0 : 0 < p) (p1 : p ≤ 1 - 0.63 ^ 2) (hc : c ≤ 0.6862) :
    arccos √((1 - c) / (2 * p)) < 1.036 := by
  have a : (0.51 : ℝ) ≤ √((1 - c) / (2 * p)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
  exact (arccos_le_arccos a).trans_lt (by num_bound)


/-- a nonpositive `θᵢ`: `tᵢ ≤ tⱼ + t_k - 1` -/
theorem neg_dot_le {h x₁ x₂ x₃ : ℝ} (h0 : 0 < h) (h1 : h < 1) (H : IsComp x₁ x₂ x₃) (n : x₁ ≤ 0) :
    circT h x₁ ≤ circT h x₂ + circT h x₃ - 1 := by
  have i := circT_id (h := h) H
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have c2 := cos_pos_of_abs H.2.1
  have c3 := cos_pos_of_abs H.2.2.1
  have s : sin x₁ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le n (by linarith [(abs_lt.1 H.1).1, pi_pos])
  have : 4 * (1 - h ^ 2) * sin x₁ * cos x₂ * cos x₃ ≤ 0 := by
    have : 0 ≤ (1 - h ^ 2) * cos x₂ * cos x₃ := by positivity
    nlinarith
  linarith

/-- `tⱼ + t_k - 1 ≤ min(.26 + .216 z, .52 - z/2) < .34`, where `z = uⱼ + u_k` -/
theorem neg_dot_bound {u v w : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 0.26) (v0 : 0 ≤ v) (v1 : v ≤ 0.26)
    (w0 : 0 ≤ w) (w1 : w ≤ 0.26) (s : u + v + w ≤ 0.52) :
    ct w u + ct u v - 1 ≤ min (0.26 + 0.216 * (v + w)) (0.52 - (v + w) / 2) ∧
      min (0.26 + 0.216 * (v + w)) (0.52 - (v + w) / 2) < 0.34 := by
  have a := Ch2C.ct_le w0 w1 u0 u1
  have b := Ch2C.ct_le v0 v1 u0 u1
  rw [Ch2C.ct_symm v u] at b
  have half {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) : ct x y ≤ 0.5 + 0.5 * (x + y) := by
    unfold ct contact
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg x0 y0, mul_nonneg (mul_nonneg x0 y0) x0, mul_nonneg (mul_nonneg x0 y0) y0]
  have c := half w0 u0
  have d := half u0 v0
  refine ⟨le_min (by linarith) (by linarith), ?_⟩
  rcases le_total (v + w) 0.363 with g | g
  · exact (min_le_left _ _).trans_lt (by linarith)
  · exact (min_le_right _ _).trans_lt (by linarith)

/-! ### Curvature -/

/-- `S' = p sin 2x`, `S'' = 2p cos 2x` -/
theorem circS_derivs (h x : ℝ) : HasDerivAt (circS h) ((1 - h ^ 2) * sin (2 * x)) x ∧
    HasDerivAt (fun x => (1 - h ^ 2) * sin (2 * x)) (2 * (1 - h ^ 2) * cos (2 * x)) x :=
  ⟨hasDerivAt_circS h x, ((hasDerivAt_sin2 x).const_mul _).congr_deriv (by ring)⟩

theorem two_rpow_split {S : ℝ} (S0 : 0 < S) (q : ℝ) (n : ℕ) (hq : q = n - 1/3) :
    (2 * S) ^ (1/3 : ℝ) / S ^ n = 2 ^ (1/3 : ℝ) / S ^ q := by
  rw [mul_rpow (by norm_num) S0.le, hq, rpow_sub S0, rpow_natCast]
  have : 0 < S ^ (1/3 : ℝ) := by positivity
  field_simp

/-- the first displayed line: `J = 2^{1/3}/(3S^{5/3}) [hS' - (SS'' - ⅔(S')²)β]` -/
theorem J_formula {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x : ℝ) :
    curvJ (1/3) h x = 2 ^ (1/3 : ℝ) / (3 * circS h x ^ (5/3 : ℝ)) *
      (h * ((1 - h ^ 2) * sin (2 * x)) - (circS h x * (2 * (1 - h ^ 2) * cos (2 * x))
        - 2/3 * ((1 - h ^ 2) * sin (2 * x)) ^ 2) * circB h x) := by
  have S := circS_pos h0 h1 x
  have e := two_rpow_split S (5/3) 2 (by norm_num)
  have : 0 < circS h x ^ (5/3 : ℝ) := by positivity
  rw [curvJ, e]; field_simp; ring

/-- `J` is minus the second derivative of `(2S)^{1/3} β` -/
theorem J_second {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) :
    HasDerivAt (fun x => (2 * circS h x) ^ (1/3 : ℝ) * circB h x) (Y1 (1/3) h x) x ∧
      HasDerivAt (Y1 (1/3) h) (-curvJ (1/3) h x) x :=
  ⟨hasDerivAt_Y h0 h1 c _, hasDerivAt_Y1 h0 h1 c _⟩

/-- the second line: `J' = 2^{1/3}S'/(3S^{8/3}) [(4h² - (S')²/9)β - hS'] > 0` for `0 < x` -/
theorem J_deriv {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 < x) (x1 : x < π / 2) :
    HasDerivAt (curvJ (1/3) h) (2 ^ (1/3 : ℝ) * ((1 - h ^ 2) * sin (2 * x)) /
      (3 * circS h x ^ (8/3 : ℝ)) * ((4 * h ^ 2 - ((1 - h ^ 2) * sin (2 * x)) ^ 2 / 9) * circB h x
        - h * ((1 - h ^ 2) * sin (2 * x)))) x ∧
    0 < 2 ^ (1/3 : ℝ) * ((1 - h ^ 2) * sin (2 * x)) / (3 * circS h x ^ (8/3 : ℝ)) *
      ((4 * h ^ 2 - ((1 - h ^ 2) * sin (2 * x)) ^ 2 / 9) * circB h x
        - h * ((1 - h ^ 2) * sin (2 * x))) := by
  have h0 : 0 < h := by linarith
  have c : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], x1⟩
  have S := circS_pos h0 h1 x
  have e := two_rpow_split S (8/3) 3 (by norm_num)
  have q : 0 < circS h x ^ (8/3 : ℝ) := by positivity
  constructor
  · refine (hasDerivAt_curvJ_third h0 h1 c).congr_deriv ?_
    rw [e]; field_simp
  · have p0 : 0 < 1 - h ^ 2 := by nlinarith
    have s0 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine mul_pos (by positivity) ?_
    have b := circB_ge h0 h1 x0.le x1
    have s2 : sin (2 * x) < 2 * x := sin_lt (by linarith)
    have pl : 1 - h ^ 2 ≤ 0.6031 := by nlinarith
    have s1 : sin (2 * x) ^ 2 ≤ 1 := sin_sq_le_one _
    generalize sin (2 * x) = σ at *
    set p := 1 - h ^ 2 with hp
    have q1 : (p * σ) ^ 2 ≤ p ^ 2 := by
      rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 s1)]
    have q2 : 2 * p < 4 * h ^ 2 - (p * σ) ^ 2 / 9 := by nlinarith
    have : 2 * p * x < (4 * h ^ 2 - (p * σ) ^ 2 / 9) * circB h x :=
      calc 2 * p * x < (4 * h ^ 2 - (p * σ) ^ 2 / 9) * x := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left b (by linarith)
    have : h * (p * σ) ≤ p * σ := by nlinarith [mul_pos p0 s0]
    nlinarith

/-- `(S')² = 4(S-h²)(1-S)` -/
theorem S'_sq (h x : ℝ) :
    ((1 - h ^ 2) * sin (2 * x)) ^ 2 = 4 * (circS h x - h ^ 2) * (1 - circS h x) := by
  unfold circS; rw [sin_two_mul]
  linear_combination (4 * (1 - h ^ 2) ^ 2 * sin x ^ 2) * sin_sq_add_cos_sq x

theorem J_zero (h : ℝ) : curvJ (1/3) h 0 = 0 := curvJ_zero _ h

/-- `S' ≤ min(p, 2pθ)` -/
theorem S'_le {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (x0 : 0 ≤ x) :
    (1 - h ^ 2) * sin (2 * x) ≤ min (1 - h ^ 2) (2 * (1 - h ^ 2) * x) := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  refine le_min (by nlinarith [sin_le_one (2 * x)]) ?_
  nlinarith [sin_le (by linarith : 0 ≤ 2 * x)]

/-- `4h² - p²/9 > 2p` -/
theorem four_h {h : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) :
    2 * (1 - h ^ 2) < 4 * h ^ 2 - (1 - h ^ 2) ^ 2 / 9 := by
  have : 0.3969 ≤ h ^ 2 := by nlinarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have : (1 - h ^ 2) ^ 2 ≤ 1 - h ^ 2 := by nlinarith
  linarith

/-- `B = 2 sin²x (1 + 2 sin²x)/(3 sin 2x)` -/
noncomputable def Bb (x : ℝ) : ℝ := 2 * sin x ^ 2 * (1 + 2 * sin x ^ 2) / (3 * sin (2 * x))

/-- `J/(hp)` with the bracket `1 - (2cot 2x + B) hβ + Bβ/h` -/
theorem J_bracket {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (x0 : 0 < x) (x1 : x < π / 2) :
    curvJ (1/3) h x / (h * (1 - h ^ 2)) =
      2 ^ (1/3 : ℝ) * sin (2 * x) / (3 * circS h x ^ (5/3 : ℝ)) *
        (1 - (2 * cot (2 * x) + Bb x) * h * circB h x + Bb x * circB h x / h) := by
  have S := circS_pos h0 h1 x
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have s0 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [J_formula h0 h1]
  have q : 0 < circS h x ^ (5/3 : ℝ) := by positivity
  generalize circS h x ^ (5/3 : ℝ) = Q at *
  generalize circB h x = β
  have e : cos (2 * x) = 1 - 2 * sin x ^ 2 := by rw [cos_two_mul, cos_sq']; ring
  have e' : sin (2 * x) ^ 2 = 4 * sin x ^ 2 * (1 - sin x ^ 2) := by
    rw [sin_two_mul, ← cos_sq']; ring
  rw [cot_eq_cos_div_sin, e, Bb]
  unfold circS
  generalize sin (2 * x) = σ at *
  field_simp
  rw [e']
  ring

/-- the bracket is positive, and `2 cot 2x + B > 0` -/
theorem bracket_pos {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 < x) (x1 : x < π / 2) :
    0 < 1 - (2 * cot (2 * x) + Bb x) * h * circB h x + Bb x * circB h x / h ∧
      0 < 2 * cot (2 * x) + Bb x := by
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have S := circS_pos h0 h1 x
  have s0 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  constructor
  · have J : 0 < curvJ (1/3) h x := by
      have := curvJ_third_strictMono hh h1 ⟨le_rfl, by linarith [pi_pos]⟩ ⟨x0.le, x1⟩ x0
      rwa [curvJ_zero] at this
    have := div_pos J (mul_pos h0 p0)
    rw [J_bracket h0 h1 x0 x1] at this
    exact pos_of_mul_pos_right this (by positivity)
  · have c : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], x1⟩
    have e : 2 * cot (2 * x) + Bb x = 2 * cos x ^ 2 * (3 - 2 * sin x ^ 2) / (3 * sin (2 * x)) := by
      rw [cot_eq_cos_div_sin, Bb, cos_two_mul, cos_sq']; field_simp; ring
    have : sin x ^ 2 ≤ 1 := sin_sq_le_one x
    have : 0 < 3 - 2 * sin x ^ 2 := by linarith
    rw [e]; positivity

/-- `arctan t ≥ t/(1+t²)` for `t ≥ 0`; `hβ` increases with `h` -/
theorem arctan_lower {t : ℝ} (t0 : 0 ≤ t) : t / (1 + t ^ 2) ≤ arctan t := by
  have h1 : sin (2 * arctan t) ≤ 2 * arctan t := sin_le (by linarith [arctan_nonneg.2 t0])
  have : sin (2 * arctan t) = 2 * (t / (1 + t ^ 2)) := by
    rw [sin_two_mul, sin_arctan, cos_arctan]
    have : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
    rw [mul_assoc, div_mul_div_comm, this, mul_one]
  linarith

theorem h_beta_mono {h h' x : ℝ} (h0 : 0 < h) (hle : h ≤ h') (x0 : 0 ≤ x) (x1 : x < π / 2) :
    h * circB h x ≤ h' * circB h' x :=
  mul_arctan_mono (tan_nonneg_of_nonneg_of_le_pi_div_two x0 x1.le) h0 hle

/-! ### A nonpositive angle -/

/-- One angle is `-s ≤ 0`, the dots are below `.686`: either partner exceeds `s + .53`,
`s < .501`, `h < .83`, and `h < .75` if `s > .30`. -/
theorem neg_angle {h s x₂ x₃ : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (H : IsComp (-s) x₂ x₃)
    (s0 : 0 ≤ s) (T2 : circT h x₂ ≤ 0.686) (T3 : circT h x₃ ≤ 0.686) :
    s + 0.53 < x₂ ∧ s + 0.53 < x₃ ∧ s < 0.501 ∧ h < 0.83 ∧ (0.30 < s → h < 0.75) := by
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have pl : 1 - h ^ 2 ≤ 1 - 0.63 ^ 2 := by nlinarith
  have pa := pi_gt_d4
  have pb := pi_lt_d4
  have sm := H.2.2.2
  have q0 {x : ℝ} (hx : |x| < π / 2) (T : circT h x ≤ 0.686) : 0.314 ≤ 2 * (1 - h ^ 2) := by
    unfold circT at T; nlinarith [cos_sq_le_one x]
  -- `φ ≤ arccos √(.314/(2p)) < 1.0358`
  have cap {x : ℝ} (hx : |x| < π / 2) (T : circT h x ≤ 0.686) : x < 1.0358 := by
    have := (cap_iff h0 h1 hx (by linarith [q0 hx T])).1 T
    refine (le_abs_self x).trans_lt (this.trans_lt ?_)
    have a : (0.5102 : ℝ) ≤ √((1 - 0.686) / (2 * (1 - h ^ 2))) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
    exact (arccos_le_arccos a).trans_lt (by num_bound)
  have u2 := cap H.2.1 T2
  have u3 := cap H.2.2.1 T3
  norm_num at pa pb u2 u3 ⊢
  -- `max φ ≥ π/4 + s/2`
  have big : 0.314 ≤ (1 - h ^ 2) * (1 - sin s) := by
    have key (m : ℝ) (Tm : circT h m ≤ 0.686) (lo : (π / 2 + s) / 2 ≤ m) (hi : m ≤ 1.036) :
        0.314 ≤ (1 - h ^ 2) * (1 - sin s) := by
      have c : cos (2 * m) ≤ cos (π / 2 + s) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith) (by norm_num at *; linarith) (by linarith)
      rw [add_comm, cos_add_pi_div_two, cos_two_mul] at c
      have Tm' : 1 - 2 * (1 - h ^ 2) * cos m ^ 2 ≤ 0.686 := Tm
      nlinarith
    rcases le_total x₂ x₃ with g | g
    · exact key x₃ T3 (by linarith) (by norm_num; linarith)
    · exact key x₂ T2 (by linarith) (by norm_num; linarith)
  have ss0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi s0 (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by nlinarith, fun g => ?_⟩
  have sl : 0.293 ≤ sin s := by
    have a := sin_gt_sub_cube (x := 0.3) (by norm_num)
    have b : sin 0.3 ≤ sin s :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by norm_num at g ⊢; linarith)
    norm_num at a b ⊢; linarith
  nlinarith

/-- the four test values, strict -/
theorem test_table : cubeG 0.63 0.30 < 0.193 ∧ 0.280 < cubeG 0.83 0.53 ∧
    cubeG 0.63 0.501 < 0.610 ∧ 0.940 < cubeG 0.75 0.83 := by
  unfold cubeG curvJ circS circB
  norm_num only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> num_bound

/-- "Even multiplying losses by 2.251 and gains by 1.77 leaves positive curvature" -/
theorem losses_gains : (2.251 * 0.193 : ℝ) < 1.77 * 0.280 ∧ (2.251 * 0.610 : ℝ) < 1.77 * 0.940 ∧
    (2.251 * 0.610 : ℝ) < 2 * 0.86 := by norm_num

/-- the other positive branch: `-Kβ''/(hp) = K sin 2x/S² > 2(.86)` at a partner `x` -/
theorem other_branch {h x K : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hK : 2 ≤ K) (x0 : 0.53 ≤ x)
    (x1 : x ≤ 1.036) :
    K * curvJ 0 h x / (h * (1 - h ^ 2)) = K * sin (2 * x) / circS h x ^ 2 ∧
      2 * 0.86 < K * sin (2 * x) / circS h x ^ 2 := by
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have S := circS_pos h0 h1 x
  constructor
  · unfold curvJ; rw [rpow_zero]; field_simp; ring
  · have s : 0.861 < sin (2 * x) := by num_bound
    have S1 : circS h x ≤ 1 := by unfold circS; nlinarith [sin_sq_le_one x]
    have S2 : circS h x ^ 2 ≤ 1 := by nlinarith
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

end KeplerHand.Ch2Printed
