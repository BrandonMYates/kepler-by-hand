module

public import KeplerHand.Ch13.Base

/-! Chapter 13, the starting angles, from the cosine of `A_* + d` and Taylor bounds. -/

@[expose] public section

set_option linter.style.longLine false
open Real
namespace KeplerHand.Ax

theorem s3 {x : ℝ} (h : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  have := nonneg_of_deriv (f := fun x => sin x - (x - x^3/6)) (f' := fun x => cos x - (1 - x^2/2)) (b := x)
    (fun y _ _ => by
      refine ((hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y _ _ => by have := one_sub_sq_div_two_le_cos (x := y); linarith) h le_rfl
  linarith
theorem c4 {x : ℝ} (h : 0 ≤ x) : cos x ≤ 1 - x^2/2 + x^4/24 := by
  have := nonneg_of_deriv (f := fun x => 1 - x^2/2 + x^4/24 - cos x) (f' := fun x => sin x - (x - x^3/6)) (b := x)
    (fun y _ _ => by
      refine (((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y)).congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy _ => by have := s3 hy; linarith) h le_rfl
  linarith
theorem s5 {x : ℝ} (h : 0 ≤ x) : sin x ≤ x - x^3/6 + x^5/120 := by
  have := nonneg_of_deriv (f := fun x => x - x^3/6 + x^5/120 - sin x) (f' := fun x => 1 - x^2/2 + x^4/24 - cos x) (b := x)
    (fun y _ _ => by
      refine ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y)).congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy _ => by have := c4 hy; linarith) h le_rfl
  linarith
theorem c6 {x : ℝ} (h : 0 ≤ x) : 1 - x^2/2 + x^4/24 - x^6/720 ≤ cos x := by
  have := nonneg_of_deriv (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) (f' := fun x => x - x^3/6 + x^5/120 - sin x) (b := x)
    (fun y _ _ => by
      refine ((hasDerivAt_cos y).sub ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1 |>.add ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720))).congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy _ => by have := s5 hy; linarith) h le_rfl
  linarith
theorem s7 {x : ℝ} (h : 0 ≤ x) : x - x^3/6 + x^5/120 - x^7/5040 ≤ sin x := by
  have := nonneg_of_deriv (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040)) (f' := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) (b := x)
    (fun y _ _ => by
      refine ((hasDerivAt_sin y).sub ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)).sub ((hasDerivAt_pow 7 y).div_const 5040))).congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy _ => by have := c6 hy; linarith) h le_rfl
  linarith

theorem cosA : cos Astar = 1/3 := cos_arccos (by norm_num) (by norm_num)
theorem sinA : sin Astar = √(8/9) := by unfold Astar; rw [sin_arccos]; norm_num
theorem r89 : 0.9428090415 ≤ √(8/9 : ℝ) ∧ √(8/9 : ℝ) ≤ 0.9428090416 :=
  ⟨le_sqrt_of_sq_le (by norm_num), sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
theorem A_range : 1 < Astar ∧ Astar < 2 := by
  unfold Astar
  constructor
  · have h := c6 (x := 1) (by norm_num)
    have h2 := arccos_lt_arccos (x := 1/3) (y := cos 1) (by norm_num) (by norm_num at h ⊢; linarith) (cos_le_one 1)
    rwa [arccos_cos (by norm_num) (by linarith [pi_gt_three])] at h2
  · have := arccos_lt_pi_div_two.2 (show (0:ℝ) < 1/3 by norm_num)
    linarith [pi_lt_four]

theorem up_start {q d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (h : q ≤ (1 - d^2/2 + d^4/24 - d^6/720)/3 - 0.9428090416 * (d - d^3/6 + d^5/120)) :
    d ≤ arccos q - Astar := by
  have hA := A_range
  have hc : q ≤ cos (Astar + d) := by
    rw [cos_add, cosA, sinA]
    have a := c6 hd
    have b := s5 hd
    have e : √(8/9:ℝ) * sin d ≤ 0.9428090416 * (d - d^3/6 + d^5/120) :=
      mul_le_mul r89.2 b (sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_gt_three])) (by norm_num)
    linarith
  have := arccos_le_arccos hc
  rw [arccos_cos (by linarith) (by linarith [pi_gt_three])] at this
  linarith
theorem lo_start {q d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (h : q ≤ (1 - d^2/2 + d^4/24 - d^6/720)/3 + 0.9428090415 * (d - d^3/6 + d^5/120 - d^7/5040)) :
    -d ≤ arccos q - Astar := by
  have hA := A_range
  have hc : q ≤ cos (Astar - d) := by
    rw [cos_sub, cosA, sinA]
    have a := c6 hd
    have b := s7 hd
    have e : 0.9428090415 * (d - d^3/6 + d^5/120 - d^7/5040) ≤ √(8/9:ℝ) * sin d := by
      refine (mul_le_mul_of_nonneg_left b (by norm_num)).trans ?_
      exact mul_le_mul_of_nonneg_right r89.1 (sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_gt_three]))
    linarith
  have := arccos_le_arccos hc
  rw [arccos_cos (by linarith) (by linarith [pi_gt_three])] at this
  linarith

theorem axA2_zero (u : ℝ) : axA2 u 0 = axA1 u 0 := by
  unfold axA2 axA1; rw [sub_zero, ang_swap]

/-- the quotient defining the first angle at the start -/
theorem q1 {T c : ℝ} (hT0 : 0 ≤ T) (hT : T < 1) (hc : 0 ≤ c)
    (h : (11/27*(1-T))^2 ≤ c^2 * ((1-(11/27)^2)*(1-T^2))) :
    (11/27 - 11/27*T) / (√(1-(11/27)^2) * √(1-T^2)) ≤ c := by
  have h1 : (0:ℝ) < 1-(11/27)^2 := by norm_num
  have h2 : 0 < 1-T^2 := by nlinarith
  rw [← sqrt_mul h1.le, div_le_iff₀ (sqrt_pos.2 (mul_pos h1 h2))]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, sq_sqrt (mul_pos h1 h2).le]
  linarith

theorem axisStart : AxisStart := by
  have a : 0.07933 ≤ axA1 0 0 - Astar := by
    unfold axA1 ang
    apply up_start (by norm_num) (by norm_num)
    rw [sub_zero]
    exact q1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b : 0.12565 ≤ axA1 0.26 0 - Astar := by
    unfold axA1 ang
    apply up_start (by norm_num) (by norm_num)
    rw [sub_zero]
    exact q1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨a, by rwa [axA2_zero], ?_, b, by rwa [axA2_zero], ?_⟩
  · unfold axA3 ang
    apply lo_start (by norm_num) (by norm_num)
    rw [sub_zero, mul_self_sqrt (by norm_num)]; norm_num
  · unfold axA3 ang
    apply lo_start (by norm_num) (by norm_num)
    rw [sub_zero, mul_self_sqrt (by norm_num)]; norm_num

end KeplerHand.Ax
