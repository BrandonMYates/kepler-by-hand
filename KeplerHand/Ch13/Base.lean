module

public import KeplerHand.Contracts.Ch13
public import KeplerHand.Contracts.Trig

/-! Chapters 13 and 14: the angles on the axis, their derivatives, calculus lemmas. -/

@[expose] public section

set_option linter.style.longLine false
open Real
namespace KeplerHand.Ax

/-- the determinant on the axis, `t = K - s`, `T = (1+u)/2` -/
noncomputable def W (t T : ℝ) : ℝ := gramD t (11 / 27) T
/-- `1/√D` -/
noncomputable def iv (t T : ℝ) : ℝ := (√(W t T))⁻¹

theorem W_eq (t T : ℝ) : W t T = (1 - T ^ 2) * (1 - (11/27)^2) - (t - 11 / 27 * T) ^ 2 := by
  unfold W gramD; ring

theorem W_lb {t T : ℝ} (h1 : -0.207 ≤ t) (h2 : t ≤ 11/27) (h3 : 0.5 ≤ T) (h4 : T ≤ 0.63) :
    0.28 ≤ W t T := by
  rw [W_eq]
  have a : (t - 11/27*T)^2 ≤ 0.464^2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  nlinarith

theorem tri {t T : ℝ} (h1 : -0.207 ≤ t) (h2 : t ≤ 11/27) (h3 : 0.5 ≤ T) (h4 : T ≤ 0.63) :
    TriDots t (11/27) T :=
  ⟨by linarith, by linarith, by norm_num, by norm_num, by linarith, by linarith,
    lt_of_lt_of_le (by norm_num) (W_lb h1 h2 h3 h4)⟩

theorem iv_pos {t T : ℝ} (h : 0 < W t T) : 0 < iv t T := inv_pos.2 (sqrt_pos.2 h)
theorem iv_sq {t T : ℝ} (h : 0 < W t T) : iv t T ^ 2 * W t T = 1 := by
  unfold iv
  rw [inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- monotone comparison on `[0,1]` -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} {b : ℝ} (hf : ∀ x, 0 ≤ x → x ≤ b → HasDerivAt f (f' x) x)
    (h0 : 0 ≤ f 0) (hp : ∀ x, 0 ≤ x → x ≤ b → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ b) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun y hy => (hf y hy.1 hy.2).continuousAt.continuousWithinAt)
      (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Icc] at hy
      exact (hf y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hy
      rw [(hf y hy.1.le hy.2.le).deriv]
      exact hp y hy.1.le hy.2.le
  exact h0.trans (hm ⟨le_rfl, hx.trans hx1⟩ ⟨hx, hx1⟩ hx)

theorem ax_t {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    -0.207 ≤ 11/27 - axm * x ∧ 11/27 - axm * x ≤ 11/27 := by
  unfold axm; constructor <;> nlinarith

theorem dt (x : ℝ) : HasDerivAt (fun x => 11/27 - axm * x) (-axm) x := by
  simpa using ((hasDerivAt_id x).const_mul axm).const_sub (11/27)

theorem dA1 (hd : AngDeriv) {u x : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 0.26) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasDerivAt (fun x => axA1 u (axm * x)) (axm * iv (11/27 - axm * x) ((1+u)/2)) x := by
  obtain ⟨a, b⟩ := ax_t h0 h1
  have T := tri a b (T := (1+u)/2) (by linarith) (by linarith)
  refine (hd _ _ _ _ _ _ x (dt x) (hasDerivAt_const x (11/27)) (hasDerivAt_const x ((1+u)/2)) T).congr_deriv ?_
  unfold iv W; simp [div_eq_mul_inv]

theorem dA2 (hd : AngDeriv) {u x : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 0.26) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasDerivAt (fun x => axA2 u (axm * x)) (axm * (-((1+u)/2 - 11/27*(11/27 - axm * x)) *
      iv (11/27 - axm * x) ((1+u)/2) / (1 - (11/27 - axm * x)^2))) x := by
  obtain ⟨a, b⟩ := ax_t h0 h1
  have T := tri a b (T := (1+u)/2) (by linarith) (by linarith)
  refine (hd _ _ _ _ _ _ x (hasDerivAt_const x (11/27)) (hasDerivAt_const x ((1+u)/2)) (dt x) T.rot).congr_deriv ?_
  rw [gramD_rot]
  unfold iv W; simp only [div_eq_mul_inv]; ring

theorem dA3 (hd : AngDeriv) {u x : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 0.26) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasDerivAt (fun x => axA3 u (axm * x)) (axm * (-(11/27 - (1+u)/2*(11/27 - axm * x)) *
      iv (11/27 - axm * x) ((1+u)/2) / (1 - (11/27 - axm * x)^2))) x := by
  obtain ⟨a, b⟩ := ax_t h0 h1
  have T := tri a b (T := (1+u)/2) (by linarith) (by linarith)
  refine (hd _ _ _ _ _ _ x (hasDerivAt_const x ((1+u)/2)) (dt x) (hasDerivAt_const x (11/27)) T.rot.rot).congr_deriv ?_
  rw [gramD_rot, gramD_rot]
  unfold iv W; simp only [div_eq_mul_inv]; ring

theorem axm_pos : 0 < axm := by unfold axm; norm_num

end KeplerHand.Ax
