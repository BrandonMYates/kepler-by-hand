module

public import KeplerHand.Ch7B.Defs

/-! Chapter 7, Section 4: the angle `q(h)`, its two derivatives, the initial arctangent, and the
values of the bound for `V_hh` on the three height intervals. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ch7B

/-- `q' = h / (p √(4p-1))`, `p = 1-h²` -/
noncomputable def Q1 (h : ℝ) : ℝ := h / ((1 - h ^ 2) * √(3 - 4 * h ^ 2))
/-- `q'' = q' (1/h + 2h/p + 4h/(4p-1))` -/
noncomputable def Q2 (h : ℝ) : ℝ := Q1 h * (1 / h + 2 * h / (1 - h ^ 2) + 4 * h / (3 - 4 * h ^ 2))

theorem rad_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 0.85) : 0 < 3 - 4 * h ^ 2 := by nlinarith
theorem p_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 0.85) : 0 < 1 - h ^ 2 := by nlinarith

theorem hasDerivAt_rad {h : ℝ} (h0 : 0 < h) (h1 : h < 0.85) :
    HasDerivAt (fun h : ℝ => √(3 - 4 * h ^ 2)) (-(4 * h) / √(3 - 4 * h ^ 2)) h := by
  have R := rad_pos h0 h1
  have a : HasDerivAt (fun h : ℝ => 3 - 4 * h ^ 2) (-(8 * h)) h :=
    (((hasDerivAt_pow 2 h).const_mul 4).const_sub 3).congr_deriv (by norm_num; ring)
  refine (a.sqrt R.ne').congr_deriv ?_
  have := (sqrt_pos.2 R).ne'
  field_simp; ring

theorem hasDerivAt_p (h : ℝ) : HasDerivAt (fun h : ℝ => 1 - h ^ 2) (-(2 * h)) h :=
  ((hasDerivAt_pow 2 h).const_sub 1).congr_deriv (by norm_num)

theorem hasDerivAt_insQ {h : ℝ} (h0 : 0 < h) (h1 : h < 0.85) : HasDerivAt insQ (Q1 h) h := by
  have R := rad_pos h0 h1
  have P := p_pos h0 h1
  have sP := sqrt_pos.2 P
  have sR := sqrt_pos.2 R
  have eP := sq_sqrt P.le
  have eR := sq_sqrt R.le
  have a : HasDerivAt (fun h : ℝ => 0.5 / √(1 - h ^ 2)) (0.5 * h / ((1 - h ^ 2) * √(1 - h ^ 2))) h := by
    refine (((hasDerivAt_p h).sqrt P.ne').fun_inv sP.ne' |>.const_mul 0.5).congr_deriv ?_
    field_simp
    rw [eP]
  have lt : 0.5 / √(1 - h ^ 2) < 1 := by
    rw [div_lt_one sP]; exact lt_sqrt_of_sq_lt (by nlinarith)
  have gt : 0 < 0.5 / √(1 - h ^ 2) := by positivity
  have e : √(1 - (0.5 / √(1 - h ^ 2)) ^ 2) = √(3 - 4 * h ^ 2) / (2 * √(1 - h ^ 2)) := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity), div_pow, eP]
    field_simp
    rw [eR, eP]; ring
  have := (hasDerivAt_arcsin (by linarith : (0.5 / √(1 - h ^ 2)) ≠ -1) lt.ne).comp h a
  refine this.congr_deriv ?_
  rw [e]; unfold Q1
  field_simp
  norm_num

theorem hasDerivAt_Q1 {h : ℝ} (h0 : 0 < h) (h1 : h < 0.85) : HasDerivAt Q1 (Q2 h) h := by
  have R := rad_pos h0 h1
  have P := p_pos h0 h1
  have sR := sqrt_pos.2 R
  have eR := sq_sqrt R.le
  refine ((hasDerivAt_id h).div ((hasDerivAt_p h).mul (hasDerivAt_rad h0 h1))
    (by simp only [Pi.mul_apply]; positivity)).congr_deriv ?_
  unfold Q2 Q1
  simp only [Pi.mul_apply, id]
  generalize √(3 - 4 * h ^ 2) = u at *
  rw [← eR]
  field_simp
  ring

/-- the derivative of the initial arctangent is `-q'/h` -/
theorem hasDerivAt_first {h : ℝ} (h0 : 0 < h) (h1 : h < 0.85) :
    HasDerivAt (fun h : ℝ => arctan (√(3 - 4 * h ^ 2) / h)) (-Q1 h / h) h := by
  have R := rad_pos h0 h1
  have P := p_pos h0 h1
  have sR := sqrt_pos.2 R
  have eR := sq_sqrt R.le
  refine (((hasDerivAt_rad h0 h1).div (hasDerivAt_id h) h0.ne').arctan).congr_deriv ?_
  unfold Q1
  simp only [Pi.div_apply, id]
  have e : 1 + (√(3 - 4 * h ^ 2) / h) ^ 2 = 3 * (1 - h ^ 2) / h ^ 2 := by
    rw [div_pow, eR]; field_simp; ring
  rw [e]
  generalize √(3 - 4 * h ^ 2) = u at *
  field_simp
  linear_combination (-1 : ℝ) * eR

theorem hasDerivAt_first' {h : ℝ} (h0 : 0 < h) (h1 : h < 0.85) :
    HasDerivAt (fun h : ℝ => -Q1 h / h) (Q1 h / h ^ 2 - Q2 h / h) h := by
  refine ((hasDerivAt_Q1 h0 h1).neg.div (hasDerivAt_id h) h0.ne').congr_deriv ?_
  simp only [id, Pi.neg_apply]
  field_simp; ring

theorem Q1_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 0.85) : 0 < Q1 h := by
  have := rad_pos h0 h1; have := p_pos h0 h1; unfold Q1; positivity

theorem Q1_mono {h b : ℝ} (h0 : 0 < h) (hb : h ≤ b) (b1 : b < 0.85) : Q1 h ≤ Q1 b := by
  have b0 := h0.trans_le hb
  have := rad_pos b0 b1; have := p_pos b0 b1
  have := p_pos h0 (hb.trans_lt b1)
  unfold Q1; gcongr

theorem Q2_eq {h : ℝ} (h0 : 0 < h) : Q2 h = 1 / ((1 - h ^ 2) * √(3 - 4 * h ^ 2)) +
    Q1 h * (2 * h / (1 - h ^ 2) + 4 * h / (3 - 4 * h ^ 2)) := by
  unfold Q2 Q1
  have : h * (1 / h) = 1 := by field_simp
  rw [add_assoc, mul_add, div_mul_eq_mul_div, this]

theorem Q2_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 0.85) : 0 < Q2 h := by
  have := rad_pos h0 h1; have := p_pos h0 h1; have := Q1_pos h0 h1; unfold Q2; positivity

theorem Q2_mono {h b : ℝ} (h0 : 0 < h) (hb : h ≤ b) (b1 : b < 0.85) : Q2 h ≤ Q2 b := by
  have b0 := h0.trans_le hb
  have := rad_pos b0 b1; have := p_pos b0 b1
  have := Q1_mono h0 hb b1; have := Q1_pos b0 b1
  have := p_pos h0 (hb.trans_lt b1); have := rad_pos h0 (hb.trans_lt b1)
  rw [Q2_eq h0, Q2_eq b0]; gcongr

theorem insQ_mono {a h : ℝ} (a0 : 0 < a) (ah : a ≤ h) (h1 : h < 0.85) : insQ a ≤ insQ h := by
  have := p_pos (a0.trans_le ah) h1
  unfold insQ
  apply monotone_arcsin
  gcongr

/-- `q` at the ends: `.699 < q(.63)`, `.78 < q(.71)`, `q(.834) < 1.17` -/
theorem insQ_low : 0.699 < insQ 0.63 := by
  unfold insQ
  rw [lt_arcsin_iff_sin_lt ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ ⟨by
    have : (0:ℝ) ≤ 0.5 / √(1 - 0.63 ^ 2) := by positivity
    linarith, by
    rw [div_le_one (by norm_num)]; exact le_sqrt_of_sq_le (by norm_num)⟩]
  num_bound
theorem insQ_mid : 0.78 < insQ 0.71 := by
  unfold insQ
  rw [lt_arcsin_iff_sin_lt ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ ⟨by
    have : (0:ℝ) ≤ 0.5 / √(1 - 0.71 ^ 2) := by positivity
    linarith, by
    rw [div_le_one (by norm_num)]; exact le_sqrt_of_sq_le (by norm_num)⟩]
  num_bound
theorem insQ_high : insQ 0.834 < 1.17 := by
  unfold insQ
  rw [arcsin_lt_iff_lt_sin ⟨by
    have : (0:ℝ) ≤ 0.5 / √(1 - 0.834 ^ 2) := by positivity
    linarith, by
    rw [div_le_one (by norm_num)]; exact le_sqrt_of_sq_le (by norm_num)⟩
    ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩]
  num_bound

theorem vals_a : Q1 0.70 ≤ 1.346 ∧ Q2 0.70 ≤ 9.25 := by
  unfold Q2 Q1; constructor <;> num_bound
theorem vals_b : Q1 0.77 ≤ 2.387 ∧ Q2 0.77 ≤ 23.9 := by
  unfold Q2 Q1; constructor <;> num_bound
theorem vals_c : Q1 0.834 ≤ 5.8703 ∧ Q2 0.834 ≤ 129.2 := by
  unfold Q2 Q1; constructor <;> num_bound
theorem val_mid : Q1 0.71 < 1.5 := by unfold Q1; num_bound

/-- The bracket `2.218 (2/h)^{1/3} - 2.46/h` increases with `h`: with `z = (2/h)^{1/3}` it is
`2.218 z - 1.23 z³`, decreasing for `z ≥ 1`. `w` is a rational lower bound for `z` at the upper end. -/
theorem bracket_le {h b w : ℝ} (h0 : 0 < h) (hb : h ≤ b) (w1 : 1 ≤ w) (hw : w ^ 3 ≤ 2 / b) :
    2.218 * (2 / h) ^ (1 / 3 : ℝ) - 2.46 / h ≤ 2.218 * w - 1.23 * w ^ 3 := by
  set z := (2 / h) ^ (1 / 3 : ℝ) with hz
  have z0 : 0 ≤ z := by positivity
  have z3 : z ^ 3 = 2 / h := by
    rw [hz, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have wz : w ≤ z := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) z0 (hw.trans ?_)
    rw [z3]; gcongr
  have : 2.46 / h = 1.23 * z ^ 3 := by rw [z3]; ring
  rw [this]
  nlinarith [mul_nonneg (sub_nonneg.2 wz) (by nlinarith : (0:ℝ) ≤ z ^ 2 + z * w + w ^ 2 - 3)]

end KeplerHand.Ch7B
