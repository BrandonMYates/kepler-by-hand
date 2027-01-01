module

public import KeplerHand.Ch8A.Below1
public import KeplerHand.Ch3B.Printed
public import KeplerHand.Ch3A.Two
public import KeplerHand.Ch2B.Gain
public import KeplerHand.Ch2B.Disp
public import KeplerHand.Ch2B.Angles
public import KeplerHand.Numerics
public import KeplerHand.Trig

/-! Chapter 8, Section 2, "Below the switch", part 2: the reference position and the displacement.
`X Y` are the two contact dots, `v = X + Y - 1`, `F₀ = F(v)`, `L = Z(t) - Z(v)`, `y = (b+c)/2`. -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Supported

theorem trigLibBelow : TrigLib where
  cosAng := cosAng
  sinAng := sinAng
  angRange := angRange
  angDeriv₁ := angDeriv₁
  sgnDeriv := sgnDeriv
  sgnArctan := sgnArctan
  sgnRange := sgnRange
  sinSgn := sinSgn
  height63 := height63
  contactBounds := contactBounds
  contactSlope := contactSlope

section
variable {a b c X Y t : ℝ}

/-! ### `v` and `q_*` -/
theorem v_ge8 (h : Two a b c X Y) : 0.8 * (a + (b + c) / 2) ≤ X + Y - 1 := by
  have := h.vlo; have := h.h₁; have := h.h₂; have := h.h₃; have := h.sum
  nlinarith [sq_nonneg (a - (b + c) / 2), mul_nonneg (by linarith : 0 ≤ a + (b + c) / 2)
    (by linarith : 0 ≤ 0.26 - (a + (b + c) / 2))]
theorem v_sq (h : Two a b c X Y) : a ^ 2 + ((b + c) / 2) ^ 2 ≤ (X + Y - 1) ^ 2 := by
  have h1 := h.vlo; have ha := h.h₁; have := h.h₂; have := h.h₃; have := h.sum
  obtain ⟨y, hy⟩ : ∃ y, y = (b + c) / 2 := ⟨_, rfl⟩
  have hb : b + c = 2 * y := by linarith
  rw [← hy]; rw [hb] at h1
  have hy0 : 0 ≤ y := by linarith
  have h3 : a + y ≤ 0.26 := by linarith
  have h4 : 0 ≤ a + 2 * y / 2 - 1.5 * a * (2 * y) := by nlinarith [mul_nonneg ha hy0]
  calc a ^ 2 + y ^ 2 ≤ (a + 2 * y / 2 - 1.5 * a * (2 * y)) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg ha hy0) (by linarith : 0 ≤ 0.26 - (a + y)),
          mul_nonneg ha hy0, sq_nonneg (a * y)]
    _ ≤ _ := by gcongr
/-- `q_*` -/
noncomputable def qs (X Y : ℝ) : ℝ := (Y - X) / (1 - (X + Y - 1))
theorem qs_le (h : Two a b c X Y) : |qs X Y| ≤ |b - c| / (2 - b - c) := by
  have := h.dq; have := h.v1; have := h.h₁; have := h.h₂; have := h.h₃; have := h.sum
  unfold qs
  rw [abs_div, abs_of_pos (by linarith : 0 < 1 - (X + Y - 1)),
    div_le_div_iff₀ (by linarith) (by linarith)]
  linarith
theorem qs_le' (h : Two a b c X Y) : |qs X Y| ≤ 0.575 * |b - c| := by
  refine (qs_le h).trans ?_
  have := h.h₁; have := h.h₂; have := h.h₃; have := h.sum
  rw [div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (b - c)]
theorem qs_sq (h : Two a b c X Y) : qs X Y ^ 2 ≤ (0.575 * (b - c)) ^ 2 := by
  rw [← sq_abs, ← sq_abs (0.575 * (b - c)), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 0.575)]
  gcongr; exact qs_le' h
theorem bc_le (h : Two a b c X Y) : |b - c| ≤ 2 * (X + Y - 1) := by
  have := h.vy; have := h.h₂; have := h.h₃
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem qs_v (h : Two a b c X Y) : |qs X Y| ≤ 1.15 * (X + Y - 1) := by
  have := qs_le' h; have := bc_le h; linarith
theorem qs_15 (h : Two a b c X Y) : |qs X Y| ≤ 0.15 := by
  have := qs_le' h; have := h.h₁; have := h.h₂; have := h.h₃; have := h.sum
  have : |b - c| ≤ 0.26 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith
theorem qs_sgn (h : Two a b c X Y) (hbc : c ≤ b) : 0 ≤ qs X Y := by
  have h1 := h.dsgn; have := h.v1
  unfold qs
  apply div_nonneg _ (by linarith)
  rcases hbc.eq_or_lt with e | e
  · have := h.dabs; rw [e, sub_self, abs_zero, zero_div] at this
    exact (abs_nonpos_iff.1 this).ge
  · by_contra hc; push Not at hc; nlinarith

/-! ### `F₀` and the cube root -/
theorem F0_q (X Y : ℝ) (h : X + Y - 1 < 1) : gramD (X + Y - 1) X Y =
    (1 + (X + Y - 1)) * (1 - (X + Y - 1)) ^ 2 * (1 - qs X Y ^ 2) / 2 := by
  have : 1 - (X + Y - 1) ≠ 0 := by linarith
  unfold qs gramD; field_simp; ring
theorem F0_minus (h : Two a b c X Y) :
    0.7071 - 0.462 * (a + (b + c) / 2) - 0.36 * (0.575 * (b - c)) ^ 2
      ≤ √(gramD (X + Y - 1) X Y) := by
  have h0 := h.v0; have h1 := h.v1; have h2 := h.vlin
  have hq := qs_sq h
  have hz : (0.575 * (b - c)) ^ 2 ≤ 0.0225 := by
    have := h.h₁; have := h.h₂; have := h.h₃; have := h.sum
    nlinarith
  have hz0 := sq_nonneg (0.575 * (b - c))
  rw [F0_q X Y (by linarith)]
  generalize X + Y - 1 = v at *
  generalize (0.575 * (b - c)) ^ 2 = z at *
  generalize qs X Y ^ 2 = q at *
  have e1 : 0.7071 - 0.462 * (a + (b + c) / 2) - 0.36 * z ≤ 0.7071 - 0.462 * v - 0.36 * z := by
    linarith
  refine e1.trans (le_sqrt_of_sq_le ?_)
  have e2 : (1 + v) * (1 - v) ^ 2 * (1 - z) / 2 ≤ (1 + v) * (1 - v) ^ 2 * (1 - q) / 2 := by
    gcongr
  refine le_trans ?_ e2
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
    mul_nonneg h0 hz0, mul_nonneg hz0 (sub_nonneg.2 hz), mul_nonneg (mul_nonneg h0 h0) hz0,
    mul_nonneg (mul_nonneg h0 hz0) (sub_nonneg.2 h1)]
theorem F0_plus (h : Two a b c X Y) :
    √(gramD (X + Y - 1) X Y) ≤ 0.70711 - 0.3535 * (X + Y - 1) := by
  have h0 := h.v0; have h1 := h.v1
  rw [F0_q X Y (by linarith), sqrt_le_left (by linarith)]
  have := sq_nonneg (qs X Y)
  generalize X + Y - 1 = v at *
  generalize qs X Y ^ 2 = q at *
  have e2 : (1 + v) * (1 - v) ^ 2 * (1 - q) / 2 ≤ (1 + v) * (1 - v) ^ 2 * (1 - 0) / 2 := by
    gcongr
  refine e2.trans ?_
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
theorem F0_578 (h : Two a b c X Y) : 0.578 ≤ √(gramD (X + Y - 1) X Y) := by
  have h0 := h.v0; have h1 := h.v1
  have d1 := h.d2
  have d3 : ((b + c) / 2) ^ 2 ≤ (X + Y - 1) ^ 2 := by
    have := h.vy; have := h.h₂; have := h.h₃; gcongr
  have d4 : ((b + c) / 2) ^ 2 ≤ (0.26 - (X + Y - 1)) ^ 2 := by
    have := h.yv; have := h.h₂; have := h.h₃; gcongr
  have e : gramD (X + Y - 1) X Y = (1 + (X + Y - 1)) * ((1 - (X + Y - 1)) ^ 2 - (Y - X) ^ 2) / 2 := by
    unfold gramD; ring
  rw [e]
  have a1 := d1.trans d3
  have a2 := d1.trans d4
  apply le_sqrt_of_sq_le
  generalize X + Y - 1 = v at *
  generalize (Y - X) ^ 2 = d at *
  have hd : d ≤ 0.26 * (0.26 - v) := by nlinarith
  have hd2 : d ≤ 0.0169 := by
    rcases le_total v 0.13 with hv | hv <;> nlinarith
  rcases le_total v 0.2 with hv | hv
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
theorem cbrt_hi {v : ℝ} (h0 : 0 ≤ v) : (1 + v) ^ (1 / 3 : ℝ) ≤ 1 + v / 3 := by
  have h := rpow_one_add_le_one_add_mul_self (s := v) (by linarith) (p := 1 / 3) (by norm_num)
    (by norm_num)
  linarith
theorem cbrt_lo {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 0.26) : 1 + 0.308 * v ≤ (1 + v) ^ (1 / 3 : ℝ) := by
  rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  norm_num
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

/-! ### Sign of `b_i` -/
/-- sign of `b_i` -/
theorem b_sign (ht : TriDots t X Y) : 0 ≤ (t - (X + Y - 1)) * sgnAng t X Y := by
  rw [sgnArctan t X Y ht]
  have e : rdot t X Y = t - (X + Y - 1) := by unfold rdot; ring
  rw [e]
  have hF := ht.sqrt_pos
  rcases le_total 0 (t - (X + Y - 1)) with h | h
  · exact mul_nonneg h (arctan_nonneg.2 (by positivity))
  · exact mul_nonneg_of_nonpos_of_nonpos h (by
      rw [← arctan_zero]
      exact arctan_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg h hF.le))
end
end KeplerHand.Hex
