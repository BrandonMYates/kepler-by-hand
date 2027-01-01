module

public import KeplerHand.Contracts.Circle

/-! Chapter 3 (`Supported.tex`), "Verification of (S7a)": the first two lines of the table (S7a).

Notation of the paper: `p = 1-h²`, `a = p/h²`, `z = sin²θ`, `X = 1+az`, `V = (1+a)z/(1-z)`,
`T = 3+(a-2)z`, `R = 2^{1/4}/(4h^{5/2})`. The paper's `J_{1/4}` is `curvJ (1/4) h θ / p`.

* `eta_eq`, `eta_lower`, `eta_upper`: `η = arctan √V/√V = ∫₀¹ (1+Vr²)⁻¹ dr`, and
  `3/(3+V) ≤ η ≤ 1 - V/(3(1+V))` by the tangent and the chord in `r²`.
* `core`: `J_{1/4} = R sin(2θ) f` with `f = X^{-7/4}(2-Lη)`, `L` = `Lcoef`.
* `rpow_taylor`, `quadRem_mono`, `quadRem_end`, `pow_upper`, `pow_lower`: the bounds
  `1+1.75az ≤ X^{7/4} ≤ Q` (`Qup`) and `X^{7/4} ≥ Q₋` (`Qlow`).
* `N1`, `N2`: `2-Lη` at the upper and lower endpoint of `η`; `N1_form`, `N2_form` are the
  forms stated in the paper, `N1_concave`, `N2_concave`, `Qup_convex` the convexity in `a`.
* `N1_zero`, `N2_zero`: the comparison at `a = 0`, from `L ≤ 1`.
* `polyP1`, `polyP2` are `P₁`, `P₂`; `table_*` the six printed rows; `P*_nonneg_*` their signs.
* `N2_deriv`, `N2_deriv_le`: `∂ₐN₂` and its bound `1.75z`; `cubic_1` to `cubic_4` the four cubics.
Everything except `Rq`, `s7a_lower`, `s7a_upper` is in the namespace `S7a`.
* `s7a_lower` is the line "`f` at least `c`", `s7a_upper` the line "`f` at most `b`". -/

@[expose] public section

set_option linter.all false

open Set
namespace KeplerHand
namespace Supported

/-- `R = 2^{1/4} / (4 h^{5/2})` -/
noncomputable def Rq (h : ℝ) : ℝ := 2 ^ (1/4:ℝ) / (4 * h ^ (5/2:ℝ))

namespace S7a

/-! ### The angular factor `η` -/

/-- `η = ∫₀¹ (1+Vr²)⁻¹ dr`, with value one at `V = 0` -/
noncomputable def eta (V : ℝ) : ℝ := ∫ r in (0:ℝ)..1, (1 + V * r^2)⁻¹

/-- `η = arctan √V / √V`, with `T = √V` -/
theorem eta_eq {T : ℝ} (hT : 0 < T) : eta (T^2) = Real.arctan T / T := by
  have hd : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r => Real.arctan (T * r) / T) ((1 + T^2 * r^2)⁻¹) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => T * r) T r := by simpa using (hasDerivAt_id r).const_mul T
    refine ((h1.arctan).div_const T).congr_deriv ?_
    have : 0 < 1 + (T*r)^2 := by positivity
    rw [mul_pow] at this ⊢
    field_simp
  have hc : Continuous fun r : ℝ => (1 + T^2 * r^2)⁻¹ :=
    Continuous.inv₀ (f := fun r : ℝ => 1 + T^2 * r^2) (by fun_prop) (fun r => by positivity)
  rw [eta, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp

private theorem eta_int {V : ℝ} (hV : 0 ≤ V) :
    IntervalIntegrable (fun r : ℝ => (1 + V * r^2)⁻¹) MeasureTheory.volume 0 1 :=
  (Continuous.inv₀ (f := fun r : ℝ => 1 + V * r^2) (by fun_prop) (fun r => by positivity)).intervalIntegrable _ _

private theorem quad_int (A B : ℝ) : ∫ r in (0:ℝ)..1, (A + B * r^2) = A + B / 3 := by
  rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp; ring

/-- the tangent of `u ↦ 1/(1+Vu)` at `u = 1/3`, for `u = r²` -/
theorem eta_lower {V : ℝ} (hV : 0 ≤ V) : 3 / (3 + V) ≤ eta V := by
  have h0 : 0 < 3 + V := by linarith
  have e : 3 / (3 + V) = ∫ r in (0:ℝ)..1, ((3/(3+V) + 3*V/(3+V)^2) + (-(9*V/(3+V)^2)) * r^2) := by
    rw [quad_int]; field_simp; ring
  rw [e, eta]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (by apply Continuous.intervalIntegrable; fun_prop) (eta_int hV) fun r _ => ?_
  have h1 : 0 < 1 + V * r^2 := by positivity
  have : (1 + V*r^2)⁻¹ - ((3/(3+V) + 3*V/(3+V)^2) + (-(9*V/(3+V)^2)) * r^2)
      = V^2 * (3*r^2 - 1)^2 / ((3+V)^2 * (1 + V*r^2)) := by field_simp; ring
  have h2 : 0 ≤ V^2 * (3*r^2 - 1)^2 / ((3+V)^2 * (1 + V*r^2)) := by positivity
  linarith

/-- the chord of `u ↦ 1/(1+Vu)` on `[0,1]`, for `u = r²` -/
theorem eta_upper {V : ℝ} (hV : 0 ≤ V) : eta V ≤ 1 - V / (3 * (1 + V)) := by
  have h0 : 0 < 1 + V := by linarith
  have e : 1 - V / (3 * (1 + V)) = ∫ r in (0:ℝ)..1, (1 + (-(V/(1+V))) * r^2) := by
    rw [quad_int]; field_simp; ring
  rw [e, eta]
  refine intervalIntegral.integral_mono_on (by norm_num) (eta_int hV)
    (by apply Continuous.intervalIntegrable; fun_prop) fun r hr => ?_
  have h1 : 0 < 1 + V * r^2 := by positivity
  have h3 : 0 ≤ 1 - r^2 := by nlinarith [hr.1, hr.2]
  have : (1 + (-(V/(1+V))) * r^2) - (1 + V*r^2)⁻¹
      = V^2 * r^2 * (1 - r^2) / ((1+V) * (1 + V*r^2)) := by field_simp; ring
  have h2 : 0 ≤ V^2 * r^2 * (1 - r^2) / ((1+V) * (1 + V*r^2)) := by positivity
  linarith

/-- lower endpoint for `η`, at `V = (1+a)z/(1-z)` -/
noncomputable def etaLo (a z : ℝ) : ℝ := 3 / (3 + (1+a)*z/(1-z))
/-- upper endpoint for `η`, at `V = (1+a)z/(1-z)` -/
noncomputable def etaHi (a z : ℝ) : ℝ :=
  1 - ((1+a)*z/(1-z)) / (3 * (1 + (1+a)*z/(1-z)))
/-- `L = 3/2 - (1+z)X/(2(1-z))` -/
noncomputable def Lcoef (a z : ℝ) : ℝ := 3/2 - (1+z)*(1+a*z)/(2*(1-z))

private theorem etaLo_eq {a z : ℝ} (h1 : z < 1) (hT : 0 < 3+(a-2)*z) :
    etaLo a z = 3*(1-z)/(3+(a-2)*z) := by
  have h : 1 - z ≠ 0 := by linarith
  have e : 3 + (1+a)*z/(1-z) = (3+(a-2)*z)/(1-z) := by field_simp; ring
  rw [etaLo, e]; field_simp

private theorem etaHi_eq {a z : ℝ} (h1 : z < 1) (hX : 0 < 1+a*z) :
    etaHi a z = 1 - (1+a)*z/(3*(1+a*z)) := by
  have h : 1 - z ≠ 0 := by linarith
  have e : 1 + (1+a)*z/(1-z) = (1+a*z)/(1-z) := by field_simp; ring
  rw [etaHi, e]; field_simp

/-- `J_{1/4} = R sin(2θ) f` with `f = X^{-7/4}(2 - Lη)`, and `η` between its two bounds. Here
`curvJ (1/4) h x = (1-h²) J_{1/4}`, and `V = (1+a)z/(1-z) = (tan θ / h)²`. -/
private theorem core (h x : ℝ) (h0 : 0 < h) (x0 : 0 < x) (x1 : x < Real.pi / 2) :
    ∃ η : ℝ, etaLo ((1-h^2)/h^2) (Real.sin x^2) ≤ η ∧ η ≤ etaHi ((1-h^2)/h^2) (Real.sin x^2) ∧
      curvJ (1/4) h x = Rq h * ((1-h^2) * Real.sin (2*x)) *
        ((2 - Lcoef ((1-h^2)/h^2) (Real.sin x^2) * η)
          / (1 + (1-h^2)/h^2 * Real.sin x^2)^(7/4:ℝ)) := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, x1⟩
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi x0 (by linarith [Real.pi_pos])
  set s := Real.sin x with hsd
  set c := Real.cos x with hcd
  have hsc : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq x
  have hz : 1 - s^2 = c^2 := by linarith
  have hXe : 1 + (1-h^2)/h^2 * s^2 = (h^2 + (1-h^2)*s^2)/h^2 := by field_simp
  have hS : 0 < h^2 + (1-h^2)*s^2 := by nlinarith [mul_pos (pow_pos h0 2) (pow_pos hc 2), pow_pos hs 2]
  have hX : 0 < 1 + (1-h^2)/h^2 * s^2 := by rw [hXe]; positivity
  set X := 1 + (1-h^2)/h^2 * s^2 with hXd
  have hSX : h^2 + (1-h^2)*s^2 = h^2 * X := by rw [hXe]; field_simp
  have hT : 0 < s / c / h := by positivity
  set T := s / c / h with hTd
  have hV : T^2 = (1 + (1-h^2)/h^2) * s^2 / (1 - s^2) := by
    rw [hz, hTd]; field_simp; ring
  have hη := eta_eq hT
  refine ⟨Real.arctan T / T, ?_, ?_, ?_⟩
  · rw [← hη, hV, etaLo]; exact eta_lower (by rw [← hV]; positivity)
  · rw [← hη, hV, etaHi]; exact eta_upper (by rw [← hV]; positivity)
  · have hB : circB h x = T * (Real.arctan T / T) := by
      rw [circB, Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hT.ne']
    have hc2 : Real.cos (2*x) = 1 - 2*s^2 := by
      rw [Real.cos_two_mul]; rw [← hcd]; linarith
    have hs2 : Real.sin (2*x) = 2*s*c := Real.sin_two_mul x
    have hCS : circS h x = h^2 * X := hSX
    generalize Real.arctan T / T = η at *
    have hpw : (2 * circS h x) ^ (1/4:ℝ) = 2^(1/4:ℝ) * h^(1/2:ℝ) * X^(1/4:ℝ) := by
      rw [hCS, Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) hX.le,
        ← Real.rpow_natCast h 2, ← Real.rpow_mul h0.le]; norm_num; ring
    have hh : h^(5/2:ℝ) = h^2 * h^(1/2:ℝ) := by
      rw [← Real.rpow_natCast h 2, ← Real.rpow_add h0]; norm_num
    have hk : h^(1/2:ℝ) * h^(1/2:ℝ) = h := by rw [← Real.rpow_add h0]; norm_num
    have hk0 : 0 < h^(1/2:ℝ) := by positivity
    have hY4 : X^(1/4:ℝ) * (X^(1/4:ℝ))^3 = X := by
      rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
    have hY0 : 0 < X^(1/4:ℝ) := by positivity
    have h74 : X^(7/4:ℝ) = X * (X^(1/4:ℝ))^3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]
      nth_rewrite 2 [← Real.rpow_one X]
      rw [← Real.rpow_add hX]; norm_num
    have hLc : Lcoef ((1-h^2)/h^2) (s^2) = (3*(1-s^2) - (1+s^2)*X)/(2*(1-s^2)) := by
      rw [Lcoef, ← hXd, hz]; field_simp
    rw [h74, hLc]
    unfold curvJ Rq
    rw [hpw, hh, hB, hc2, hs2, hCS]
    generalize X^(1/4:ℝ) = Y at *
    generalize h^(1/2:ℝ) = k at *
    generalize (2:ℝ)^(1/4:ℝ) = g at *
    have hp : (1-h^2) * s^2 = h^2 * (X - 1) := by linarith
    have h1 : (1 - 2 * (1/4:ℝ)) * h * ((1-h^2) * (2*s*c)) -
        1/4 * (h^2*X*(2*(1-h^2)*(1-2*s^2)) - (1-1/4)*((1-h^2)*(2*s*c))^2) * (T*η)
        = h*(1-h^2)*s*c/2 * (2 - (3*(1-s^2) - (1+s^2)*X)/(2*(1-s^2)) * η) := by
      have e : ((1-h^2)*(2*s*c))^2 = 4*(1-h^2)*c^2*(h^2*(X-1)) := by rw [← hp]; ring
      rw [e, hTd, hz]
      field_simp
      rw [← hz]
      ring
    rw [h1]
    have h2 : g*k*Y/(h^2*X)^2 * (h*(1-h^2)*s*c/2) = g/(4*(h^2*k)) * ((1-h^2)*(2*s*c)) / (X*Y^3) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (4*h^3*g*(1-h^2)*s*c*X/2) * (k*k) * hY4 + (2*h^3*g*(1-h^2)*s*c*X^2) * hk
    rw [← mul_assoc, h2]
    ring


/-! ### The power `X^{7/4}` -/

/-- the integral in the quadratic Taylor remainder of `(1+w)^m`, divided by `w²` -/
noncomputable def quadRem (m w : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, (1-t) * (m*(m-1)*(1+t*w)^(m-2))

private theorem rem_int (m : ℝ) {w : ℝ} (w0 : 0 ≤ w) :
    IntervalIntegrable (fun t : ℝ => (1-t) * (m*(m-1)*(1+t*w)^(m-2))) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  refine ((continuous_const.sub continuous_id).continuousOn).mul (continuousOn_const.mul ?_)
  refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
  have := mul_nonneg ht.1 w0
  positivity

theorem rpow_taylor (m : ℝ) {w : ℝ} (w0 : 0 ≤ w) :
    (1+w)^m = 1 + m*w + w^2 * quadRem m w := by
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun t : ℝ => (1-t)*(w*(m*(1+t*w)^(m-1))) + (1+t*w)^m)
      (w^2 * ((1-t) * (m*(m-1)*(1+t*w)^(m-2)))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hb : 0 < 1 + t*w := by have := mul_nonneg ht.1 w0; positivity
    have h1 : HasDerivAt (fun t : ℝ => 1 + t*w) w t := by
      simpa using ((hasDerivAt_id t).mul_const w).const_add 1
    have h2 := h1.rpow_const (p := m-1) (Or.inl hb.ne')
    have h3 := h1.rpow_const (p := m) (Or.inl hb.ne')
    have h4 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    refine ((h4.mul ((h2.const_mul m).const_mul w)).add h3).congr_deriv ?_
    rw [show m - 1 - 1 = m - 2 by ring]
    ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((rem_int m w0).const_mul _)
  rw [intervalIntegral.integral_const_mul] at this
  rw [quadRem, this]
  simp; ring

/-- "The quadratic remainder divided by `(az)²` is increasing" (three-quarter power). -/
theorem quadRem_mono {w w' : ℝ} (w0 : 0 ≤ w) (h : w ≤ w') : quadRem (3/4) w ≤ quadRem (3/4) w' := by
  refine intervalIntegral.integral_mono_on (by norm_num) (rem_int _ w0)
    (rem_int _ (w0.trans h)) fun t ht => ?_
  have h1 : 0 < 1 + t*w := by have := mul_nonneg ht.1 w0; positivity
  have h2 : (1+t*w')^((3/4:ℝ)-2) ≤ (1+t*w)^((3/4:ℝ)-2) :=
    Real.rpow_le_rpow_of_nonpos h1 (by nlinarith [ht.1]) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
  nlinarith

/-- its limiting value at zero is `-3/32` -/
theorem quadRem_zero : quadRem (3/4) 0 = -3/32 := by
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (-3/16)*(t - t^2/2))
      ((1-t) * ((3/4:ℝ)*(3/4-1)*(1+t*0)^((3/4:ℝ)-2))) t := by
    intro t _
    refine (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).const_mul (-3/16)).congr_deriv ?_
    simp; ring
  rw [quadRem, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (rem_int _ le_rfl)]
  norm_num

/-- at `az = 1.064` it is below `-.063` -/
theorem quadRem_end : quadRem (3/4) 1.064 < -0.063 := by
  have h := rpow_taylor (3/4) (w := 1.064) (by norm_num)
  have h2 : ((1:ℝ)+1.064)^(3/4:ℝ) < 1 + 3/4*1.064 - 0.063*1.064^2 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h] at h2
  nlinarith

/-- `Q = X(1 + .75az - .063a²z²)` -/
noncomputable def Qup (a z : ℝ) : ℝ := (1+a*z)*(1 + 3/4*(a*z) - 63/1000*(a*z)^2)
/-- `Q₋ = 1 + 1.75az + .6a²z²` -/
noncomputable def Qlow (a z : ℝ) : ℝ := 1 + 7/4*(a*z) + 3/5*(a*z)^2

/-- `X^{7/4} ≤ Q` -/
theorem pow_upper {a z : ℝ} (w0 : 0 ≤ a*z) (w1 : a*z ≤ 1.064) :
    (1+a*z)^(7/4:ℝ) ≤ Qup a z := by
  have h0 : 0 < 1 + a*z := by linarith
  have e : (1+a*z)^(7/4:ℝ) = (1+a*z) * (1+a*z)^(3/4:ℝ) := by
    nth_rewrite 2 [← Real.rpow_one (1+a*z)]
    rw [← Real.rpow_add h0]; norm_num
  rw [e, Qup, rpow_taylor (3/4) w0]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have := (quadRem_mono w0 w1).trans quadRem_end.le
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (a*z))]

/-- `(21/16)(1+.228)^{-1/4} > 1.2` -/
theorem taylor_const : 1.2 < 21/16 * ((1:ℝ)+0.228)^(-(1/4):ℝ) := by
  have h : ((1:ℝ)+0.228)^(1/4:ℝ) < 21/16/1.2 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hp : 0 < ((1:ℝ)+0.228)^(1/4:ℝ) := by positivity
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, lt_div_iff₀ hp]
  rw [lt_div_iff₀ (by norm_num)] at h
  linarith

/-- `X^{7/4} ≥ Q₋` for `az ≤ .228`, by Taylor's formula -/
theorem pow_lower {a z : ℝ} (w0 : 0 ≤ a*z) (w1 : a*z ≤ 0.228) :
    Qlow a z ≤ (1+a*z)^(7/4:ℝ) := by
  rw [rpow_taylor (7/4) w0, Qlow]
  have e : (0.6:ℝ) = ∫ t in (0:ℝ)..1, (1-t)*1.2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num
  have h : 0.6 ≤ quadRem (7/4) (a*z) := by
    rw [e]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable; fun_prop) (rem_int _ w0) fun t ht => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
    have h1 : 0 < 1 + t*(a*z) := by have := mul_nonneg ht.1 w0; positivity
    have h2 : ((1:ℝ)+0.228)^(-(1/4):ℝ) ≤ (1+t*(a*z))^((7/4:ℝ)-2) := by
      rw [show (7/4:ℝ)-2 = -(1/4) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos h1 (by nlinarith [ht.1, ht.2]) (by norm_num)
    have := taylor_const
    norm_num at h2 this ⊢
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (a*z))]

/-- `1 + 1.75az ≤ X^{7/4}`, the lower half of the displayed bound -/
theorem pow_tangent {a z : ℝ} (w0 : 0 ≤ a*z) : 1 + 1.75*(a*z) ≤ (1+a*z)^(7/4:ℝ) := by
  have := one_add_mul_self_le_rpow_one_add (s := a*z) (by linarith) (p := 7/4) (by norm_num)
  norm_num at this ⊢; linarith

/-! ### `2 - Lη` at the two endpoints -/

/-- `N₁`: `2 - Lη` with the upper endpoint for `η` -/
noncomputable def N1 (a z : ℝ) : ℝ := 2 - Lcoef a z * etaHi a z
/-- `N₂`: `2 - Lη` with the lower endpoint for `η` -/
noncomputable def N2 (a z : ℝ) : ℝ := 2 - Lcoef a z * etaLo a z

/-- `N₁` is affine in `X`, less `(1-z)/(2X)` -/
theorem N1_form {a z : ℝ} (h1 : z < 1) (hX : 0 < 1+a*z) :
    N1 a z = (1 + (1+z)/6 + (1+z)/(3*(1-z))*(1+a*z)) - (1-z)/(2*(1+a*z)) := by
  have h : 1 - z ≠ 0 := by linarith
  have e : (1+a)*z = (1+a*z) - (1-z) := by ring
  rw [N1, etaHi_eq h1 hX, Lcoef, e]
  generalize 1 + a*z = X at *
  field_simp; ring

/-- `N₂` is a constant less a positive multiple of `1/(X+2(1-z))` -/
theorem N2_form {a z : ℝ} (h1 : z < 1) (hT : 0 < (1+a*z)+2*(1-z)) :
    N2 a z = (2 + 3*(1+z)/2) - (1-z)*(15/2+3*z)/((1+a*z)+2*(1-z)) := by
  have h : 1 - z ≠ 0 := by linarith
  have e : 3+(a-2)*z = (1+a*z)+2*(1-z) := by ring
  rw [N2, etaLo_eq h1 (by rw [e]; exact hT), Lcoef, e]
  generalize 1 + a*z = X at *
  field_simp; ring

private theorem inv_chord {p q s t : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : 1/(s*p+t*q) ≤ s*(1/p) + t*(1/q) := by
  have hr : 0 < s*p + t*q := by
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      linarith
    · have := mul_pos hs hp; have := mul_nonneg ht hq.le; linarith
  have e : s*(1/p) + t*(1/q) - 1/(s*p+t*q) = s*t*(p-q)^2/(p*q*(s*p+t*q)) := by
    obtain rfl : t = 1 - s := by linarith
    field_simp; ring
  have : 0 ≤ s*t*(p-q)^2/(p*q*(s*p+t*q)) := by positivity
  linarith

theorem N1_concave {z : ℝ} (z0 : 0 ≤ z) (z1 : z < 1) : ConcaveOn ℝ (Icc 0 1.52) (fun a => N1 a z) := by
  refine ⟨convex_Icc _ _, fun a ha b hb s t hs ht hst => ?_⟩
  have hp : 0 < 1 + a*z := by have := mul_nonneg ha.1 z0; positivity
  have hq : 0 < 1 + b*z := by have := mul_nonneg hb.1 z0; positivity
  have hm : 1 + (s*a+t*b)*z = s*(1+a*z)+t*(1+b*z) := by linear_combination (-1)*hst
  have hr : 0 < 1 + (s*a+t*b)*z := by
    have := mul_nonneg (add_nonneg (mul_nonneg hs ha.1) (mul_nonneg ht hb.1)) z0; positivity
  simp only [smul_eq_mul]
  rw [N1_form z1 hp, N1_form z1 hq, N1_form z1 hr]
  have h := mul_le_mul_of_nonneg_left (inv_chord hp hq hs ht hst) (show 0 ≤ (1-z)/2 by linarith)
  have e : ∀ x : ℝ, (1-z)/(2*x) = (1-z)/2*(1/x) := fun x => by
    rw [div_mul_div_comm, mul_one]
  rw [e, e, e, hm]
  generalize (1+z)/(3*(1-z)) = g
  linear_combination h + (1+(1+z)/6)*hst

theorem N2_concave {z : ℝ} (z0 : 0 ≤ z) (z1 : z < 1) : ConcaveOn ℝ (Icc 0 1.52) (fun a => N2 a z) := by
  refine ⟨convex_Icc _ _, fun a ha b hb s t hs ht hst => ?_⟩
  have hp : 0 < (1 + a*z)+2*(1-z) := by have := mul_nonneg ha.1 z0; linarith
  have hq : 0 < (1 + b*z)+2*(1-z) := by have := mul_nonneg hb.1 z0; linarith
  have hm : (1 + (s*a+t*b)*z)+2*(1-z) = s*((1+a*z)+2*(1-z))+t*((1+b*z)+2*(1-z)) := by
    linear_combination (-(3-2*z))*hst
  have hr : 0 < (1 + (s*a+t*b)*z)+2*(1-z) := by
    have := mul_nonneg (add_nonneg (mul_nonneg hs ha.1) (mul_nonneg ht hb.1)) z0; linarith
  simp only [smul_eq_mul]
  rw [N2_form z1 hp, N2_form z1 hq, N2_form z1 hr]
  have h := mul_le_mul_of_nonneg_left (inv_chord hp hq hs ht hst)
    (show 0 ≤ (1-z)*(15/2+3*z) by have : 0 ≤ 1-z := by linarith
                                  positivity)
  have e : ∀ x : ℝ, (1-z)*(15/2+3*z)/x = (1-z)*(15/2+3*z)*(1/x) := fun x => by
    rw [mul_one_div]
  rw [e, e, e, hm]
  linear_combination h + (2 + 3*(1+z)/2)*hst

/-- "The expression `Q` is convex in `a`." -/
theorem Qup_convex {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.70) :
    ConvexOn ℝ (Icc 0 1.52) (fun a => Qup a z) := by
  refine ⟨convex_Icc _ _, fun a ha b hb s t hs ht hst => ?_⟩
  simp only [smul_eq_mul, Qup]
  obtain rfl : t = 1 - s := by linarith
  have h1 : a*z ≤ 1.064 := by nlinarith [ha.1, ha.2]
  have h2 : b*z ≤ 1.064 := by nlinarith [hb.1, hb.2]
  have h3 : 0 ≤ a*z := mul_nonneg ha.1 z0
  have h4 : 0 ≤ b*z := mul_nonneg hb.1 z0
  have k : 0 ≤ s*(1-s)*(a*z-b*z)^2*(0.687 - 0.063*((a*z)*(1+s)+(b*z)*(1+(1-s)))) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1+s by linarith),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1+(1-s) by linarith)]
  linear_combination k

/-- `L ≤ 1` at `a = 0`, so `Nᵢ ≥ 1 = Q` there -/
private theorem N_zero {z e : ℝ} (z0 : 0 ≤ z) (z1 : z < 1) (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    1 ≤ 2 - Lcoef 0 z * e := by
  have hL : Lcoef 0 z ≤ 1 := by
    have : 0 < 1 - z := by linarith
    have e : 1 - Lcoef 0 z = z / (1-z) := by unfold Lcoef; field_simp; ring
    have : 0 ≤ z / (1-z) := by positivity
    linarith
  nlinarith

theorem N1_zero {z c : ℝ} (z0 : 0 ≤ z) (z1 : z < 1) (hc : c ≤ 1) : c * Qup 0 z ≤ N1 0 z := by
  have h : etaHi 0 z = 1 - z/3 := by rw [etaHi_eq z1 (by simp)]; simp
  have := N_zero z0 z1 (e := etaHi 0 z) (by rw [h]; linarith) (by rw [h]; linarith)
  simp only [Qup, N1]; simp; linarith

theorem N2_zero {z c : ℝ} (z0 : 0 ≤ z) (z1 : z < 1) (hc : c ≤ 1) : c * Qup 0 z ≤ N2 0 z := by
  have hd : 0 < 3 + (0-2)*z := by linarith
  have h := etaLo_eq (a := 0) z1 hd
  have := N_zero z0 z1 (e := etaLo 0 z) (by rw [h]; exact div_nonneg (by linarith) hd.le)
    (by rw [h, div_le_one hd]; linarith)
  simp only [Qup, N2]; simp; linarith

/-! ### The polynomials `P₁`, `P₂` and the coefficient table -/

/-- `P₁ = 12X(1-z) - B(3+(2a-1)z) - 6cQX(1-z)` with `B = 3(1-z) - (1+z)X` -/
noncomputable def polyP1 (a c z : ℝ) : ℝ :=
  12*(1+a*z)*(1-z) - (3*(1-z)-(1+z)*(1+a*z))*(3+(2*a-1)*z) - 6*c*Qup a z*(1+a*z)*(1-z)
/-- `P₂ = 4T - 3B - 2cQT` with `T = 3+(a-2)z` -/
noncomputable def polyP2 (a c z : ℝ) : ℝ :=
  4*(3+(a-2)*z) - 3*(3*(1-z)-(1+z)*(1+a*z)) - 2*c*Qup a z*(3+(a-2)*z)

/-- `P₁` is `N₁ - cQ` times the positive denominator `6X(1-z)` -/
theorem P1_eq {a c z : ℝ} (z1 : z < 1) (hX : 0 < 1+a*z) :
    N1 a z - c * Qup a z = polyP1 a c z / (6*(1+a*z)*(1-z)) := by
  have h : 1 - z ≠ 0 := by linarith
  have e1 : (1+a)*z = (1+a*z) - 1 + z := by ring
  have e2 : (2*a-1)*z = 2*((1+a*z) - 1) - z := by ring
  rw [N1, etaHi_eq z1 hX, Lcoef, polyP1, e1, e2]
  generalize Qup a z = q
  generalize 1+a*z = X at *
  have hX' := hX.ne'
  field_simp; ring

/-- `P₂` is `N₂ - cQ` times the positive denominator `2T` -/
theorem P2_eq {a c z : ℝ} (z1 : z < 1) (hT : 0 < 3+(a-2)*z) :
    N2 a z - c * Qup a z = polyP2 a c z / (2*(3+(a-2)*z)) := by
  have h : 1 - z ≠ 0 := by linarith
  rw [N2, etaLo_eq z1 hT, Lcoef, polyP2]
  generalize Qup a z = q
  generalize 3+(a-2)*z = T at *
  have hX' := hT.ne'
  field_simp; ring

/-- Row `a = 1.25`, `c = 1`, `i = 1`, `z₀ = 0` of the coefficient table: the coefficients in
powers of `w = z - z₀`, and that each is within `.001` of the printed entry `0 1.125 -5.597 17.409 8.235 -.923`.
Powers not listed have coefficient exactly zero. -/
theorem table_125_1 : (∀ w : ℝ, polyP1 1.25 1 (0 + w) =
      (9/8:ℝ)*w^1 + (-1791/320:ℝ)*w^2 + (5571/320:ℝ)*w^3 + (8433/1024:ℝ)*w^4 + (-945/1024:ℝ)*w^5) ∧
    |(9/8:ℝ) - (1.125)| ≤ 0.001 ∧
    |(-1791/320:ℝ) - (-5.597)| ≤ 0.001 ∧
    |(5571/320:ℝ) - (17.409)| ≤ 0.001 ∧
    |(8433/1024:ℝ) - (8.235)| ≤ 0.001 ∧
    |(-945/1024:ℝ) - (-0.923)| ≤ 0.001 := by
  refine ⟨fun w => by unfold polyP1 Qup; ring, ?_⟩
  norm_num [abs_le]

/-- Row `a = 1.25`, `c = 1`, `i = 2`, `z₀ = 0` of the coefficient table: the coefficients in
powers of `w = z - z₀`, and that each is within `.001` of the printed entry `0 1.125 .591 2.348 -.185 0`.
Powers not listed have coefficient exactly zero. -/
theorem table_125_2 : (∀ w : ℝ, polyP2 1.25 1 (0 + w) =
      (9/8:ℝ)*w^1 + (189/320:ℝ)*w^2 + (1503/640:ℝ)*w^3 + (-189/1024:ℝ)*w^4) ∧
    |(9/8:ℝ) - (1.125)| ≤ 0.001 ∧
    |(189/320:ℝ) - (0.591)| ≤ 0.001 ∧
    |(1503/640:ℝ) - (2.348)| ≤ 0.001 ∧
    |(-189/1024:ℝ) - (-0.185)| ≤ 0.001 := by
  refine ⟨fun w => by unfold polyP2 Qup; ring, ?_⟩
  norm_num [abs_le]

/-- Row `a = 1.40`, `c = 0.985`, `i = 1`, `z₀ = 0.21` of the coefficient table: the coefficients in
powers of `w = z - z₀`, and that each is within `.001` of the printed entry `.051 .190 7.565 29.701 10.048 -1.430`.
Powers not listed have coefficient exactly zero. -/
theorem table_140_1 : (∀ w : ℝ, polyP1 1.40 0.985 (0.21 + w) =
      (32067311905701567/625000000000000000:ℝ)*w^0 + (237944749497567/1250000000000000:ℝ)*w^1 + (47279047453767/6250000000000:ℝ)*w^2 + (1856301922167/62500000000:ℝ)*w^3 + (12559894767/1250000000:ℝ)*w^4 + (-89396433/62500000:ℝ)*w^5) ∧
    |(32067311905701567/625000000000000000:ℝ) - (0.051)| ≤ 0.001 ∧
    |(237944749497567/1250000000000000:ℝ) - (0.190)| ≤ 0.001 ∧
    |(47279047453767/6250000000000:ℝ) - (7.565)| ≤ 0.001 ∧
    |(1856301922167/62500000000:ℝ) - (29.701)| ≤ 0.001 ∧
    |(12559894767/1250000000:ℝ) - (10.048)| ≤ 0.001 ∧
    |(-89396433/62500000:ℝ) - (-1.430)| ≤ 0.001 := by
  refine ⟨fun w => by unfold polyP1 Qup; ring, ?_⟩
  norm_num [abs_le]

/-- Row `a = 1.40`, `c = 0.985`, `i = 2`, `z₀ = 0` of the coefficient table: the coefficients in
powers of `w = z - z₀`, and that each is within `.001` of the printed entry `.090 .503 -.862 2.613 -.204 0`.
Powers not listed have coefficient exactly zero. -/
theorem table_140_2 : (∀ w : ℝ, polyP2 1.40 0.985 (0 + w) =
      (9/100:ℝ)*w^0 + (201/400:ℝ)*w^1 + (-2155083/2500000:ℝ)*w^2 + (4083219/1562500:ℝ)*w^3 + (-12770919/62500000:ℝ)*w^4) ∧
    |(9/100:ℝ) - (0.090)| ≤ 0.001 ∧
    |(201/400:ℝ) - (0.503)| ≤ 0.001 ∧
    |(-2155083/2500000:ℝ) - (-0.862)| ≤ 0.001 ∧
    |(4083219/1562500:ℝ) - (2.613)| ≤ 0.001 ∧
    |(-12770919/62500000:ℝ) - (-0.204)| ≤ 0.001 := by
  refine ⟨fun w => by unfold polyP2 Qup; ring, ?_⟩
  norm_num [abs_le]

/-- Row `a = 1.52`, `c = 0.965`, `i = 1`, `z₀ = 0.25` of the coefficient table: the coefficients in
powers of `w = z - z₀`, and that each is within `.001` of the printed entry `.026 .091 11.626 36.431 12.201 -1.947`.
Powers not listed have coefficient exactly zero. -/
theorem table_152_1 : (∀ w : ℝ, polyP1 1.52 0.965 (0.25 + w) =
      (64290745251/2500000000000:ℝ)*w^0 + (56735417187/625000000000:ℝ)*w^1 + (908316890469/78125000000:ℝ)*w^2 + (711547786101/19531250000:ℝ)*w^3 + (119152744083/9765625000:ℝ)*w^4 + (-4753719117/2441406250:ℝ)*w^5) ∧
    |(64290745251/2500000000000:ℝ) - (0.026)| ≤ 0.001 ∧
    |(56735417187/625000000000:ℝ) - (0.091)| ≤ 0.001 ∧
    |(908316890469/78125000000:ℝ) - (11.626)| ≤ 0.001 ∧
    |(711547786101/19531250000:ℝ) - (36.431)| ≤ 0.001 ∧
    |(119152744083/9765625000:ℝ) - (12.201)| ≤ 0.001 ∧
    |(-4753719117/2441406250:ℝ) - (-1.947)| ≤ 0.001 := by
  refine ⟨fun w => by unfold polyP1 Qup; ring, ?_⟩
  norm_num [abs_le]

/-- Row `a = 1.52`, `c = 0.965`, `i = 2`, `z₀ = 0.54` of the coefficient table: the coefficients in
powers of `w = z - z₀`, and that each is within `.001` of the printed entry `.083 .104 1.933 2.309 -.205 0`.
Powers not listed have coefficient exactly zero. -/
theorem table_152_2 : (∀ w : ℝ, polyP2 1.52 0.965 (0.54 + w) =
      (635828822579337/7629394531250000:ℝ)*w^0 + (31632845188623/305175781250000:ℝ)*w^1 + (2949200057559/1525878906250:ℝ)*w^2 + (281825125137/122070312500:ℝ)*w^3 + (-250195743/1220703125:ℝ)*w^4) ∧
    |(635828822579337/7629394531250000:ℝ) - (0.083)| ≤ 0.001 ∧
    |(31632845188623/305175781250000:ℝ) - (0.104)| ≤ 0.001 ∧
    |(2949200057559/1525878906250:ℝ) - (1.933)| ≤ 0.001 ∧
    |(281825125137/122070312500:ℝ) - (2.309)| ≤ 0.001 ∧
    |(-250195743/1220703125:ℝ) - (-0.205)| ≤ 0.001 := by
  refine ⟨fun w => by unfold polyP2 Qup; ring, ?_⟩
  norm_num [abs_le]


/-- positivity from a negative discriminant -/
private theorem quad_pos {A B C : ℝ} (hA : 0 < A) (hd : B^2 - 4*A*C < 0) (x : ℝ) :
    0 ≤ C + B*x + A*x^2 := by
  have h : 0 ≤ 4*A*(C + B*x + A*x^2) := by nlinarith [sq_nonneg (2*A*x+B)]
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h

/-- Unshifted row: `z(c₁ + c₂z + c₃z² + c₄z³ - c₅z⁴)`; the loss is absorbed by the preceding term
and the quadratic that is left has negative discriminant. -/
theorem P1_nonneg_125 {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.70) : 0 ≤ polyP1 1.25 1 z := by
  have h := table_125_1.1 z
  rw [zero_add] at h
  have q := quad_pos (A := (5571/320:ℝ)) (B := -1791/320) (C := 9/8) (by norm_num) (by norm_num) z
  have l : 0 ≤ z^3*((8433/1024:ℝ) - 945/1024*z) := mul_nonneg (by positivity) (by linarith)
  have := mul_nonneg z0 (add_nonneg q l)
  rw [h]; linear_combination this

/-- Unshifted row; here the coefficients before the last are positive. -/
theorem P2_nonneg_125 {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.70) : 0 ≤ polyP2 1.25 1 z := by
  have h := table_125_2.1 z
  rw [zero_add] at h
  have l : 0 ≤ z^3*((1503/640:ℝ) - 189/1024*z) := mul_nonneg (by positivity) (by linarith)
  have q : 0 ≤ 9/8*z + 189/320*z^2 := by positivity
  rw [h]; linear_combination q + l

/-- Shifted row, `w = z - .21`: the terms of degree at least two are at least `1.31w²`. -/
theorem P1_nonneg_140 {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.70) : 0 ≤ polyP1 1.40 0.985 z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = 0.21 + w := ⟨z - 0.21, by ring⟩
  rw [table_140_1.1 w]
  have l : 0 ≤ w^4*((12559894767/1250000000:ℝ) - 89396433/62500000*w) :=
    mul_nonneg (by positivity) (by linarith)
  have m : 1.31*w^2 ≤ 47279047453767/6250000000000*w^2 + 1856301922167/62500000000*w^3 := by
    nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ 0.21 + w from z0), sq_nonneg w]
  have q := quad_pos (A := (1.31:ℝ)) (B := 237944749497567/1250000000000000)
    (C := 32067311905701567/625000000000000000) (by norm_num) (by norm_num) w
  linear_combination q + l + m

/-- Unshifted row with constant term `.090`. -/
theorem P2_nonneg_140 {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.70) : 0 ≤ polyP2 1.40 0.985 z := by
  have h := table_140_2.1 z
  rw [zero_add] at h
  have q := quad_pos (A := (2.4:ℝ)) (B := -2155083/2500000) (C := 201/400) (by norm_num) (by norm_num) z
  have l : 0 ≤ z^2*((4083219/1562500 - 2.4:ℝ) - 12770919/62500000*z) :=
    mul_nonneg (by positivity) (by norm_num at z1 ⊢; linarith)
  have := mul_nonneg z0 (add_nonneg q l)
  rw [h]; linear_combination this

/-- Shifted row, `w = z - .25`: the terms of degree at least two are at least `2.49w²`. -/
theorem P1_nonneg_152 {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.70) : 0 ≤ polyP1 1.52 0.965 z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = 0.25 + w := ⟨z - 0.25, by ring⟩
  rw [table_152_1.1 w]
  have l : 0 ≤ w^4*((119152744083/9765625000:ℝ) - 4753719117/2441406250*w) :=
    mul_nonneg (by positivity) (by linarith)
  have m : 2.49*w^2 ≤ 908316890469/78125000000*w^2 + 711547786101/19531250000*w^3 := by
    nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ 0.25 + w from z0), sq_nonneg w]
  have q := quad_pos (A := (2.49:ℝ)) (B := 56735417187/625000000000)
    (C := 64290745251/2500000000000) (by norm_num) (by norm_num) w
  linear_combination q + l + m

/-- Shifted row, `w = z - .54`: the terms of degree at least two are at least `.62w²`. -/
theorem P2_nonneg_152 {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.70) : 0 ≤ polyP2 1.52 0.965 z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = 0.54 + w := ⟨z - 0.54, by ring⟩
  rw [table_152_2.1 w]
  have hw : w^2 ≤ 0.54^2 := by nlinarith
  have m : 0.62*w^2 ≤ 2949200057559/1525878906250*w^2 + 281825125137/122070312500*w^3
      + (-250195743/1220703125)*w^4 := by
    nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ 0.54 + w from z0),
      mul_nonneg (sq_nonneg w) (sub_nonneg.2 hw), sq_nonneg w]
  have q := quad_pos (A := (0.62:ℝ)) (B := 31632845188623/305175781250000)
    (C := 635828822579337/7629394531250000) (by norm_num) (by norm_num) w
  linear_combination q + m

/-! ### The lower bound -/

/-- From the two ends `a = 0`, `a = A` to all of `[0,A]`, by concavity. -/
private theorem lower_aux {A a c z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.70) (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (a0 : 0 ≤ a) (ha : a ≤ A) (hA : A ≤ 1.52)
    (p1 : 0 ≤ polyP1 A c z) (p2 : 0 ≤ polyP2 A c z) :
    c * Qup a z ≤ N1 a z ∧ c * Qup a z ≤ N2 a z := by
  have z1' : z < 1 := by linarith
  have hA0 : 0 ≤ A := a0.trans ha
  have hAz : 0 ≤ A*z := mul_nonneg hA0 z0
  have hz' : 0 < 1 - z := by linarith
  have hX : 0 < 1 + A*z := by linarith
  have hT : 0 < 3 + (A-2)*z := by nlinarith
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1.52 := ⟨le_rfl, by norm_num⟩
  have mA : A ∈ Icc (0:ℝ) 1.52 := ⟨hA0, hA⟩
  have hQ : ConvexOn ℝ (Icc 0 1.52) (fun a => c * Qup a z) := by
    simpa [smul_eq_mul] using (Qup_convex z0 z1).smul hc0
  have e1 : 0 ≤ N1 A z - c * Qup A z := by rw [P1_eq z1' hX]; positivity
  have e2 : 0 ≤ N2 A z - c * Qup A z := by rw [P2_eq z1' hT]; positivity
  have k1 := ((N1_concave z0 z1').sub hQ).min_le_of_mem_Icc m0 mA ⟨a0, ha⟩
  have k2 := ((N2_concave z0 z1').sub hQ).min_le_of_mem_Icc m0 mA ⟨a0, ha⟩
  simp only [Pi.sub_apply] at k1 k2
  have f1 := N1_zero z0 z1' hc
  have f2 := N2_zero z0 z1' hc
  exact ⟨sub_nonneg.1 ((le_min (sub_nonneg.2 f1) e1).trans k1),
    sub_nonneg.1 ((le_min (sub_nonneg.2 f2) e2).trans k2)⟩

/-- `f ≥ c` when both `Nᵢ ≥ cQ` -/
private theorem f_lower {a c z η : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.70) (hc0 : 0 ≤ c)
    (a0 : 0 ≤ a) (a1 : a ≤ 1.52) (hlo : etaLo a z ≤ η) (hhi : η ≤ etaHi a z)
    (h : c * Qup a z ≤ N1 a z ∧ c * Qup a z ≤ N2 a z) :
    c ≤ (2 - Lcoef a z * η)/(1+a*z)^(7/4:ℝ) := by
  have haz : 0 ≤ a*z := mul_nonneg a0 z0
  have hq := mul_le_mul_of_nonneg_left (pow_upper haz (by nlinarith)) hc0
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
  refine hq.trans ?_
  rcases le_total 0 (Lcoef a z) with hL | hL
  · exact h.1.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hhi hL) 2)
  · exact h.2.trans (sub_le_sub_left (mul_le_mul_of_nonpos_left hlo hL) 2)

private theorem a_bounds {h : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) :
    0 < (1-h^2)/h^2 ∧ (1-h^2)/h^2 ≤ 1.52 := by
  have h0 : 0 < h := by linarith
  constructor
  · apply div_pos <;> nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

private theorem Rq_pos {h : ℝ} (h0 : 0 < h) : 0 < Rq h := by unfold Rq; positivity

/-- First line of the table (S7a): `f ≥ c` for all `z ≤ .70`, up through each upper limit of `a`. -/
theorem _root_.KeplerHand.Supported.s7a_lower (h x : ℝ) (h63 : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 ≤ x) (x1 : x < Real.pi / 2)
    (hz : Real.sin x ^ 2 ≤ 0.70) :
    ((1-h^2)/h^2 ≤ 1.25 → 1 * Rq h * ((1-h^2) * Real.sin (2*x)) ≤ curvJ (1/4) h x) ∧
    ((1-h^2)/h^2 ≤ 1.40 → 0.985 * Rq h * ((1-h^2) * Real.sin (2*x)) ≤ curvJ (1/4) h x) ∧
    ((1-h^2)/h^2 ≤ 1.52 → 0.965 * Rq h * ((1-h^2) * Real.sin (2*x)) ≤ curvJ (1/4) h x) := by
  rcases x0.eq_or_lt with rfl | x0
  · simp [curvJ, circB]
  have h0 : 0 < h := by linarith
  obtain ⟨a0, a1⟩ := a_bounds h63 h1
  obtain ⟨η, hlo, hhi, hJ⟩ := core h x h0 x0 x1
  have hs2 : 0 ≤ Real.sin (2*x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hz0 : 0 ≤ Real.sin x ^ 2 := sq_nonneg _
  have hW : 0 ≤ Rq h * ((1-h^2) * Real.sin (2*x)) :=
    mul_nonneg (Rq_pos h0).le (mul_nonneg (by nlinarith) hs2)
  simp only [mul_assoc _ (Rq h) _]
  rw [hJ]
  generalize Rq h * ((1-h^2) * Real.sin (2*x)) = V at *
  clear hJ hs2
  generalize Real.sin x ^ 2 = z at *
  generalize (1-h^2)/h^2 = a at *
  refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_⟩
  · have k := f_lower hz0 hz (by norm_num) a0.le a1 hlo hhi (lower_aux hz0 hz (by norm_num) (by norm_num)
      a0.le ha (by norm_num) (P1_nonneg_125 hz0 hz) (P2_nonneg_125 hz0 hz))
    nlinarith [mul_le_mul_of_nonneg_left k hW]
  · have k := f_lower hz0 hz (by norm_num) a0.le a1 hlo hhi (lower_aux hz0 hz (by norm_num) (by norm_num)
      a0.le ha (by norm_num) (P1_nonneg_140 hz0 hz) (P2_nonneg_140 hz0 hz))
    nlinarith [mul_le_mul_of_nonneg_left k hW]
  · have k := f_lower hz0 hz (by norm_num) a0.le a1 hlo hhi (lower_aux hz0 hz (by norm_num) (by norm_num)
      a0.le ha (by norm_num) (P1_nonneg_152 hz0 hz) (P2_nonneg_152 hz0 hz))
    nlinarith [mul_le_mul_of_nonneg_left k hW]

/-! ### The upper bound at a negative angle, `z ≤ .15` -/

/-- `∂ₐN₂ = 3z(1-z)(5+2z)/(2T²)` -/
theorem N2_deriv {a z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.15) (a0 : 0 < a) :
    HasDerivAt (fun a => N2 a z) (3*z*(1-z)*(5+2*z)/(2*(3+(a-2)*z)^2)) a := by
  have z1' : z < 1 := by linarith
  have hT : ∀ b : ℝ, 0 < b → 0 < (1+b*z)+2*(1-z) := fun b hb => by
    have := mul_nonneg hb.le z0; linarith
  have h1 : HasDerivAt (fun a : ℝ => (1+a*z)+2*(1-z)) z a := by
    simpa using (((hasDerivAt_id a).mul_const z).const_add 1).add_const (2*(1-z))
  have h2 := ((hasDerivAt_const a ((1-z)*(15/2+3*z))).div h1 (hT a a0).ne').const_sub (2+3*(1+z)/2)
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun a => N2 a z)
    (by filter_upwards [lt_mem_nhds a0] with b hb using N2_form z1' (hT b hb))
  refine h3.congr_deriv ?_
  have e : 3+(a-2)*z = (1+a*z)+2*(1-z) := by ring
  rw [e]
  have := hT a a0
  generalize (1+a*z)+2*(1-z) = T at *
  field_simp; ring

/-- `∂ₐN₂ ≤ 1.75z` -/
theorem N2_deriv_le {a z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.15) (a0 : 0.58 ≤ a) :
    3*z*(1-z)*(5+2*z)/(2*(3+(a-2)*z)^2) ≤ 1.75*z := by
  have hT : 2.78 ≤ 3+(a-2)*z := by nlinarith
  have hT2 : 2.78^2 ≤ (3+(a-2)*z)^2 := pow_le_pow_left₀ (by norm_num) hT 2
  rw [div_le_iff₀ (by positivity)]
  have k : 3*((1-z)*(5+2*z)) ≤ 1.75*(2*(3+(a-2)*z)^2) := by nlinarith
  linear_combination mul_le_mul_of_nonneg_left k z0

/-- `2T(bQ₋ - 2) + 3B` -/
noncomputable def polyU (a b z : ℝ) : ℝ :=
  2*(3+(a-2)*z)*(b*Qlow a z - 2) + 3*(3*(1-z)-(1+z)*(1+a*z))

/-- Column 1, `a = 0.58`, `b = 1.056`, `S_* = 0.26`: the cubic, its three negative nonconstant
coefficients, and its value at `z = S_*²`, which exceeds `0.006`. -/
theorem cubic_1 : (∀ z : ℝ, polyU 0.58 1.056 z =
      (42/125:ℝ)*z^0 + (-1157/250:ℝ)*z^1 + (-1369206/390625:ℝ)*z^2 + (-5911389/9765625:ℝ)*z^3) ∧
    (-1157/250:ℝ) < 0 ∧ (-1369206/390625:ℝ) < 0 ∧ (-5911389/9765625:ℝ) < 0 ∧ 0.006 < polyU 0.58 1.056 (0.26^2) := by
  refine ⟨fun z => by unfold polyU Qlow; ring, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold polyU Qlow; norm_num

private theorem cubic_1_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 0.26^2) : 0 ≤ polyU 0.58 1.056 z := by
  have h := cubic_1.1
  have hv := cubic_1.2.2.2.2
  have h2 : z^2 ≤ (0.26^2)^2 := pow_le_pow_left₀ h0 h1 2
  have h3 : z^3 ≤ (0.26^2)^3 := pow_le_pow_left₀ h0 h1 3
  rw [h] at hv ⊢
  norm_num at h1 h2 h3 hv ⊢
  linarith

/-- Column 2, `a = 1`, `b = 1.046`, `S_* = 0.334`: the cubic, its three negative nonconstant
coefficients, and its value at `z = S_*²`, which exceeds `0.002`. -/
theorem cubic_2 : (∀ z : ℝ, polyU 1 1.046 z =
      (69/250:ℝ)*z^0 + (-2109/1000:ℝ)*z^1 + (-14477/5000:ℝ)*z^2 + (-1569/1250:ℝ)*z^3) ∧
    (-2109/1000:ℝ) < 0 ∧ (-14477/5000:ℝ) < 0 ∧ (-1569/1250:ℝ) < 0 ∧ 0.002 < polyU 1 1.046 (0.334^2) := by
  refine ⟨fun z => by unfold polyU Qlow; ring, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold polyU Qlow; norm_num

private theorem cubic_2_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 0.334^2) : 0 ≤ polyU 1 1.046 z := by
  have h := cubic_2.1
  have hv := cubic_2.2.2.2.2
  have h2 : z^2 ≤ (0.334^2)^2 := pow_le_pow_left₀ h0 h1 2
  have h3 : z^3 ≤ (0.334^2)^3 := pow_le_pow_left₀ h0 h1 3
  rw [h] at hv ⊢
  norm_num at h1 h2 h3 hv ⊢
  linarith

/-- Column 3, `a = 1.25`, `b = 1.027`, `S_* = 0.366`: the cubic, its three negative nonconstant
coefficients, and its value at `z = S_*²`, which exceeds `0.025`. -/
theorem cubic_3 : (∀ z : ℝ, polyU 1.25 1.027 z =
      (81/500:ℝ)*z^0 + (-6489/8000:ℝ)*z^1 + (-1719/1280:ℝ)*z^2 + (-9243/6400:ℝ)*z^3) ∧
    (-6489/8000:ℝ) < 0 ∧ (-1719/1280:ℝ) < 0 ∧ (-9243/6400:ℝ) < 0 ∧ 0.025 < polyU 1.25 1.027 (0.366^2) := by
  refine ⟨fun z => by unfold polyU Qlow; ring, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold polyU Qlow; norm_num

private theorem cubic_3_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 0.366^2) : 0 ≤ polyU 1.25 1.027 z := by
  have h := cubic_3.1
  have hv := cubic_3.2.2.2.2
  have h2 : z^2 ≤ (0.366^2)^2 := pow_le_pow_left₀ h0 h1 2
  have h3 : z^3 ≤ (0.366^2)^3 := pow_le_pow_left₀ h0 h1 3
  rw [h] at hv ⊢
  norm_num at h1 h2 h3 hv ⊢
  linarith

/-- Column 4, `a = 1.40`, `b = 1.009`, `S_* = 0.387`: the cubic, its three negative nonconstant
coefficients, and its value at `z = S_*²`, which exceeds `0.021`. -/
theorem cubic_4 : (∀ z : ℝ, polyU 1.40 1.009 z =
      (27/500:ℝ)*z^0 + (-357/2000:ℝ)*z^1 + (-11739/250000:ℝ)*z^2 + (-444969/312500:ℝ)*z^3) ∧
    (-357/2000:ℝ) < 0 ∧ (-11739/250000:ℝ) < 0 ∧ (-444969/312500:ℝ) < 0 ∧ 0.021 < polyU 1.40 1.009 (0.387^2) := by
  refine ⟨fun z => by unfold polyU Qlow; ring, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold polyU Qlow; norm_num

private theorem cubic_4_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 0.387^2) : 0 ≤ polyU 1.40 1.009 z := by
  have h := cubic_4.1
  have hv := cubic_4.2.2.2.2
  have h2 : z^2 ≤ (0.387^2)^2 := pow_le_pow_left₀ h0 h1 2
  have h3 : z^3 ≤ (0.387^2)^3 := pow_le_pow_left₀ h0 h1 3
  rw [h] at hv ⊢
  norm_num at h1 h2 h3 hv ⊢
  linarith


/-- `N₂ ≤ bQ₋` on `a ≥ a₀` follows from `a = a₀`, since `∂ₐN₂ ≤ 1.75z ≤ b∂ₐQ₋`. -/
private theorem upper_aux {a₀ a b z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.15) (hb : 1 ≤ b)
    (h58 : 0.58 ≤ a₀) (ha : a₀ ≤ a) (p : 0 ≤ polyU a₀ b z) : N2 a z ≤ b * Qlow a z := by
  have hd : ∀ x ∈ Icc a₀ a, HasDerivAt (fun a => N2 a z - b * Qlow a z)
      (3*z*(1-z)*(5+2*z)/(2*(3+(x-2)*z)^2) - b*(7/4*z + 3/5*(2*(x*z)*z))) x := by
    intro x hx
    have h1 : HasDerivAt (fun a : ℝ => a*z) z x := by simpa using (hasDerivAt_id x).mul_const z
    have h2 : HasDerivAt (fun a : ℝ => Qlow a z) (7/4*z + 3/5*(2*(x*z)*z)) x := by
      have := ((h1.const_mul (7/4)).const_add 1).add ((h1.pow 2).const_mul (3/5))
      exact this.congr_deriv (by simp)
    exact (N2_deriv z0 z1 (by linarith [hx.1])).sub (h2.const_mul b)
  have hm : AntitoneOn (fun a => N2 a z - b * Qlow a z) (Icc a₀ a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(hd x hx).deriv]
      have k := N2_deriv_le z0 z1 (h58.trans hx.1)
      have hx0 : 0 ≤ x := by linarith [hx.1]
      have q : 0 ≤ 3/5*(2*(x*z)*z) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.2 hb) (add_nonneg (show 0 ≤ 7/4*z by positivity) q)]
  have h := hm (left_mem_Icc.2 ha) (right_mem_Icc.2 ha) ha
  have hT : 0 < 3+(a₀-2)*z := by nlinarith
  have e : b * Qlow a₀ z - N2 a₀ z = polyU a₀ b z / (2*(3+(a₀-2)*z)) := by
    have h : 1 - z ≠ 0 := by linarith
    rw [N2, etaLo_eq (by linarith) hT, Lcoef, polyU]
    generalize Qlow a₀ z = q
    generalize 3+(a₀-2)*z = T at *
    have := hT.ne'
    field_simp; ring
  have : 0 ≤ b * Qlow a₀ z - N2 a₀ z := by rw [e]; positivity
  simp only at h
  linarith

/-- `f ≤ b` when `N₂ ≤ bQ₋`; here `L > 0` -/
private theorem f_upper {a b z η : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.15) (hb : 0 ≤ b)
    (a0 : 0 ≤ a) (haz : a*z ≤ 0.228) (hlo : etaLo a z ≤ η) (h : N2 a z ≤ b * Qlow a z) :
    (2 - Lcoef a z * η)/(1+a*z)^(7/4:ℝ) ≤ b := by
  have haz0 : 0 ≤ a*z := mul_nonneg a0 z0
  have hL : 0 < Lcoef a z := by
    have : 0 < 1 - z := by linarith
    rw [Lcoef, sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
  exact ((sub_le_sub_left (mul_le_mul_of_nonneg_left hlo hL.le) 2).trans h).trans
    (mul_le_mul_of_nonneg_left (pow_lower haz0 haz) hb)

/-- Second line of the table (S7a): `f ≤ b` at `θ = -s`, using oddness of the curvature. -/
theorem _root_.KeplerHand.Supported.s7a_upper (h x : ℝ) (h63 : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 ≤ x) (x1 : x < Real.pi / 2) :
    ((1-h^2)/h^2 ≤ 1 → Real.sin x ≤ 0.63 - 0.37/((1-h^2)/h^2) →
      curvJ (1/4) h x ≤ 1.056 * Rq h * ((1-h^2) * Real.sin (2*x))) ∧
    (1 ≤ (1-h^2)/h^2 → (1-h^2)/h^2 ≤ 1.25 → Real.sin x ≤ 0.334 →
      curvJ (1/4) h x ≤ 1.046 * Rq h * ((1-h^2) * Real.sin (2*x))) ∧
    (1.25 ≤ (1-h^2)/h^2 → (1-h^2)/h^2 ≤ 1.40 → Real.sin x ≤ 0.366 →
      curvJ (1/4) h x ≤ 1.027 * Rq h * ((1-h^2) * Real.sin (2*x))) ∧
    (1.40 ≤ (1-h^2)/h^2 → (1-h^2)/h^2 ≤ 1.52 → Real.sin x ≤ 0.387 →
      curvJ (1/4) h x ≤ 1.009 * Rq h * ((1-h^2) * Real.sin (2*x))) := by
  rcases x0.eq_or_lt with rfl | x0
  · simp [curvJ, circB]
  have h0 : 0 < h := by linarith
  obtain ⟨a0, a1⟩ := a_bounds h63 h1
  obtain ⟨η, hlo, hhi, hJ⟩ := core h x h0 x0 x1
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi x0.le (by linarith)
  have hs2 : 0 ≤ Real.sin (2*x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hW : 0 ≤ Rq h * ((1-h^2) * Real.sin (2*x)) :=
    mul_nonneg (Rq_pos h0).le (mul_nonneg (by nlinarith) hs2)
  simp only [mul_assoc _ (Rq h) _]
  rw [hJ]
  generalize Rq h * ((1-h^2) * Real.sin (2*x)) = V at *
  clear hJ hs2
  generalize (1-h^2)/h^2 = a at *
  generalize Real.sin x = s at *
  have hz0 : 0 ≤ s^2 := sq_nonneg s
  have key : ∀ a₀ b S : ℝ, 1 ≤ b → 0.58 ≤ a₀ → a₀ ≤ a → s ≤ S → S ≤ 0.387 →
      (s^2 ≤ S^2 → 0 ≤ polyU a₀ b (s^2)) →
      V * ((2 - Lcoef a (s^2) * η)/(1+a*s^2)^(7/4:ℝ)) ≤ b * V := by
    intro a₀ b S hb h58 ha hsS hS hp
    have h2 : s^2 ≤ S^2 := pow_le_pow_left₀ hs0 hsS 2
    have h3 : s^2 ≤ 0.387^2 := pow_le_pow_left₀ hs0 (hsS.trans hS) 2
    have h4 : s^2 ≤ 0.15 := h3.trans (by norm_num)
    have h5 : a*s^2 ≤ 0.228 := (mul_le_mul a1 h3 hz0 (by norm_num)).trans (by norm_num)
    have k := f_upper hz0 h4 (by linarith) a0.le h5 hlo (upper_aux hz0 h4 hb h58 ha (hp h2))
    nlinarith [mul_le_mul_of_nonneg_left k hW]
  refine ⟨fun ha2 hs => ?_, fun ha _ hs => ?_, fun ha _ hs => ?_, fun ha _ hs => ?_⟩
  · -- the first column starts at `a = .58`, since `0 ≤ sin s ≤ .63 - .37/a`
    have h6 : 0.37/a ≤ 0.63 := by linarith
    have ha : 0.58 ≤ a := by rw [div_le_iff₀ a0] at h6; linarith
    have h7 : 0.37 ≤ 0.37/a := by rw [le_div_iff₀ a0]; linarith
    exact key 0.58 1.056 0.26 (by norm_num) (by norm_num) ha (by linarith) (by norm_num)
      (cubic_1_nonneg hz0)
  · exact key 1 1.046 0.334 (by norm_num) (by norm_num) ha hs (by norm_num) (cubic_2_nonneg hz0)
  · exact key 1.25 1.027 0.366 (by norm_num) (by norm_num) ha hs (by norm_num) (cubic_3_nonneg hz0)
  · exact key 1.40 1.009 0.387 (by norm_num) (by norm_num) ha hs (by norm_num) (cubic_4_nonneg hz0)

end S7a
end Supported
end KeplerHand

