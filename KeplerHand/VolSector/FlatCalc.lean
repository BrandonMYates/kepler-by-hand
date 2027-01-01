module

public import KeplerHand.VolSector.FlatStatements

@[expose] public section

/- Paper (Ch 23, proof of Lemma (concave)): `hasDeriv_tt` = `h ∂t(x,z)/∂z = 2`; `hasDeriv_tt'` = `h ∂t(z,x)/∂z = 2xz/(16-z²)`;
`hasDeriv_GG` = `h ∂G₀/∂z = w`; `hasDeriv_ww` = the formula for `∂w/∂z`, with `c(z) = A + B z`.
In the printed form: `w_formula`, `dw_formula` in `Lemma.lean`. -/

/-! Lemma (concave): derivatives of `G₀` in one length. On each side of `P` the coefficient
`c(z)` is `A + B z`. -/
namespace KeplerHand.Vol

theorem hh_comm (x z : ℝ) : hh x z = hh z x := by
  unfold hh; congr 1; ring
theorem hh_sq {x z : ℝ} (h : x ^ 2 + z ^ 2 ≤ 16) : hh x z ^ 2 = 16 - x ^ 2 - z ^ 2 :=
  Real.sq_sqrt (by linarith)
theorem hh_pos {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) : 0 < hh x z := Real.sqrt_pos.2 (by linarith)

theorem hasDeriv_hh {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) :
    HasDerivAt (fun z => hh x z) (-z / hh x z) z := by
  have h0 : 16 - x ^ 2 - z ^ 2 ≠ 0 := by linarith
  have := (((hasDerivAt_pow 2 z).const_sub (16 - x ^ 2))).sqrt h0
  have hp := (hh_pos h).ne'
  refine this.congr_deriv ?_
  change _ / (2 * hh x z) = _
  field_simp
  push_cast; ring

/-- `h ∂t(x,z)/∂z = 2` -/
theorem hasDeriv_tt {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) (hx : 0 < x) :
    HasDerivAt (fun z => tt x z) (2 / hh x z) z := by
  have hp := hh_pos h
  have hs := hh_sq h.le
  have := (((hasDerivAt_id z).div (hasDeriv_hh h) hp.ne').arctan).const_mul 2
  have h16 : hh x z ^ 2 + z ^ 2 ≠ 0 := by positivity
  refine this.congr_deriv ?_
  simp only [id, Pi.div_apply]
  field_simp
  try ring

/-- `h ∂t(z,x)/∂z = 2 x z/(16 - z²)` -/
theorem hasDeriv_tt' {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) (hx : 0 < x) :
    HasDerivAt (fun z => tt z x) (2 * x * z / (hh x z * (16 - z ^ 2))) z := by
  have hp := hh_pos h
  have hs := hh_sq h.le
  have e : (fun z => tt z x) = fun z => 2 * Real.arctan (x / hh x z) := by
    funext z; rw [tt, hh_comm]
  rw [e]
  have := (((hasDerivAt_const z x).div (hasDeriv_hh h) hp.ne').arctan).const_mul 2
  refine this.congr_deriv ?_
  simp only [Pi.div_apply]
  have h16 : 16 - z ^ 2 = hh x z ^ 2 + x ^ 2 := by linarith
  rw [h16]
  have : hh x z ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem hasDeriv_last {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) (hx : 0 < x) (hz : 0 < z) :
    HasDerivAt (fun z => Real.arctan (4 * hh x z / (x * z)))
      (-(4 * x / (hh x z * (16 - z ^ 2)))) z := by
  have hp := hh_pos h
  have hs := hh_sq h.le
  have := (((hasDeriv_hh h).const_mul 4).div ((hasDerivAt_id z).const_mul x)
    (mul_pos hx hz).ne').arctan
  refine this.congr_deriv ?_
  have h16 : (0:ℝ) < 16 - z ^ 2 := by nlinarith [sq_nonneg x, sq_pos_of_pos hx]
  have h17 : (0:ℝ) < 16 - x ^ 2 := by nlinarith [sq_pos_of_pos hz]
  have key : 1 + (4 * hh x z / (x * z)) ^ 2 = (16 - x ^ 2) * (16 - z ^ 2) / (x * z) ^ 2 := by
    rw [div_pow, mul_pow, hs]; field_simp; ring
  simp only [id, Pi.div_apply]
  rw [key]
  field_simp
  rw [hs]
  ring

noncomputable def GG (A B Cx c2 x z : ℝ) : ℝ :=
  x * z * hh x z / 12 + 2 * Real.pi * k₁ - Cx * tt x z - (A + B * z) * tt z x
    - 4 * c2 * Real.arctan (4 * hh x z / (x * z))
/-- `w = h ∂G₀/∂z` -/
noncomputable def ww (A B Cx c2 x z : ℝ) : ℝ :=
  x * (16 - x ^ 2 - 2 * z ^ 2) / 12 + 16 * x * c2 / (16 - z ^ 2) - 2 * Cx
    - 2 * x * z * (A + B * z) / (16 - z ^ 2) - B * hh x z * tt z x
/-- `∂w/∂z = x z E` -/
noncomputable def EE (A B c2 x z : ℝ) : ℝ :=
  -1 / 3 + 32 * c2 / (16 - z ^ 2) ^ 2
    - 2 * ((A + 2 * B * z) * (16 - z ^ 2) + 2 * z ^ 2 * (A + B * z)) / (z * (16 - z ^ 2) ^ 2)
    + B * tt z x / (x * hh x z) - 2 * B / (16 - z ^ 2)

theorem hasDeriv_GG (A B Cx c2 : ℝ) {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) (hx : 0 < x) (hz : 0 < z) :
    HasDerivAt (fun z => GG A B Cx c2 x z) (ww A B Cx c2 x z / hh x z) z := by
  have hp := hh_pos h
  have hs := hh_sq h.le
  have h16 : (0:ℝ) < 16 - z ^ 2 := by nlinarith [sq_pos_of_pos hx]
  have d1 := ((((hasDerivAt_id z).const_mul x).mul (hasDeriv_hh h)).div_const 12).add_const
    (2 * Real.pi * k₁)
  have d2 := (hasDeriv_tt h hx).const_mul Cx
  have d3 := ((((hasDerivAt_id z).const_mul B).const_add A).mul (hasDeriv_tt' h hx))
  have d4 := (hasDeriv_last h hx hz).const_mul (4 * c2)
  refine (((d1.sub d2).sub d3).sub d4).congr_deriv ?_
  unfold ww
  simp only [id, Pi.mul_apply]
  field_simp
  rw [hs]
  ring

theorem hasDeriv_ww (A B Cx c2 : ℝ) {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) (hx : 0 < x) (hz : 0 < z) :
    HasDerivAt (fun z => ww A B Cx c2 x z) (x * z * EE A B c2 x z) z := by
  have hp := hh_pos h
  have h16 : (0:ℝ) < 16 - z ^ 2 := by nlinarith [sq_pos_of_pos hx]
  have dq := (hasDerivAt_pow 2 z).const_sub 16
  have d1 := (((((hasDerivAt_pow 2 z).const_mul 2).const_sub (16 - x ^ 2)).const_mul x).div_const 12)
  have d2 := (hasDerivAt_const z (16 * x * c2)).div dq h16.ne'
  have d3 := (((hasDerivAt_id z).const_mul (2 * x)).mul
    (((hasDerivAt_id z).const_mul B).const_add A)).div dq h16.ne'
  have d4 := ((hasDeriv_hh h).const_mul B).mul (hasDeriv_tt' h hx)
  refine ((((d1.add d2).sub_const (2 * Cx)).sub d3).sub d4).congr_deriv ?_
  unfold EE
  simp only [id, Pi.div_apply, Pi.mul_apply]
  field_simp
  push_cast
  ring
end KeplerHand.Vol
