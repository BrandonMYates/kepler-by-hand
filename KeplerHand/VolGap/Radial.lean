module

public import KeplerHand.VolGap.Const

/-! Chapter 23, Section 2: at a fixed side the contribution increases with the circumradius. -/

@[expose] public section

namespace KeplerHand.Vol
open Real

theorem le_arctan_aux {z : ℝ} (hz : 0 ≤ z) : z / (1 + z ^ 2) ≤ arctan z := by
  have hd : ∀ x : ℝ, HasDerivAt (fun z => arctan z - z / (1 + z ^ 2))
      (2 * x ^ 2 / (1 + x ^ 2) ^ 2) x := by
    intro x
    have hp : (0:ℝ) < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    refine ((hasDerivAt_arctan x).sub ((hasDerivAt_id x).div h1 hp.ne')).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hm : MonotoneOn (fun z => arctan z - z / (1 + z ^ 2)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x _ => ?_)
    rw [(hd x).deriv]; positivity
  have := hm (Set.mem_Ici.2 le_rfl) hz hz
  simp at this
  linarith

/-- `p_x(r)`, with the value of `L` as a parameter. -/
noncomputable def sideP (l r x : ℝ) : ℝ :=
  x * √(r ^ 2 - x ^ 2) / 3 - k₁ * (gapOmega r x / √(2 - r ^ 2))
    + k₂ * l * (gapAng r x / √(2 - r ^ 2))

theorem scoreSide_eq {r x : ℝ} (hr : r ^ 2 < 2) :
    scoreSide r x = √(2 - r ^ 2) * sideP (Lfun x) r x := by
  have : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  unfold scoreSide sideP
  field_simp

variable {r x l : ℝ}

theorem dy (h0 : 0 ≤ x) (hx : x < r) : HasDerivAt (fun r => √(r ^ 2 - x ^ 2)) (r / √(r ^ 2 - x ^ 2)) r := by
  have h : 0 < r ^ 2 - x ^ 2 := by nlinarith
  have := ((hasDerivAt_pow 2 r).sub_const (x ^ 2)).sqrt h.ne'
  refine this.congr_deriv ?_
  push_cast; field_simp
theorem dH (hr : r ^ 2 < 2) : HasDerivAt (fun r => √(2 - r ^ 2)) (-(r / √(2 - r ^ 2))) r := by
  have h : 0 < 2 - r ^ 2 := by linarith
  have := ((hasDerivAt_pow 2 r).const_sub 2).sqrt h.ne'
  refine this.congr_deriv ?_
  push_cast; field_simp

theorem omega_dr (h0 : 0 < x) (hx : x < r) (hr : r ^ 2 < 2) :
    HasDerivAt (fun r => gapOmega r x)
      ((√2 * x - r ^ 2) / (r * √(r ^ 2 - x ^ 2) * √(2 - r ^ 2))) r := by
  have hr0 : 0 < r := h0.trans hx
  have hy := dy h0.le hx
  have hH := dH hr
  have y0 : 0 < √(r ^ 2 - x ^ 2) := sqrt_pos.2 (by nlinarith)
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have y2 : √(r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := sq_sqrt (by nlinarith)
  have H2 : √(2 - r ^ 2) ^ 2 = 2 - r ^ 2 := sq_sqrt (by linarith)
  have hw : (0:ℝ) < √2 := by positivity
  have hw2 : √2 ^ 2 = 2 := by norm_num
  have hdn : HasDerivAt (fun r => (r + x) * (√2 + r)) (1 * (√2 + r) + (r + x) * 1) r :=
    ((hasDerivAt_id r).add_const x).mul ((hasDerivAt_id r).const_add (√2))
  have h := (((hy.mul hH).div hdn (by positivity)).arctan).const_mul 2
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply]
  generalize √(r ^ 2 - x ^ 2) = y at *
  generalize √(2 - r ^ 2) = H at *
  generalize √2 = w at *
  have e1 : 1 + (y * H / ((r + x) * (w + r))) ^ 2 = 2 * r * (w + x) / ((r + x) * (w + r)) := by
    have : (y * H / ((r + x) * (w + r))) ^ 2 = (r - x) * (w - r) / ((r + x) * (w + r)) := by
      rw [div_pow, div_eq_div_iff (by positivity) (by positivity), mul_pow, y2, H2, ← hw2]; ring
    rw [this]; field_simp; ring
  have e2 : ((r / y * H + y * -(r / H)) * ((r + x) * (w + r)) - y * H * (1 * (w + r) + (r + x) * 1)) /
      ((r + x) * (w + r)) ^ 2 = y * H / ((r + x) * (w + r)) * (x / y ^ 2 - w / H ^ 2) := by
    have a1 : r / y = r * y / ((r - x) * (r + x)) := by
      rw [div_eq_div_iff y0.ne' (by nlinarith)]; linear_combination (-r) * y2
    have a2 : r / H = r * H / ((w - r) * (w + r)) := by
      have : 0 < (w - r) * (w + r) := by nlinarith
      rw [div_eq_div_iff H0.ne' this.ne']; linear_combination (-r) * H2 + r * hw2
    have a3 : y ^ 2 = (r - x) * (r + x) := by rw [y2]; ring
    have a4 : H ^ 2 = (w - r) * (w + r) := by rw [H2, ← hw2]; ring
    have hwr : 0 < w - r := by nlinarith
    have hrx : 0 < r - x := sub_pos.2 hx
    rw [a1, a2, a3, a4]
    field_simp
    ring
  rw [e1, e2]
  have e3 : x / y ^ 2 - w / H ^ 2 = (w + x) * (w * x - r ^ 2) / (y ^ 2 * H ^ 2) := by
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    congr 1
    rw [y2, H2]; linear_combination (-x) * hw2
  rw [e3]
  field_simp

theorem theta_dr (h0 : 0 < x) (hx : x < r) (hr : r ^ 2 < 2) :
    HasDerivAt (fun r => gapAng r x) (-(r / (√(r ^ 2 - x ^ 2) * √(2 - r ^ 2)))) r := by
  have hr0 : 0 < r := h0.trans hx
  have hy := dy h0.le hx
  have hH := dH hr
  have y0 : 0 < √(r ^ 2 - x ^ 2) := sqrt_pos.2 (by nlinarith)
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  refine ((hH.div hy y0.ne').arctan).congr_deriv ?_
  simp only [Pi.div_apply]
  have hp : 0 < √(r ^ 2 - x ^ 2) ^ 2 + √(2 - r ^ 2) ^ 2 := by positivity
  field_simp
  ring

noncomputable def sideP' (l r x : ℝ) : ℝ :=
  let y := √(r ^ 2 - x ^ 2)
  let H := √(2 - r ^ 2)
  x * r / (3 * y) - k₁ * ((√2 * x - r ^ 2) / (r * y * H ^ 2) + gapOmega r x * r / H ^ 3)
    + k₂ * l * (-(r / (y * H ^ 2)) + gapAng r x * r / H ^ 3)

theorem sideP_dr (h0 : 0 < x) (hx : x < r) (hr : r ^ 2 < 2) :
    HasDerivAt (fun r => sideP l r x) (sideP' l r x) r := by
  have hr0 : 0 < r := h0.trans hx
  have y0 : 0 < √(r ^ 2 - x ^ 2) := sqrt_pos.2 (by nlinarith)
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have hH := dH hr
  have h := ((((dy h0.le hx).const_mul x).div_const 3).sub
    (((omega_dr h0 hx hr).div hH H0.ne').const_mul k₁)).add
    (((theta_dr h0 hx hr).div hH H0.ne').const_mul (k₂ * l))
  refine h.congr_deriv ?_
  simp only [sideP']
  field_simp
  ring

theorem sideP'_nonneg (hx1 : 1 ≤ x) (hr1 : 1.269 ≤ r) (hx : x < r) (hr : r ^ 2 < 2) :
    0 ≤ sideP' (Lfun x) r x := by
  have hk := kb
  have h0 : 0 < x := by linarith
  have hr0 : 0 < r := h0.trans hx
  have y0 : 0 < √(r ^ 2 - x ^ 2) := sqrt_pos.2 (by nlinarith)
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have y2 : √(r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := sq_sqrt (by nlinarith)
  have H2 : √(2 - r ^ 2) ^ 2 = 2 - r ^ 2 := sq_sqrt (by linarith)
  have hw2 : √2 ^ 2 = 2 := by norm_num
  have hwl : 1.41421356 < √2 := by num_bound
  have hwu : √2 < 1.41421357 := by num_bound
  have hrw : r < √2 := by nlinarith
  have hl0 : 0 ≤ Lfun x := le_max_right _ _
  have hk1 : 0 < k₁ := by linarith [hk.k1l]
  have hk2 : 0 < k₂ := by linarith [hk.k2l]
  have hO : gapOmega r x ≤ 2 * (√(r ^ 2 - x ^ 2) * √(2 - r ^ 2) / ((r + x) * (√2 + r))) := by
    unfold gapOmega
    have := (arctan_lt_self (x := √(r ^ 2 - x ^ 2) * √(2 - r ^ 2) / ((r + x) * (√2 + r)))
      (by positivity)).le
    linarith
  have hT : √(2 - r ^ 2) * √(r ^ 2 - x ^ 2) / (2 - x ^ 2) ≤ gapAng r x := by
    refine le_trans (le_of_eq ?_) (le_arctan_aux (z := √(2 - r ^ 2) / √(r ^ 2 - x ^ 2)) (by positivity))
    have : 2 - x ^ 2 = √(r ^ 2 - x ^ 2) ^ 2 + √(2 - r ^ 2) ^ 2 := by rw [y2, H2]; ring
    rw [this]; field_simp
  have hq : 0 < 2 - x ^ 2 := by nlinarith
  simp only [sideP']
  generalize hyy : √(r ^ 2 - x ^ 2) = y at *
  generalize hHH : √(2 - r ^ 2) = H at *
  generalize √2 = w at *
  have b1 : (w * x - r ^ 2) / (r * y * H ^ 2) + gapOmega r x * r / H ^ 3 ≤
      r / y * ((x * (w + 2 * r) / r ^ 2 - 1) / (w + r) ^ 2) := by
    have h1 : gapOmega r x * r / H ^ 3 ≤ 2 * (y * H / ((r + x) * (w + r))) * r / H ^ 3 := by gcongr
    refine (add_le_add_right h1 _).trans (le_of_eq ?_)
    have a3 : y = (r - x) * (r + x) / y := by
      rw [eq_div_iff y0.ne']; nlinarith
    have a4 : H ^ 2 = (w - r) * (w + r) := by rw [H2, ← hw2]; ring
    have hwr : 0 < w - r := sub_pos.2 hrw
    have : 2 * (y * H / ((r + x) * (w + r))) * r / H ^ 3 = 2 * (r - x) * r / (y * H ^ 2 * (w + r)) := by
      have y2' : y ^ 2 = (r - x) * (r + x) := by rw [y2]; ring
      rw [div_eq_div_iff (by positivity) (by positivity)]
      field_simp
      linear_combination y2'
    rw [this, a4]
    field_simp
    ring
  have b2 : -(r / y * (1 / (2 - x ^ 2))) ≤ -(r / (y * H ^ 2)) + gapAng r x * r / H ^ 3 := by
    have h1 : H * y / (2 - x ^ 2) * r / H ^ 3 ≤ gapAng r x * r / H ^ 3 := by gcongr
    have h2 : H * y / (2 - x ^ 2) * r / H ^ 3 - r / (y * H ^ 2) = -(r / y * (1 / (2 - x ^ 2))) := by
      field_simp
      linear_combination y2 + H2
    linarith
  have hry : 0 < r / y := by positivity
  have c1 : (x * (w + 2 * r) / r ^ 2 - 1) / (w + r) ^ 2 ≤ (x * 2.4545 - 1) / 7.198 := by
    have : (w + 2 * r) / r ^ 2 ≤ 2.4545 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : x * (w + 2 * r) / r ^ 2 ≤ x * 2.4545 := by
      rw [mul_div_assoc]; gcongr
    have h4 : (7.198:ℝ) ≤ (w + r) ^ 2 := by nlinarith
    exact div_le_div₀ (by linarith) (by linarith) (by norm_num) h4
  have c2 : Lfun x * (1 / (2 - x ^ 2)) ≤ max 0 (1 - 1.8 * (x - 1)) := by
    rw [mul_one_div, div_le_iff₀ hq]
    unfold Lfun
    rcases le_total x 1.26 with h | h
    · rw [max_eq_left (div_nonneg (by linarith) (by norm_num))]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)
      rw [div_le_iff₀ (by norm_num)]
      nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 h),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 h)) (sub_nonneg.2 hx1)]
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
      positivity
  have c3 : 0 ≤ x / 3 - k₁ * ((x * 2.4545 - 1) / 7.198) - k₂ * max 0 (1 - 1.8 * (x - 1)) := by
    -- concave and piecewise linear in `x`: positive at `1` and at `1.4143`
    have hx2 : x ≤ 1.4143 := by linarith
    have a1 : 0 ≤ 1 / 3 - k₁ * ((1 * 2.4545 - 1) / 7.198) - k₂ := by num_bound
    have a2 : 0 ≤ 1.4143 / 3 - k₁ * ((1.4143 * 2.4545 - 1) / 7.198) - k₂ * (1 - 1.8 * (1.4143 - 1)) := by
      num_bound
    have c1 : 0 ≤ 1.4143 - x := sub_nonneg.2 hx2
    have c2 : 0 ≤ x - 1 := sub_nonneg.2 hx1
    have a3 := mul_nonneg hk2.le (by norm_num : (0:ℝ) ≤ 1 - 1.8 * (1.4143 - 1))
    rcases max_cases (0:ℝ) (1 - 1.8 * (x - 1)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · have e : x / 3 - k₁ * ((x * 2.4545 - 1) / 7.198) - k₂ * 0 =
          ((1.4143 - x) * (1 / 3 - k₁ * ((1 * 2.4545 - 1) / 7.198) - k₂ + k₂) +
            (x - 1) * (1.4143 / 3 - k₁ * ((1.4143 * 2.4545 - 1) / 7.198) -
              k₂ * (1 - 1.8 * (1.4143 - 1)) + k₂ * (1 - 1.8 * (1.4143 - 1)))) / 0.4143 := by ring
      rw [e]
      exact div_nonneg (add_nonneg (mul_nonneg c1 (add_nonneg a1 hk2.le))
        (mul_nonneg c2 (add_nonneg a2 a3))) (by norm_num)
    · have e : x / 3 - k₁ * ((x * 2.4545 - 1) / 7.198) - k₂ * (1 - 1.8 * (x - 1)) =
          ((1.4143 - x) * (1 / 3 - k₁ * ((1 * 2.4545 - 1) / 7.198) - k₂) +
            (x - 1) * (1.4143 / 3 - k₁ * ((1.4143 * 2.4545 - 1) / 7.198) -
              k₂ * (1 - 1.8 * (1.4143 - 1)))) / 0.4143 := by ring
      rw [e]
      exact div_nonneg (add_nonneg (mul_nonneg c1 a1) (mul_nonneg c2 a2)) (by norm_num)
  have d1 := mul_le_mul_of_nonneg_left b1 hk1.le
  have d2 := mul_le_mul_of_nonneg_left b2 (mul_nonneg hk2.le hl0)
  have d3 := mul_le_mul_of_nonneg_left c1 hk1.le
  have d4 := mul_le_mul_of_nonneg_left c2 hk2.le
  have d5 := mul_nonneg hry.le c3
  have d6 := mul_le_mul_of_nonneg_left d3 hry.le
  have d7 := mul_le_mul_of_nonneg_left d4 hry.le
  have e : x * r / (3 * y) = r / y * (x / 3) := by field_simp
  rw [e]
  nlinarith

/-- `p_x` increases with `r`. -/
theorem sideP_mono (hx1 : 1 ≤ x) :
    MonotoneOn (fun r => sideP (Lfun x) r x) (Set.Ici 1.269 ∩ Set.Ioo x √2) := by
  have hs : ∀ r ∈ Set.Ici (1.269:ℝ) ∩ Set.Ioo x √2, r ^ 2 < 2 := fun r hr => by
    have := hr.2.2; have h2 := hr.1; rw [Set.mem_Ici] at h2
    rw [← sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]; gcongr
  have h0 : 0 < x := by linarith
  refine monotoneOn_of_deriv_nonneg ((convex_Ici _).inter (convex_Ioo _ _)) ?_ ?_ ?_
  · exact fun r hr => (sideP_dr h0 hr.2.1 (hs r hr)).continuousAt.continuousWithinAt
  · exact fun r hr => (sideP_dr h0 (interior_subset hr).2.1
      (hs r (interior_subset hr))).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr := interior_subset hr
    rw [(sideP_dr h0 hr.2.1 (hs r hr)).deriv]
    exact sideP'_nonneg hx1 hr.1 hr.2.1 (hs r hr)

end KeplerHand.Vol
