module

public import KeplerHand.Ch3B.Motion

/-! Chapter 3, free side: the score in the variables `Z, b, E` and the coefficients at contact. -/

@[expose] public section

open Real
namespace KeplerHand.Supported

/-- `α_j - α_k` -/
noncomputable def EE (t X Y : ℝ) : ℝ := ang X Y t - ang Y t X

theorem ang_j (t X Y : ℝ) : ang X Y t = (ang t X Y + 2 * sgnAng t X Y + EE t X Y) / 2 := by
  unfold EE sgnAng; ring
theorem ang_k (t X Y : ℝ) : ang Y t X = (ang t X Y + 2 * sgnAng t X Y - EE t X Y) / 2 := by
  unfold EE sgnAng; ring
theorem EE_eq (t X Y : ℝ) : EE t X Y = sgnAng Y t X - sgnAng X Y t := by
  unfold EE sgnAng; ring

theorem EE_deriv (T : TrigLib) {t X Y : ℝ} (ht : TriDots t X Y) :
    HasDerivAt (fun s => EE s X Y) ((Y - X) / (1 - t) / √(gramD t X Y)) t := by
  have d1 := T.sgnDeriv (fun _ => Y) (fun x => x) (fun _ => X) 0 1 0 t
    (hasDerivAt_const _ _) (hasDerivAt_id t) (hasDerivAt_const _ _) ht.rot.rot
  have d2 := T.sgnDeriv (fun _ => X) (fun _ => Y) (fun x => x) 0 0 1 t
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_id t) ht.rot
  have e1 : gramD Y t X = gramD t X Y := by unfold gramD; ring
  have e2 : gramD X Y t = gramD t X Y := by unfold gramD; ring
  have := d1.sub d2
  simp only [EE_eq]
  refine this.congr_deriv ?_
  rw [e1, e2]
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 ht.pos
  have h1 : (1 - t) ≠ 0 := by linarith [ht.hi₁]
  field_simp; ring

theorem B_deriv (T : TrigLib) {t X Y : ℝ} (ht : TriDots t X Y) :
    HasDerivAt (fun s => sgnAng s X Y) ((1 + t + X + Y) / (2 * (1 + t)) / √(gramD t X Y)) t := by
  have d := T.sgnDeriv (fun x => x) (fun _ => X) (fun _ => Y) 1 0 0 t (hasDerivAt_id t)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) ht
  refine d.congr_deriv ?_
  ring

/-- `E` has the sign of `Y - X`. -/
theorem EE_sign (T : TrigLib) {t X Y e : ℝ} (ht : TriDots t X Y) (h : 0 ≤ e * (Y - X)) :
    0 ≤ e * EE t X Y := by
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 ht.pos
  have e1 : gramD Y t X = gramD t X Y := by unfold gramD; ring
  have e2 : gramD X Y t = gramD t X Y := by unfold gramD; ring
  rw [EE_eq, T.sgnArctan _ _ _ ht.rot.rot, T.sgnArctan _ _ _ ht.rot, e1, e2]
  unfold rdot
  rcases lt_trichotomy X Y with hc | hc | hc
  · have he : 0 ≤ e := by by_contra hn; push Not at hn; nlinarith
    apply mul_nonneg he; rw [sub_nonneg]; apply arctan_mono
    gcongr ?_ / _; linarith
  · subst hc; rw [show 1 + X - t - X = 1 + X - X - t by ring]; simp
  · have he : e ≤ 0 := by by_contra hn; push Not at hn; nlinarith
    apply mul_nonneg_of_nonpos_of_nonpos he; rw [sub_nonpos]; apply arctan_mono
    gcongr ?_ / _; linarith

/-- the three corner terms in the variables `Z, b, E` -/
theorem value_eq (wi wj wk A P C S t X Y : ℝ) :
    wi * (ang t X Y - A) + wj * (ang X Y t - A) + wk * (ang Y t X - A) + P - C * sgnAng t X Y + S
      = (wi + (wj + wk) / 2) * ang t X Y + (wj + wk - C) * sgnAng t X Y + (wj - wk) / 2 * EE t X Y
        - (wi + wj + wk) * A + P + S := by
  have h1 := ang_j t X Y
  have h2 := ang_k t X Y
  linear_combination wj * h1 + wk * h2

/-! ### the switches lie below contact -/
theorem K4_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 0.13) :
    ((2.92 + 0.52 * y) / 2.66) ^ 4 ≤ 1.4522 + 1.072 * y := by
  rw [div_pow, div_le_iff₀ (by norm_num)]
  have : 0 ≤ y * (0.13 - y) := mul_nonneg hy0 (by linarith)
  nlinarith [mul_nonneg this hy0, mul_nonneg (mul_nonneg this hy0) hy0]

theorem contact_lo (T : TrigLib) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    0.5 + (b + c) / 2 - 1.5 * (b * c) ≤ contact (1 + b) (1 + c) := by
  have := (T.contactBounds b c hb (by linarith) hc (by linarith)).1; linarith

theorem CHH_contact (T : TrigLib) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    2.92 + 0.26 * (b + c) ≤ 2.66 * (1 + contact (1 + b) (1 + c)) ^ (1 / 4 : ℝ) := by
  have h1 := contact_lo T hb hc h
  have h2 := K4_le (y := (b + c) / 2) (by linarith) (by linarith)
  have h3 : ((2.92 + 0.52 * ((b + c) / 2)) / 2.66) ^ 4 ≤ 1 + contact (1 + b) (1 + c) := by
    nlinarith [sq_nonneg (b - c), mul_nonneg (add_nonneg hb hc) (sub_nonneg.2 h)]
  have h4 : (((2.92 + 0.52 * ((b + c) / 2)) / 2.66) ^ 4) ^ (1 / 4 : ℝ) ≤ (1 + contact (1 + b) (1 + c)) ^ (1 / 4 : ℝ) :=
    rpow_le_rpow (by positivity) h3 (by norm_num)
  rw [← rpow_natCast, ← rpow_mul (by positivity)] at h4
  norm_num at h4 ⊢
  linarith

theorem lamHL_mul {b c s : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    lamHL b c * s ^ (1 / 3 : ℝ) = (2.218 + 0.14 * b + 0.36 * c) * (s / (1 + (b + c) / 2)) ^ (1 / 3 : ℝ) := by
  unfold lamHL; rw [div_rpow hs (by positivity)]; ring

theorem CHL_contact (T : TrigLib) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    2.46 + 0.46 * c ≤ lamHL b c * (1 + contact (1 + b) (1 + c)) ^ (1 / 3 : ℝ) := by
  have h1 := contact_lo T hb hc h
  have hbc : b * c ≤ 0.0169 := by nlinarith [sq_nonneg (b - c)]
  rw [lamHL_mul hb hc (by linarith)]
  have h3 : (1.116:ℝ) ^ 3 ≤ (1 + contact (1 + b) (1 + c)) / (1 + (b + c) / 2) := by
    rw [le_div_iff₀ (by positivity)]; norm_num; linarith
  have h4 := rpow_le_rpow (by positivity) h3 (by norm_num : (0:ℝ) ≤ 1 / 3)
  rw [← rpow_natCast, ← rpow_mul (by positivity)] at h4
  norm_num at h4 ⊢
  have : (2.218 + 0.14 * b + 0.36 * c) * 1.116 ≤ (2.218 + 0.14 * b + 0.36 * c) *
      ((1 + contact (1 + b) (1 + c)) / (1 + (b + c) / 2)) ^ (1 / 3 : ℝ) := by
    norm_num; gcongr
  norm_num at this
  linarith

theorem Cf_HH_zero (T : TrigLib) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    Cf .H .H b c (contact (1 + b) (1 + c)) = 0 := by
  have := CHH_contact T hb hc h
  unfold Cf; exact max_eq_right (by linarith)
theorem CHL_zero (T : TrigLib) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    CHL b c (contact (1 + b) (1 + c)) = 0 := by
  have := CHL_contact T hb hc h
  unfold CHL; exact max_eq_right (by linarith)
theorem Cf_HL_zero (T : TrigLib) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    Cf .H .L b c (contact (1 + b) (1 + c)) = 0 := CHL_zero T hb hc h
theorem Cf_LH_zero (T : TrigLib) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    Cf .L .H b c (contact (1 + b) (1 + c)) = 0 := by
  rw [contact_comm]; exact CHL_zero T hc hb (by linarith)

end KeplerHand.Supported
