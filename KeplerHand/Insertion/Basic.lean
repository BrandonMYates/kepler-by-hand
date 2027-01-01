module

public import KeplerHand.Contracts.Insertion
public import KeplerHand.Numerics
public import KeplerHand.Trig

/-! Chapter 7, Section 2: small shared facts. `cr` is the cube root. `cos_sgn_sq` is the bound
`B(x)` of "An angle restriction" in the form of a cosine, `sgn_le` its value at `.63`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ins

noncomputable def cr (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

theorem cr_cube {x : ℝ} (hx : 0 ≤ x) : cr x ^ 3 = x := by
  unfold cr; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
theorem cr_pos {x : ℝ} (hx : 0 < x) : 0 < cr x := Real.rpow_pos_of_pos hx _
theorem cr_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ c ^ 3) : cr x ≤ c := by
  have h0 : 0 ≤ cr x := Real.rpow_nonneg hx _
  rw [← pow_le_pow_iff_left₀ h0 hc (n := 3) (by norm_num)]
  exact (cr_cube hx).le.trans h
theorem le_cr {x c : ℝ} (hx : 0 ≤ x) (h : c ^ 3 ≤ x) : c ≤ cr x := by
  by_contra hh
  push Not at hh
  have := pow_lt_pow_left₀ hh (Real.rpow_nonneg hx _) (n := 3) (by norm_num)
  have h2 := cr_cube hx
  linarith

theorem cr_hasDeriv {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) (h : 0 < f s) :
    HasDerivAt (fun s => cr (f s)) (f' / (3 * cr (f s) ^ 2)) s := by
  have h1 := hf.rpow_const (p := (1 / 3 : ℝ)) (Or.inl h.ne')
  refine h1.congr_deriv ?_
  have hc := cr_pos h
  have h3 := cr_cube h.le
  have : f s ^ ((1 / 3 : ℝ) - 1) = cr (f s) / f s := by
    rw [Real.rpow_sub h, Real.rpow_one]; rfl
  rw [this]
  nth_rewrite 2 [← h3]
  field_simp

/-- the bound `B(x)`: first in the form of a cosine -/
theorem cos_sgn_sq {a b c : ℝ} (h : TriDots a b c) (hh : HeightGe 0.63 a b c) :
    0.3969 * (1 - a) ≤ 0.6031 * (1 + a) * cos (sgnAng a b c) ^ 2 ∧ 0 < cos (sgnAng a b c) := by
  obtain ⟨-, hc⟩ := sinSgn a b c h
  have p1 : 0 < 1 + a := by linarith [h.lo₁]
  have p2 : 0 < 1 - b := by linarith [h.hi₂]
  have p3 : 0 < 1 - c := by linarith [h.hi₃]
  have hD := h.pos
  have hq : 0 < 2 * (1 + a) * (1 - b) * (1 - c) := by positivity
  constructor
  · rw [hc, div_pow, Real.sq_sqrt hD.le, Real.sq_sqrt hq.le]
    have := hh.2
    rw [mul_div_assoc', le_div_iff₀ hq]
    have e : 0.3969 * (1 - a) * (2 * (1 + a) * (1 - b) * (1 - c)) =
      (1 + a) * (2 * 0.63 ^ 2 * ((1 - a) * (1 - b) * (1 - c))) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left this p1.le]
  · rw [hc]; positivity

theorem sgn_le {a b c : ℝ} (h : TriDots a b c) (hh : HeightGe 0.63 a b c) (ha : a ≤ 0.63) :
    sgnAng a b c ≤ 1.174 := by
  obtain ⟨h1, h2⟩ := cos_sgn_sq h hh
  by_contra hc
  push Not at hc
  have h3 := (sgnRange a b c h).2
  have h4 := cos_lt_cos_of_nonneg_of_le_pi_div_two (by norm_num) h3.le hc
  have h5 : cos 1.174 < 0.38647 := by num_bound
  have : cos (sgnAng a b c) ^ 2 < 0.14936 := by nlinarith
  nlinarith [h.lo₁]

theorem contact_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    contact (1 + a) (1 + b) ≤ (1 + (a + b)) / 2 := by
  unfold contact
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg (mul_nonneg ha hb) hb]

theorem score_swap (a b c t X Y : ℝ) : insScoreIn a c b t Y X = insScoreIn a b c t X Y := by
  unfold insScoreIn insC
  rw [ang_swap t X Y, ang_swap Y t X, ang_swap X Y t, sgnAng_swap t X Y, add_comm c b]
  ring

theorem sq_side {X : ℝ} (h0 : 0 < X) (h1 : X ≤ 0.63) : 0.6031 ≤ 1 - X ^ 2 := by nlinarith

theorem sin_mul_ge {X Y : ℝ} (hX0 : 0 < X) (hX : X ≤ 0.63) (hY0 : 0 < Y) (hY : Y ≤ 0.63) :
    0.6031 ≤ √(1 - X ^ 2) * √(1 - Y ^ 2) := by
  have u1 := sq_side hX0 hX
  have u2 := sq_side hY0 hY
  rw [← Real.sqrt_mul (by linarith)]
  apply Real.le_sqrt_of_sq_le
  calc (0.6031 : ℝ) ^ 2 = 0.6031 * 0.6031 := by ring
    _ ≤ _ := by gcongr

theorem triDots_of {a b c t X Y : ℝ} (h : InsFace a b c t X Y) : TriDots t X Y :=
  ⟨by linarith [h.t_lo], by linarith [h.t_hi], by linarith [h.X_lo], by linarith [h.X_hi],
    by linarith [h.Y_lo], by linarith [h.Y_hi], h.height.1⟩

theorem heightGe_rot {h₀ a b c : ℝ} (h : HeightGe h₀ a b c) : HeightGe h₀ b c a := by
  unfold HeightGe at *
  rw [gramD_rot, show (1 - b) * (1 - c) * (1 - a) = (1 - a) * (1 - b) * (1 - c) by ring]
  exact h

end KeplerHand.Ins
