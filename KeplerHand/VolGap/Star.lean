module

public import KeplerHand.VolGap.Radial

/-! Chapter 23, Section 2, "Two contacts": the pyramid over the triangle with half-lengths
`1, 1, x`. -/

@[expose] public section

namespace KeplerHand.Vol
open Real

/-- `ω` at a side of half-length `1`, at `r = 2/√(4-x²)` -/
noncomputable def omS (x : ℝ) : ℝ :=
  2 * arctan (√2 * x * √(2 - x ^ 2) / ((2 + √(4 - x ^ 2)) * (√2 * √(4 - x ^ 2) + 2)))
/-- `ω` at the side `x` -/
noncomputable def omL (x : ℝ) : ℝ :=
  2 * arctan (√2 * √(2 - x ^ 2) ^ 3 / ((2 + x * √(4 - x ^ 2)) * (√2 * √(4 - x ^ 2) + 2)))
/-- `θ` at a side of half-length `1` -/
noncomputable def thS (x : ℝ) : ℝ := arctan (√2 * √(2 - x ^ 2) / x)
/-- `ψ`, the angle at the side `x` -/
noncomputable def psi (x : ℝ) : ℝ := arctan (√2 / √(2 - x ^ 2))
/-- `G_*(x)` with the value `l` of `L(x)` -/
noncomputable def star (l x : ℝ) : ℝ :=
  √2 * x * √(2 - x ^ 2) / 3 - k₁ * (2 * omS x + omL x) + k₂ * (2 * thS x + l * psi x)

section deriv
variable {x : ℝ}

theorem ds (hx : x ^ 2 < 4) : HasDerivAt (fun x => √(4 - x ^ 2)) (-(x / √(4 - x ^ 2))) x := by
  have h : 0 < 4 - x ^ 2 := by linarith
  have := ((hasDerivAt_pow 2 x).const_sub 4).sqrt h.ne'
  refine this.congr_deriv ?_
  push_cast; field_simp

theorem omS_deriv (h0 : 0 < x) (hx : x ^ 2 < 2) :
    HasDerivAt omS ((√(4 - x ^ 2) ^ 2 - 2 * √2) / (√(2 - x ^ 2) * √(4 - x ^ 2) ^ 2)) x := by
  have hh := dH hx
  have hs := ds (show x ^ 2 < 4 by linarith)
  have h1 : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  have s1 : 0 < √(4 - x ^ 2) := sqrt_pos.2 (by linarith)
  have h2 : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := sq_sqrt (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have w1 : 0 < √2 := by positivity
  have w2 : √2 ^ 2 = 2 := by norm_num
  have hn := ((hasDerivAt_id x).const_mul √2).mul hh
  have hd := (hs.const_add 2).mul ((hs.const_mul √2).add_const 2)
  have hD := ((hn.div hd (by simp only [Pi.mul_apply]; positivity)).arctan).const_mul 2
  refine hD.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply, id]
  generalize √(2 - x ^ 2) = h at *
  generalize √(4 - x ^ 2) = s at *
  generalize √2 = w at *
  have e1 : 1 + (w * x * h / ((2 + s) * (w * s + 2))) ^ 2 = 4 * s * (w + 1) / ((2 + s) * (w * s + 2)) := by
    have : ((2 + s) * (w * s + 2)) ^ 2 + (w * x * h) ^ 2 = 4 * s * (w + 1) * ((2 + s) * (w * s + 2)) := by
      linear_combination (w^2*x^2) * h2 + (s^2*w^2 - w^2*x^2 - 4) * s2 + (-2*x^2) * w2
    rw [div_pow, eq_div_iff (by positivity)]
    field_simp
    linear_combination this
  have e2 : (w * 1 * h + w * x * -(x / h)) * ((2 + s) * (w * s + 2)) -
      w * x * h * (-(x / s) * (w * s + 2) + (2 + s) * (w * -(x / s))) =
      2 * (s ^ 2 - 2 * w) * (w + 1) * ((2 + s) * (w * s + 2)) / (s * h) := by
    have : (w * (h ^ 2 - x ^ 2)) * ((2 + s) * (w * s + 2)) * s
        - w * x * h * (-x * (w * s + 2) - (2 + s) * w * x) * h
        = 2 * (s ^ 2 - 2 * w) * (w + 1) * ((2 + s) * (w * s + 2)) := by
      linear_combination (s^3*w^2 + 2*s^2*w^2 + 2*s^2*w + 2*s*w^2*x^2 + 4*s*w + 2*w^2*x^2 + 2*w*x^2) * h2 + (-2*s^2*w^2 - 2*s^2*w - 2*s*w^2*x^2 - 2*s*w^2 - 8*s*w - 4*s + 4*w^3 - 2*w^2*x^2 - 2*w*x^2 - 12*w - 8) * s2 + (8*s*w - 2*s*x^2 + 8*s - 4*w*x^2 + 16*w - 4*x^2 + 16) * w2
    rw [eq_div_iff (by positivity), ← this]
    field_simp
    ring
  rw [e1, e2]
  field_simp
  ring

theorem omL_deriv (h0 : 0 < x) (hx : x ^ 2 < 2) :
    HasDerivAt omL ((√2 * x + x ^ 2 - 4) / (√(2 - x ^ 2) * √(4 - x ^ 2) ^ 2)) x := by
  have hh := dH hx
  have hs := ds (show x ^ 2 < 4 by linarith)
  have h1 : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  have s1 : 0 < √(4 - x ^ 2) := sqrt_pos.2 (by linarith)
  have h2 : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := sq_sqrt (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have w1 : 0 < √2 := by positivity
  have w2 : √2 ^ 2 = 2 := by norm_num
  have hn := (hh.pow 3).const_mul √2
  have hd := (((hasDerivAt_id x).mul hs).const_add 2).mul ((hs.const_mul √2).add_const 2)
  have hD := ((hn.div hd (by simp only [Pi.mul_apply, id]; positivity)).arctan).const_mul 2
  refine hD.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, id]
  generalize √(2 - x ^ 2) = h at *
  generalize √(4 - x ^ 2) = s at *
  generalize √2 = w at *
  have e1 : 1 + (w * h ^ 3 / ((2 + x * s) * (w * s + 2))) ^ 2 =
      4 * s * (w + x) / ((2 + x * s) * (w * s + 2)) := by
    have : ((2 + x * s) * (w * s + 2)) ^ 2 + (w * h ^ 3) ^ 2
        = 4 * s * (w + x) * ((2 + x * s) * (w * s + 2)) := by
      linear_combination (h^4*w^2 - h^2*w^2*x^2 + 2*h^2*w^2 + w^2*x^4 - 4*w^2*x^2 + 4*w^2) * h2 + (s^2*w^2*x^2 - w^2*x^4 + 4*w^2*x^2 - 4*w^2 - 4*x^2) * s2 + (-2*x^4 + 8*x^2 - 8) * w2
    rw [div_pow, eq_div_iff (by positivity)]
    field_simp
    linear_combination this
  have e2 : (w * ((3:ℕ) * h ^ (3 - 1) * -(x / h))) * ((2 + x * s) * (w * s + 2)) -
      w * h ^ 3 * ((1 * s + x * -(x / s)) * (w * s + 2) + (2 + x * s) * (w * -(x / s))) =
      2 * (w * x + x ^ 2 - 4) * (w + x) * ((2 + x * s) * (w * s + 2)) / (s * h) := by
    have : ((-3 * w * x * h) * ((2 + x * s) * (w * s + 2)) * s
        - w * h ^ 3 * ((s ^ 2 - x ^ 2) * (w * s + 2) - (2 + x * s) * w * x)) * h
        = 2 * (w * x + x ^ 2 - 4) * (w + x) * ((2 + x * s) * (w * s + 2)) := by
      linear_combination (-h^2*s^3*w^2 - 2*h^2*s^2*w + 2*h^2*s*w^2*x^2 + 2*h^2*w^2*x + 2*h^2*w*x^2 - 2*s^3*w^2*x^2 - 2*s^3*w^2 - 6*s^2*w^2*x - 4*s^2*w*x^2 - 4*s^2*w - 2*s*w^2*x^4 + 4*s*w^2*x^2 - 12*s*w*x - 2*w^2*x^3 + 4*w^2*x - 2*w*x^4 + 4*w*x^2) * h2 + (2*s*w^2*x^4 - 2*s*w^2*x^2 - 4*s*w^2 - 2*w^3*x^2 + 2*w^2*x^3 - 4*w^2*x + 2*w*x^4 + 4*w*x^2 - 8*w) * s2 + (-4*s*w*x + 2*s*x^4 - 8*s*x^2 + 2*w*x^4 - 8*w*x^2 + 4*x^3 - 16*x) * w2
    rw [eq_div_iff (by positivity), ← this]
    push_cast
    field_simp
    ring
  rw [e1, e2]
  have : 0 < w + x := by positivity
  field_simp
  ring

theorem thS_deriv (h0 : 0 < x) (hx : x ^ 2 < 2) :
    HasDerivAt thS (-(2 * √2) / (√(2 - x ^ 2) * √(4 - x ^ 2) ^ 2)) x := by
  have hh := dH hx
  have h1 : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  have h2 : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := sq_sqrt (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have w2 : √2 ^ 2 = 2 := by norm_num
  have hD := ((hh.const_mul √2).div (hasDerivAt_id x) h0.ne').arctan
  refine hD.congr_deriv ?_
  simp only [Pi.div_apply, id]
  rw [s2]
  generalize √(2 - x ^ 2) = h at *
  generalize √2 = w at *
  have e1 : 1 + (w * h / x) ^ 2 = (4 - x ^ 2) / x ^ 2 := by
    rw [div_pow, mul_pow, w2, h2]; field_simp; ring
  have e2 : w * -(x / h) * x - w * h * 1 = -(2 * w) / h := by
    rw [eq_div_iff h1.ne']; field_simp; linear_combination (-w) * h2
  have : 0 < 4 - x ^ 2 := by linarith
  rw [e1, e2]
  field_simp

theorem psi_deriv (hx : x ^ 2 < 2) :
    HasDerivAt psi (√2 * x / (√(2 - x ^ 2) * √(4 - x ^ 2) ^ 2)) x := by
  have hh := dH hx
  have h1 : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  have h2 : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := sq_sqrt (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have w2 : √2 ^ 2 = 2 := by norm_num
  have hD := ((hasDerivAt_const x √2).div hh h1.ne').arctan
  refine hD.congr_deriv ?_
  simp only [Pi.div_apply]
  rw [s2]
  generalize √(2 - x ^ 2) = h at *
  generalize √2 = w at *
  have e1 : 1 + (w / h) ^ 2 = (4 - x ^ 2) / h ^ 2 := by
    rw [div_pow, w2]; field_simp; rw [h2]; ring
  have : 0 < 4 - x ^ 2 := by linarith
  rw [e1]
  field_simp
  ring

/-- the bracket of the paper: `h(4-x²)/√2` times the derivative of `G_* - jψ` -/
noncomputable def RR (m j x : ℝ) : ℝ :=
  2 / 3 * ((1 - x ^ 2) * (4 - x ^ 2)) + (4 - 2 * √2) * k₁ - k₁ * (x - x ^ 2 * √2 / 2) - 4 * k₂
    + k₂ * (m * ((1.26 - x) / 0.26)) * x - j * x
    - m * (k₂ / 0.26 * (√2 / 2)) * (√(2 - x ^ 2) * (4 - x ^ 2) * psi x)

theorem star_deriv (m j : ℝ) (h0 : 0 < x) (hx : x ^ 2 < 2) :
    HasDerivAt (fun x => star (m * ((1.26 - x) / 0.26)) x - j * psi x)
      (√2 / (√(2 - x ^ 2) * (4 - x ^ 2)) * RR m j x) x := by
  have hh := dH hx
  have h1 : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  have h2 : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := sq_sqrt (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have w1 : 0 < √2 := by positivity
  have w2 : √2 ^ 2 = 2 := by norm_num
  have hV := ((((hasDerivAt_id x).const_mul √2).mul hh).div_const 3)
  have hO := (((omS_deriv h0 hx).const_mul 2).add (omL_deriv h0 hx)).const_mul k₁
  have hl : HasDerivAt (fun x => m * ((1.26 - x) / 0.26)) (m * (-1 / 0.26)) x :=
    (((hasDerivAt_id x).const_sub 1.26).div_const 0.26).const_mul m
  have hT := (((thS_deriv h0 hx).const_mul 2).add (hl.mul (psi_deriv hx))).const_mul k₂
  have hD := ((hV.sub hO).add hT).sub ((psi_deriv hx).const_mul j)
  refine hD.congr_deriv ?_
  simp only [id, RR]
  rw [s2]
  have hs : 0 < 4 - x ^ 2 := by linarith
  generalize psi x = P
  generalize √(2 - x ^ 2) = h at *
  generalize √2 = w at *
  field_simp
  ring_nf
  have h3 : h ^ 2 = 2 - x ^ 2 := h2
  have w3 : w ^ 3 = 2 * w := by rw [pow_succ, w2]
  simp only [h3, w2, w3]
  ring

theorem RR_deriv (m j : ℝ) (hx : x ^ 2 < 2) :
    HasDerivAt (RR m j)
      (2 / 3 * (4 * x ^ 3 - 10 * x) - k₁ * (1 - x * √2) + k₂ * m * ((1.26 - 2 * x) / 0.26) - j
        + m * (k₂ / 0.26 * (√2 / 2)) * ((x * (4 - x ^ 2) / √(2 - x ^ 2) + 2 * x * √(2 - x ^ 2)) * psi x
          - √2 * x)) x := by
  have hh := dH hx
  have h1 : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have hs : 0 < 4 - x ^ 2 := by linarith
  have hi := hasDerivAt_id x
  have p2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have a1 := (((p2.const_sub 1).mul (p2.const_sub 4)).const_mul (2 / 3)).add_const ((4 - 2 * √2) * k₁)
  have a2 := (hi.sub ((p2.mul_const √2).div_const 2)).const_mul k₁
  have a3 := ((((hi.const_sub 1.26).div_const 0.26).const_mul m).const_mul k₂).mul hi
  have a4 := hi.const_mul j
  have a5 := ((hh.mul (p2.const_sub 4)).mul (psi_deriv hx)).const_mul (m * (k₂ / 0.26 * (√2 / 2)))
  have hD := ((((a1.sub a2).sub_const (4 * k₂)).add a3).sub a4).sub a5
  refine hD.congr_deriv ?_
  simp only [id, Pi.mul_apply]
  rw [s2]
  generalize psi x = P
  generalize √(2 - x ^ 2) = h at *
  field_simp
  ring

end deriv

/-- A function whose derivative is a positive multiple of a decreasing function is smallest at an
end of the interval. -/
theorem star_min_ends {f R c : ℝ → ℝ} {a b : ℝ} (hR : AntitoneOn R (Set.Icc a b))
    (hc : ∀ x ∈ Set.Icc a b, 0 < c x) (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (c x * R x) x)
    {x v : ℝ} (hx : x ∈ Set.Icc a b) (ha : v ≤ f a) (hb : v ≤ f b) : v ≤ f x := by
  rcases le_total 0 (R x) with h | h
  · have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    have : MonotoneOn f (Set.Icc a x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy => (hf y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hf y (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hy := interior_subset hy
      rw [(hf y (hsub hy)).deriv]
      exact mul_nonneg (hc y (hsub hy)).le (h.trans (hR (hsub hy) hx hy.2))
    exact ha.trans (this ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1)
  · have hsub : Set.Icc x b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hx.1
    have : AntitoneOn f (Set.Icc x b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y hy => (hf y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hf y (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hy := interior_subset hy
      rw [(hf y (hsub hy)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (hc y (hsub hy)).le ((hR hx (hsub hy) hy.1).trans h)
    exact hb.trans (this ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2)

/-! The printed bounds for the derivative of the right side. -/

/-- the first term, `x < 1.26` -/
theorem first_le {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.26) : 2 / 3 * (4 * x ^ 3 - 10 * x) < -3.06 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1)]
/-- the first term beyond `1.26` -/
theorem first_le' {x : ℝ} (h1 : 1.26 ≤ x) (h2 : x ≤ 1.3254) :
    2 / 3 * (4 * x ^ 3 - 10 * x) < -2.4 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1)]
/-- the term `-k₁x(1-x/√2)` adds at most `1.14`: its derivative increases in `x` -/
theorem second_le {x : ℝ} (h2 : x ≤ 1.3254) : -(k₁ * (1 - x * √2)) ≤ 1.14 := by
  have hk : 0 ≤ k₁ := by linarith [kb.k1l]
  have h : -(k₁ * (1 - x * √2)) ≤ -(k₁ * (1 - 1.3254 * √2)) := by gcongr
  exact h.trans (by num_bound)
/-- `ψ` increases, so `ψ(x) ≤ ψ(1.26) < 1.15` -/
theorem psi_lt {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.26) : psi x < 1.15 := by
  have h : psi x ≤ psi 1.26 := by
    unfold psi
    have h0 : 0 < √(2 - (1.26:ℝ) ^ 2) := sqrt_pos.2 (by norm_num)
    apply arctan_mono
    gcongr
  exact h.trans_lt (by unfold psi; num_bound)
/-- `x(4-x²)/h` increases -/
theorem ratio_le {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.26) :
    x * (4 - x ^ 2) / √(2 - x ^ 2) ≤ 1.26 * (4 - 1.26 ^ 2) / √(2 - 1.26 ^ 2) := by
  have h0 : 0 < √(2 - (1.26:ℝ) ^ 2) := sqrt_pos.2 (by norm_num)
  have e2 : 1 ≤ x ^ 2 := by nlinarith
  have e3 : x ^ 2 ≤ 1.26 ^ 2 := by gcongr
  have hp : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by norm_num at e3 ⊢; linarith)
  rw [div_le_div_iff₀ hp h0]
  refine le_of_sq_le_sq ?_ (by positivity)
  have q1 : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := sq_sqrt (by norm_num at e3 ⊢; linarith)
  have q2 : √(2 - (1.26:ℝ) ^ 2) ^ 2 = 2 - 1.26 ^ 2 := sq_sqrt (by norm_num)
  simp only [mul_pow, q1, q2]
  generalize x ^ 2 = s at *
  norm_num at e3 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 e3),
    mul_nonneg (mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 e3)) (sub_nonneg.2 e2)]
/-- the last term adds at most `1.31` for `x < 1.26`, by `x(4-x²)/h` increasing, `ψ < 1.15`, `2xh ≤ x²+h² = 2` -/
theorem last_le {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.26) :
    k₂ / 0.26 * (√2 / 2) * ((x * (4 - x ^ 2) / √(2 - x ^ 2) + 2 * x * √(2 - x ^ 2)) * psi x
      - √2 * x) ≤ 1.31 := by
  have hk : 0 ≤ k₂ := by linarith [kb.k2l]
  have hs : 0 ≤ 2 - x ^ 2 := by nlinarith
  have r1 := ratio_le h1 h2
  have r2 : 2 * x * √(2 - x ^ 2) ≤ 2 := by
    nlinarith [sq_nonneg (x - √(2 - x ^ 2)), sq_sqrt hs]
  have p0 : 0 ≤ psi x := arctan_nonneg.2 (by positivity)
  have r3 : (x * (4 - x ^ 2) / √(2 - x ^ 2) + 2 * x * √(2 - x ^ 2)) * psi x
      ≤ (1.26 * (4 - 1.26 ^ 2) / √(2 - 1.26 ^ 2) + 2) * 1.15 := by
    have : 0 ≤ 1.26 * (4 - (1.26:ℝ) ^ 2) / √(2 - 1.26 ^ 2) := by
      apply div_nonneg _ (sqrt_nonneg _); norm_num
    exact mul_le_mul (add_le_add r1 r2) (psi_lt h1 h2).le p0 (by linarith)
  have r4 : √2 * 1 ≤ √2 * x := by gcongr
  calc _ ≤ k₂ / 0.26 * (√2 / 2) * ((1.26 * (4 - 1.26 ^ 2) / √(2 - 1.26 ^ 2) + 2) * 1.15 - √2 * 1) := by
        gcongr
    _ ≤ 1.31 := by num_bound
/-- "and the others nothing positive": so the right side decreases, on both pieces. -/
theorem bracket_deriv_neg {x j : ℝ} (hj : 0 ≤ j) (h1 : 1 ≤ x) (h2 : x ≤ 1.3254) :
    (x ≤ 1.26 → 2 / 3 * (4 * x ^ 3 - 10 * x) - k₁ * (1 - x * √2) + k₂ * 1 * ((1.26 - 2 * x) / 0.26)
      - j + 1 * (k₂ / 0.26 * (√2 / 2)) * ((x * (4 - x ^ 2) / √(2 - x ^ 2)
        + 2 * x * √(2 - x ^ 2)) * psi x - √2 * x) < 0) ∧
    (1.26 ≤ x → 2 / 3 * (4 * x ^ 3 - 10 * x) - k₁ * (1 - x * √2) - j < 0) := by
  have a2 := second_le h2
  constructor
  · intro h
    have a1 := first_le h1 h
    have a3 := last_le h1 h
    have a4 : k₂ * ((1.26 - 2 * x) / 0.26) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [kb.k2l])
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    linarith
  · intro h
    have a1 := first_le' h h2
    linarith

theorem RR_anti {m j a b : ℝ} (hj : 0 ≤ j) (ha : 1 ≤ a) (hb : b ≤ 1.3254)
    (hm : m = 0 ∨ m = 1 ∧ b ≤ 1.26) : AntitoneOn (RR m j) (Set.Icc a b) := by
  have hs : ∀ x ∈ Set.Icc a b, x ^ 2 < 2 := fun x hx => by
    have := hx.1; have := hx.2; nlinarith
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun y hy => (RR_deriv m j (hs y hy)).continuousAt.continuousWithinAt)
    (fun y hy => (RR_deriv m j (hs y (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx := interior_subset hx
  rw [(RR_deriv m j (hs x hx)).deriv]
  have h1 : 1 ≤ x := ha.trans hx.1
  have h2 : x ≤ 1.3254 := hx.2.trans hb
  rcases hm with rfl | ⟨rfl, hb'⟩
  · have h3 : 2 / 3 * (4 * x ^ 3 - 10 * x) < -2.4 := by
      rcases le_total x 1.26 with h | h
      · linarith [first_le h1 h]
      · exact first_le' h h2
    have := second_le h2
    simp only [zero_mul, mul_zero, add_zero]; linarith
  · have := (bracket_deriv_neg hj h1 h2).1 (hx.2.trans hb')
    linarith

/-- Eight pyramids with `x = 1` form a regular octahedron. -/
theorem star_one : star (1 * ((1.26 - 1) / 0.26)) 1 = 0 := by
  have w1 : 0 < √2 := by positivity
  have w2 : √2 ^ 2 = 2 := by norm_num
  have t1 : 0 < √3 := by positivity
  have t2 : √3 ^ 2 = 3 := by norm_num
  have q1 : √((2:ℝ) - 1 ^ 2) = 1 := by norm_num
  have q3 : √((4:ℝ) - 1 ^ 2) = √3 := by norm_num
  set φ := arctan (√2 / ((2 + √3) * (√2 * √3 + 2))) with hφ
  have hφ0 : 0 < φ := arctan_pos.2 (by positivity)
  have hφ1 : φ < 0.1 := by rw [hφ]; num_bound
  have hA : Astar = π / 2 - 4 * φ := by
    have hs : sin (4 * φ) = 1 / 3 := by
      have e : (4:ℝ) * φ = 2 * (2 * φ) := by ring
      have hc := cos_sq_arctan (√2 / ((2 + √3) * (√2 * √3 + 2)))
      rw [← hφ] at hc
      have hsc : sin φ = √2 / ((2 + √3) * (√2 * √3 + 2)) * cos φ := by
        have := tan_arctan (√2 / ((2 + √3) * (√2 * √3 + 2)))
        rw [← hφ, tan_eq_sin_div_cos] at this
        rwa [div_eq_iff (cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩).ne'] at this
      rw [e, sin_two_mul, sin_two_mul, cos_two_mul, hsc]
      have hu : √2 / ((2 + √3) * (√2 * √3 + 2)) = √2 * (2 - √3) * (√2 * √3 - 2) / 2 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)]
        have : (2 - √3) * (2 + √3) = 1 := by linear_combination -t2
        have h' : (√2 * √3 - 2) * (√2 * √3 + 2) = 2 := by
          linear_combination (√3 ^ 2) * w2 + 2 * t2
        linear_combination (-√2) * h' * ((2 - √3) * (2 + √3)) - 2 * √2 * this
      set u := √2 / ((2 + √3) * (√2 * √3 + 2)) with hudef
      -- `2u = (3-2√2)(1-u²)`
      have hq : 2 * u = (3 - 2 * √2) * (1 - u ^ 2) := by
        rw [hu]
        generalize √3 = t at *
        generalize √2 = w at *
        have t3 : t ^ 3 = 3 * t := by rw [pow_succ, t2]
        have t4 : t ^ 4 = 9 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, t2]; norm_num
        have w3 : w ^ 3 = 2 * w := by rw [pow_succ, w2]
        have w4 : w ^ 4 = 4 := by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, w2]; norm_num
        have w5 : w ^ 5 = 4 * w := by rw [show w ^ 5 = (w ^ 2) ^ 2 * w by ring, w2]; norm_num
        ring_nf
        simp only [t2, t3, t4, w2, w3, w4, w5]
        ring
      have hcs : cos φ ^ 2 * (1 + u ^ 2) = 1 := by rw [hc]; field_simp
      have h6 : 12 * u * (1 - u ^ 2) = (1 + u ^ 2) ^ 2 := by
        have hw3 : (3 - 2 * √2) * (3 + 2 * √2) = 1 := by linear_combination (-4) * w2
        have h7 : 1 - u ^ 2 = 2 * u * (3 + 2 * √2) := by
          linear_combination (-(3 + 2 * √2)) * hq - (1 - u ^ 2) * hw3
        have h8 : (1 + u ^ 2) ^ 2 = (1 - u ^ 2) ^ 2 + 4 * u ^ 2 := by ring
        rw [h8, h7]; linear_combination (-16 * u ^ 2) * w2
      have h9 : 2 * (2 * (u * cos φ) * cos φ) * (2 * cos φ ^ 2 - 1)
          = 4 * u * (cos φ ^ 2) * (2 * cos φ ^ 2 - 1) := by ring
      rw [h9]
      have hp : 0 < 1 + u ^ 2 := by positivity
      have hc' : cos φ ^ 2 = 1 / (1 + u ^ 2) := by rw [eq_div_iff hp.ne']; exact hcs
      rw [hc']
      field_simp
      linear_combination h6
    unfold Astar
    rw [← hs, arccos_eq_pi_div_two_sub_arcsin, arcsin_sin (by linarith [pi_gt_three]) (by linarith [pi_gt_three])]
  have hB : arctan √2 = (π - Astar) / 2 := by
    have h0 : 0 < arctan √2 := arctan_pos.2 w1
    have h1 := arctan_lt_pi_div_two √2
    have : cos (π - 2 * arctan √2) = 1 / 3 := by
      rw [cos_pi_sub, cos_two_mul, cos_sq_arctan, w2]; norm_num
    have : Astar = π - 2 * arctan √2 := by
      unfold Astar; rw [← this, arccos_cos (by linarith) (by linarith)]
    linarith
  have ht : 0 < 4 * π - 20 * (3 * Astar - π) := by num_bound
  have hp := pi_pos
  unfold star omS omL thS psi
  rw [q1, q3]
  simp only [mul_one, one_mul, one_pow, div_one]
  rw [← hφ, hB]
  have hf : φ = (π / 2 - Astar) / 4 := by linarith
  rw [hf]
  unfold k₁ k₂
  simp only [← show Astar = arccos (1 / 3) from rfl]
  generalize Astar = A at *
  have hL : (1.26 - 1) / 0.26 = (1:ℝ) := by norm_num
  rw [hL]
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * π - 20 * (3 * A - π) := ⟨_, rfl⟩
  have hA' : A = (24 * π - T) / 60 := by rw [hT]; ring
  rw [← hT] at ht ⊢
  rw [hA']
  field_simp
  ring

/-- `G_* ≥ 0` on `[1,ℓ]` and `G_* ≥ ρψ` on `[ℓ,u]`. -/
theorem star_bounds {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.3254) :
    (x ≤ 1.2315 → 0 ≤ star (Lfun x) x) ∧ (1.2315 ≤ x → 0.00815 * psi x ≤ star (Lfun x) x) := by
  have L1 : ∀ x : ℝ, x ≤ 1.26 → Lfun x = 1 * ((1.26 - x) / 0.26) := fun x hx => by
    unfold Lfun; rw [max_eq_left (div_nonneg (by linarith) (by norm_num))]; ring
  have L2 : ∀ x : ℝ, 1.26 ≤ x → Lfun x = 0 * ((1.26 - x) / 0.26) := fun x hx => by
    unfold Lfun; rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]; ring
  have hc : ∀ a b : ℝ, 1 ≤ a → b ≤ 1.3254 → ∀ x ∈ Set.Icc a b,
      0 < √2 / (√(2 - x ^ 2) * (4 - x ^ 2)) := fun a b ha hb x hx => by
    have h1 := hx.1; have h2 := hx.2
    have : x ^ 2 < 2 := by nlinarith
    have : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
    have : 0 < 4 - x ^ 2 := by linarith
    positivity
  have hd : ∀ m j a b : ℝ, 1 ≤ a → b ≤ 1.3254 → ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun x => star (m * ((1.26 - x) / 0.26)) x - j * psi x)
      (√2 / (√(2 - x ^ 2) * (4 - x ^ 2)) * RR m j x) x := fun m j a b ha hb x hx => by
    have h1 := hx.1; have h2 := hx.2
    exact star_deriv m j (by linarith) (by nlinarith)
  constructor
  · intro h
    have := star_min_ends (f := fun x => star (1 * ((1.26 - x) / 0.26)) x - 0 * psi x) (v := 0)
      (RR_anti (m := 1) (j := 0) (a := 1) (b := 1.2315) le_rfl le_rfl (by norm_num)
      (Or.inr ⟨rfl, by norm_num⟩)) (hc _ _ le_rfl (by norm_num)) (hd 1 0 _ _ le_rfl (by norm_num))
      ⟨h1, h⟩ (by simp only [star_one]; simp) (by num_bound)
    rw [L1 x (by linarith)]
    simpa using this
  · intro h
    rcases le_total x 1.26 with h' | h'
    · have := star_min_ends (f := fun x => star (1 * ((1.26 - x) / 0.26)) x - 0.00815 * psi x) (v := 0)
        (RR_anti (m := 1) (j := 0.00815) (a := 1.2315) (b := 1.26) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl, by norm_num⟩)) (hc _ _ (by norm_num) (by norm_num))
        (hd 1 _ _ _ (by norm_num) (by norm_num)) ⟨h, h'⟩ (by num_bound) (by num_bound)
      rw [L1 x h']
      linarith
    · have := star_min_ends (f := fun x => star (0 * ((1.26 - x) / 0.26)) x - 0.00815 * psi x) (v := 0)
        (RR_anti (m := 0) (j := 0.00815) (a := 1.26) (b := 1.3254) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl rfl)) (hc _ _ (by norm_num) (by norm_num))
        (hd 0 _ _ _ (by norm_num) (by norm_num)) ⟨h', h2⟩ (by num_bound) (by num_bound)
      rw [L2 x h']
      linarith

end KeplerHand.Vol
