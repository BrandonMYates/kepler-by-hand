module

public import Mathlib

/-! Chapter 2, Section 6, "Range of the displacement", lower half: the bounds `-L < .49, .62, .75, .81`
of (11). By (15), `-L ≤ 2 τ/(H(v)+H(t))` with `τ = t - v`, and `H(t)² = 2P(1+t) - (t-v)²`, where
`4P = (1-v)² - d²`, `|d| ≤ .13`.

On an edge `LL`, `H(t) ≥ H(v) ≥ .70 - .55 v`. On the others `low_core` is concavity in `t`: `H(t)` is
at least the smaller of the bounds for `H(v)` and for `H` at the column `.60`, `.67`, `.68`. The
printed table supplies the numbers at `v = .26` and `v = .316`, and its chord in between. -/

@[expose] public section

namespace KeplerHand.Ch2B

private theorem sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc; push Not at hc; nlinarith

theorem low_LL {v P τ H0 H : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.316) (_ : 1 - 2 * v ≤ 4 * P)
    (hP2 : (1 - v) ^ 2 - 0.0169 ≤ 4 * P) (hs : 0 ≤ τ) (hτ1 : τ ≤ 0.341 - 0.58 * v) (h0 : 0 ≤ H0)
    (h1 : 0 ≤ H) (e0 : H0 ^ 2 = 2 * P * (1 + v)) (e1 : H ^ 2 = 2 * P * (1 + v + τ) - τ ^ 2) :
    2 * τ ≤ 0.49 * (H0 + H) := by
  -- `H(v) ≥ .70 - .55 v`
  have a : 0.70 - 0.55 * v ≤ H0 := sq_le h0 (by
    rw [e0]
    have := mul_le_mul_of_nonneg_right hP2 (by linarith : 0 ≤ 1 + v)
    norm_num at *
    nlinarith [mul_nonneg hv (sub_nonneg.2 hv'), mul_nonneg (mul_nonneg hv hv) (sub_nonneg.2 hv')])
  -- `t` lies below the maximum of `D`, so `H(t) ≥ H(v)`
  have b : H0 ≤ H := sq_le h1 (by
    rw [e0, e1]
    have : τ ≤ 2 * P := by norm_num at *; nlinarith [sq_nonneg v]
    nlinarith)
  linarith

/-- concavity of `D` in `t` between `v` and `T₀` -/
theorem low_core {v P τ H0 H T0 h0 h1 : ℝ} (hv : 0 ≤ v) (hP2 : (1 - v) ^ 2 - 0.0169 ≤ 4 * P)
    (hs : 0 ≤ τ) (hτ : τ ≤ T0 - v) (p0 : 0 ≤ H0) (p1 : 0 ≤ H) (e0 : H0 ^ 2 = 2 * P * (1 + v))
    (e1 : H ^ 2 = 2 * P * (1 + v + τ) - τ ^ 2) (hT : 0 ≤ T0) (q0 : 0 ≤ h0) (q1 : 0 ≤ h1) (q : h1 ≤ h0)
    (c0 : h0 ^ 2 ≤ ((1 - v) ^ 2 - 0.0169) / 2 * (1 + v))
    (c1 : h1 ^ 2 ≤ ((1 - v) ^ 2 - 0.0169) / 2 * (1 + T0) - (T0 - v) ^ 2) : h0 ≤ H0 ∧ h1 ≤ H := by
  have a : h0 ^ 2 ≤ 2 * P * (1 + v) := by
    have := mul_le_mul_of_nonneg_right hP2 (by linarith : 0 ≤ 1 + v); linarith
  have b : h1 ^ 2 ≤ 2 * P * (1 + T0) - (T0 - v) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hP2 (by linarith : 0 ≤ 1 + T0); linarith
  have a' : h1 ^ 2 ≤ 2 * P * (1 + v) := le_trans (by nlinarith) a
  refine ⟨sq_le p0 (by rw [e0]; exact a), sq_le p1 ?_⟩
  rw [e1]
  rcases (hs.trans hτ).eq_or_lt with z | z
  · have : τ = 0 := by linarith
    subst this; linarith
  · have k : 0 ≤ (T0 - v) * (2 * P * (1 + v + τ) - τ ^ 2 - h1 ^ 2) := by
      have k1 := mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 a')
      have k2 := mul_nonneg hs (sub_nonneg.2 b)
      have k3 := mul_nonneg (mul_nonneg z.le hs) (sub_nonneg.2 hτ)
      nlinarith
    linarith [(mul_nonneg_iff_of_pos_left z).1 k]

/-- the column `H(v)` -/
theorem HvA {v : ℝ} (hv : 0 ≤ v) (c : v ≤ 0.26) :
    (0.578 : ℝ) ^ 2 ≤ ((1 - v) ^ 2 - 0.0169) / 2 * (1 + v) := by
  norm_num at *
  nlinarith [mul_nonneg hv (sub_nonneg.2 c), mul_nonneg (mul_nonneg hv hv) (sub_nonneg.2 c)]

theorem HvB {v : ℝ} (c : 0.26 ≤ v) (hv' : v ≤ 0.316) :
    (0.578 - (0.578 - 0.544) / 0.056 * (v - 0.26)) ^ 2 ≤ ((1 - v) ^ 2 - 0.0169) / 2 * (1 + v) := by
  norm_num at *
  nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 hv'),
    mul_nonneg (mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 hv')) (sub_nonneg.2 c)]

theorem low_HL {v P τ H0 H : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.316) (_ : 1 - 2 * v ≤ 4 * P)
    (hP2 : (1 - v) ^ 2 - 0.0169 ≤ 4 * P) (hs : 0 ≤ τ) (hτ1 : τ ≤ 0.341) (hτ2 : τ ≤ 0.60 - v)
    (h0 : 0 ≤ H0) (h1 : 0 ≤ H) (e0 : H0 ^ 2 = 2 * P * (1 + v))
    (e1 : H ^ 2 = 2 * P * (1 + v + τ) - τ ^ 2) : 2 * τ ≤ 0.62 * (H0 + H) := by
  rcases le_total v 0.26 with c | c
  · obtain ⟨a, b⟩ := low_core (T0 := 0.60) (h0 := 0.578) (h1 := 0.55) hv hP2 hs (by linarith) h0 h1 e0 e1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (HvA hv c) (by norm_num at *; nlinarith)
    linarith
  · -- `.26 < v < .316`: the chords of the last two rows of the table
    obtain ⟨a, b⟩ := low_core (T0 := 0.60) (h0 := 0.578 - (0.578 - 0.544) / 0.056 * (v - 0.26))
      (h1 := 0.55 - (0.55 - 0.525) / 0.056 * (v - 0.26)) hv hP2 hs (by linarith) h0 h1 e0 e1
      (by norm_num) (by linarith) (by linarith) (by linarith) (HvB c hv')
      (by norm_num at *; nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 hv')])
    linarith

theorem low_HH {v P τ H0 H : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.316) (_ : 1 - 2 * v ≤ 4 * P)
    (hP2 : (1 - v) ^ 2 - 0.0169 ≤ 4 * P) (hs : 0 ≤ τ) (hτ1 : τ ≤ 0.41) (hτ2 : τ ≤ 0.67 - v)
    (h0 : 0 ≤ H0) (h1 : 0 ≤ H) (e0 : H0 ^ 2 = 2 * P * (1 + v))
    (e1 : H ^ 2 = 2 * P * (1 + v + τ) - τ ^ 2) : 2 * τ ≤ 0.75 * (H0 + H) := by
  rcases le_total v 0.26 with c | c
  · obtain ⟨a, b⟩ := low_core (T0 := 0.67) (h0 := 0.578) (h1 := 0.524) hv hP2 hs (by linarith) h0 h1 e0 e1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (HvA hv c) (by norm_num at *; nlinarith)
    linarith
  · -- `.26 < v < .316`: the chords of the last two rows of the table
    obtain ⟨a, b⟩ := low_core (T0 := 0.67) (h0 := 0.578 - (0.578 - 0.544) / 0.056 * (v - 0.26))
      (h1 := 0.524 - (0.524 - 0.501) / 0.056 * (v - 0.26)) hv hP2 hs (by linarith) h0 h1 e0 e1
      (by norm_num) (by linarith) (by linarith) (by linarith) (HvB c hv')
      (by norm_num at *; nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 hv')])
    linarith

theorem low_FL {v P τ H0 H : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.316) (_ : 1 - 2 * v ≤ 4 * P)
    (hP2 : (1 - v) ^ 2 - 0.0169 ≤ 4 * P) (hs : 0 ≤ τ) (hτ1 : τ ≤ 0.441) (hτ2 : τ ≤ 0.671 - v)
    (h0 : 0 ≤ H0) (h1 : 0 ≤ H) (e0 : H0 ^ 2 = 2 * P * (1 + v))
    (e1 : H ^ 2 = 2 * P * (1 + v + τ) - τ ^ 2) : 2 * τ ≤ 0.81 * (H0 + H) := by
  rcases le_total v 0.26 with c | c
  · obtain ⟨a, b⟩ := low_core (T0 := 0.68) (h0 := 0.578) (h1 := 0.519) hv hP2 hs (by linarith) h0 h1 e0 e1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (HvA hv c) (by norm_num at *; nlinarith)
    linarith
  · -- `.26 < v < .316`: the chords of the last two rows of the table
    obtain ⟨a, b⟩ := low_core (T0 := 0.68) (h0 := 0.578 - (0.578 - 0.544) / 0.056 * (v - 0.26))
      (h1 := 0.519 - (0.519 - 0.496) / 0.056 * (v - 0.26)) hv hP2 hs (by linarith) h0 h1 e0 e1
      (by norm_num) (by linarith) (by linarith) (by linarith) (HvB c hv')
      (by norm_num at *; nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 hv')])
    linarith

end KeplerHand.Ch2B
