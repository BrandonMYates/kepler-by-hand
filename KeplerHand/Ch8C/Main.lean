module

public import KeplerHand.Ch8C.Numer

/-! Chapter 8 (Hexagon.tex), Section 4 "Two free HM edges": if `HH` is in contact and both `HM`
edges are free at a minimum, both are active (`hhmBothActive`).

* `no_both_bare`: "Two bare edges".
* `no_bare_small`: "Only `x` bare, `x < .58`".
* `no_bare_neg`: "Only `x` bare, `x ≥ .58`", the table for `y ≤ 0`.
* `no_bare_pos`: the same for `y > 0`. -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Supported (Lifts Adm)
open Lab

/-- "A nonpositive coordinate has dot at most `.26`", as all dots are at most `.63`. -/
theorem coord_pos {h x y z : ℝ} (h1 : h ^ 2 < 1) (H : IsComp x y z)
    (hy : circT h y ≤ 0.63) (hz : circT h z ≤ 0.63) (hx : 0.26 < circT h x) : 0 < x := by
  have e := circT_id (h := h) H
  have cy := cos_pos_of_abs H.2.1
  have cz := cos_pos_of_abs H.2.2.1
  have : 0 < 4 * (1 - h ^ 2) * sin x * cos y * cos z := by linarith
  have : 0 < sin x := by
    have k : 0 < 4 * (1 - h ^ 2) * cos y * cos z := by
      have := sub_pos.2 h1
      positivity
    refine pos_of_mul_pos_right (a := 4 * (1 - h ^ 2) * cos y * cos z) ?_ k.le
    linarith
  by_contra hc
  have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc)
    (by linarith [(abs_lt.1 H.1).1, pi_pos])
  linarith

/-- What the arguments below use about the position: `HH` in contact, `Q₀ = x + y`. -/
structure HHPos (a b c t X Y h z x y : ℝ) : Prop where
  m : IsMinHHM a b c t X Y
  Q : Cir a b c t X Y h z x y
  f2 : X < contact (1 + c) (1 + a)
  f3 : Y < contact (1 + a) (1 + b)
  t0 : 0.5 ≤ t
  t1 : t ≤ 0.63

section
variable {a b c t X Y h z x y : ℝ} (P : HHPos a b c t X Y h z x y)
include P

theorem HHPos.h2 : h ^ 2 < 1 := by have := P.Q.h0; have := P.Q.h1; nlinarith
theorem HHPos.X1 : X ≤ 0.63 := (adm_lt P.m.adm).2.1
theorem HHPos.Y1 : Y ≤ 0.63 := (adm_lt P.m.adm).2.2
theorem HHPos.ca : c + a ≤ 0.26 := by have A := P.m.adm; linarith [A.sum, A.h₂]
theorem HHPos.ba : b + a ≤ 0.26 := by have A := P.m.adm; linarith [A.sum, A.h₃]
theorem HHPos.z0 : 0 < z := coord_pos P.h2 P.Q.comp (by rw [← P.Q.X_eq]; exact P.X1)
  (by rw [← P.Q.Y_eq]; exact P.Y1) (by rw [← P.Q.t_eq]; linarith [P.t0])
theorem HHPos.x0 (h : 0.26 < X) : 0 < x := coord_pos P.h2 P.Q.comp.rot (by rw [← P.Q.Y_eq]; exact P.Y1)
  (by rw [← P.Q.t_eq]; exact P.t1) (by rw [← P.Q.X_eq]; exact h)
theorem HHPos.y0 (h : 0.26 < Y) : 0 < y := coord_pos P.h2 P.Q.comp.rot.rot
  (by rw [← P.Q.t_eq]; exact P.t1) (by rw [← P.Q.X_eq]; exact P.X1) (by rw [← P.Q.Y_eq]; exact h)
theorem HHPos.Q1 : x + y < π / 2 := by linarith [P.z0, P.Q.comp.2.2.2]
/-- `e = p sin² Q₀ = (1-t)/2` -/
theorem HHPos.e_eq : (1 - h ^ 2) * sin (x + y) ^ 2 = (1 - t) / 2 := by
  rw [show x + y = π / 2 - z by linarith [P.Q.comp.2.2.2], sin_pi_div_two_sub, P.Q.t_eq, circT]
  ring
theorem HHPos.pX : (1 - h ^ 2) * cos x ^ 2 = (1 - X) / 2 := by rw [P.Q.X_eq, circT]; ring
theorem HHPos.pY : (1 - h ^ 2) * cos y ^ 2 = (1 - Y) / 2 := by rw [P.Q.Y_eq, circT]; ring

/-- the other `HM` edge always has a curvature bound of the kind needed at a switch -/
theorem HHPos.curvY : ∃ κ, CurvGe (edgeV b a h) y κ := by
  have A := P.m.adm
  rcases lt_or_ge ((2.25 + 0.25 * b + 0.45 * a) * (1 + Y) ^ (1 / 3 : ℝ)) (W H b + W M a) with q | q
  · exact ⟨_, curv_active_edge P.Q.h0 P.Q.h1 P.Q.comp.2.2.1 (by rw [← P.Q.Y_eq]; exact q)⟩
  · have := dot_gt_of_bare A.h₂ A.h₁ P.ba A.lo₃ q
    exact ⟨_, curv_bare_edge P.Q.h0 P.Q.h1 (P.y0 (by linarith)) (abs_lt.1 P.Q.comp.2.2.1).2
      (by rw [← P.Q.Y_eq]; exact q)⟩

theorem HHPos.not_switch :
    (2.25 + 0.25 * c + 0.45 * a) * (1 + X) ^ (1 / 3 : ℝ) ≠ W H c + W M a := by
  intro sw
  have A := P.m.adm
  obtain ⟨κ, k⟩ := P.curvY
  have := dot_gt_of_bare A.h₃ A.h₁ P.ca A.lo₂ sw.ge
  exact no_switch P.m P.Q P.f2 P.f3 (P.x0 (by linarith)) k sw

omit P in
theorem K_ge {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) : 2.44 ≤ W H b + W M a := by
  rw [W_sum]; linarith

/-- "Two bare edges" -/
theorem no_both_bare
    (bX : W H c + W M a ≤ (2.25 + 0.25 * c + 0.45 * a) * (1 + X) ^ (1 / 3 : ℝ))
    (bY : W H b + W M a ≤ (2.25 + 0.25 * b + 0.45 * a) * (1 + Y) ^ (1 / 3 : ℝ)) : False := by
  have A := P.m.adm
  have x0 := P.x0 (by linarith [dot_gt_of_bare A.h₃ A.h₁ P.ca A.lo₂ bX])
  have y0 := P.y0 (by linarith [dot_gt_of_bare A.h₂ A.h₁ P.ba A.lo₃ bY])
  have k1 := curv_bare_edge P.Q.h0 P.Q.h1 x0 (abs_lt.1 P.Q.comp.2.1).2 (by rw [← P.Q.X_eq]; exact bX)
  have k2 := curv_bare_edge P.Q.h0 P.Q.h1 y0 (abs_lt.1 P.Q.comp.2.2.1).2 (by rw [← P.Q.Y_eq]; exact bY)
  have n := no_pair P.m P.Q P.f2 P.f3 k1 k2
  have pos := two_bare P.Q.hh P.Q.h1 (K_ge A.h₃ A.h₁) (K_ge A.h₂ A.h₁) x0 y0 P.Q1
    (by rw [P.e_eq]; linarith [P.t1])
  rw [← mul_add] at n
  exact absurd (mul_pos (sub_pos.2 P.h2) pos) (not_lt.2 n)

/-- The test (R6) with `Jz = K` at most `2.988` and the chord bound for `Jy`. -/
theorem no_bare_of_bd (hh : 0.63 < h)
    (bX : W H c + W M a < (2.25 + 0.25 * c + 0.45 * a) * (1 + X) ^ (1 / 3 : ℝ))
    (aY : (2.25 + 0.25 * b + 0.45 * a) * (1 + Y) ^ (1 / 3 : ℝ) < W H b + W M a)
    (Y0 : -0.044 ≤ Y) (B : r6bd X Y < 0) : False := by
  have A := P.m.adm
  have T := adm_triDots A
  have Y1 := (dot_lt_of_active A.h₂ A.h₁ P.ba A.lo₃ aY.le).le
  have hg : HeightGe h t X Y := by
    rw [P.Q.t_eq, P.Q.X_eq, P.Q.Y_eq]
    exact (circleFormulas h _ _ _ P.Q.h0 P.Q.h1 P.Q.comp).2.1 h P.Q.h0 le_rfl
  refine r6_exclude P.m T hh P.Q.h1 hg P.f2 bX (lt_of_le_of_lt ?_ B)
  refine r6dG_le_bd T (K_ge A.h₃ A.h₁) ?_ ?_ P.t0 P.t1
    (dot_gt_of_bare A.h₃ A.h₁ P.ca A.lo₂ bX.le).le Y0 Y1
  · have : 0 ≤ C H H b c t := le_max_right _ _
    simp only [coefHH, W, wt, sl]
    linarith [A.sum, A.h₁]
  · rw [coefHM_eq, min_eq_right aY.le]
    exact chord_Jy (by linarith [A.h₁, A.h₂]) Y0 Y1

/-- `cos² x ≥ q` gives `1 - Y ≤ (1-X)/q` -/
theorem HHPos.Y_low {q : ℝ} (q0 : 0 < q) (hq : q ≤ cos x ^ 2) : q * (1 - Y) ≤ 1 - X := by
  have p0 := sub_pos.2 P.h2
  have e1 := P.pX
  have e2 := P.pY
  have : (1 - h ^ 2) * cos y ^ 2 ≤ 1 - h ^ 2 := by nlinarith [cos_sq_le_one y]
  have : (1 - h ^ 2) * q ≤ (1 - h ^ 2) * cos x ^ 2 := mul_le_mul_of_nonneg_left hq p0.le
  nlinarith

/-- "Only `x` bare, `x < .58`" -/
theorem no_bare_small (hx : x < 0.58)
    (bX : W H c + W M a < (2.25 + 0.25 * c + 0.45 * a) * (1 + X) ^ (1 / 3 : ℝ))
    (aY : (2.25 + 0.25 * b + 0.45 * a) * (1 + Y) ^ (1 / 3 : ℝ) < W H b + W M a) : False := by
  have A := P.m.adm
  have X0 := dot_gt_of_bare A.h₃ A.h₁ P.ca A.lo₂ bX.le
  have x0 := P.x0 (by linarith)
  have cx : 0.8364 ≤ cos x := by
    have : (0.8364 : ℝ) ≤ cos 0.58 := by num_bound
    exact this.trans (cos_le_cos_of_nonneg_of_le_pi x0.le (by linarith [pi_gt_three]) hx.le)
  have cx2 : 0.6995 ≤ cos x ^ 2 := by nlinarith
  have hh : 0.63 < h := by
    have e := P.pX
    have := sub_pos.2 P.h2
    by_contra hc
    have h0 := P.Q.h0
    have : h ^ 2 ≤ 0.3969 := by nlinarith
    nlinarith
  have low := P.Y_low (by norm_num) cx2
  have Yl : 1 - 1.43 * (1 - X) ≤ Y := by nlinarith [P.X1]
  refine no_bare_of_bd P hh bX aY (by linarith) (lt_of_le_of_lt
    (bd_anti (by linarith) P.X1 Yl P.Y1) (bd_small X0.le P.X1))

/-- "Only `x` bare, `x ≥ .58`", the case `y > 0`. -/
theorem no_bare_pos (hx : 0.58 ≤ x) (y0 : 0 < y)
    (bX : W H c + W M a < (2.25 + 0.25 * c + 0.45 * a) * (1 + X) ^ (1 / 3 : ℝ))
    (aY : (2.25 + 0.25 * b + 0.45 * a) * (1 + Y) ^ (1 / 3 : ℝ) < W H b + W M a) : False := by
  have A := P.m.adm
  have h0 := P.Q.h0
  have p0 := sub_pos.2 P.h2
  have x1 := (abs_lt.1 P.Q.comp.2.1).2
  have y1 := (abs_lt.1 P.Q.comp.2.2.1).2
  have cx := cos_pos_of_abs P.Q.comp.2.1
  -- `h < .869`
  have h869 : h ≤ 0.869 := by
    have hg := (circleFormulas h _ _ _ h0 P.Q.h1 P.Q.comp).2.1 h h0 le_rfl
    rw [← P.Q.t_eq, ← P.Q.X_eq, ← P.Q.Y_eq] at hg
    have T := adm_triDots A
    have := (heightDot h t X Y h0.le P.Q.h1 (abs_le.2 ⟨T.lo₁.le, T.hi₁.le⟩)
      (abs_le.2 ⟨T.lo₂.le, T.hi₂.le⟩) (abs_le.2 ⟨T.lo₃.le, T.hi₃.le⟩) hg).2.2.2.2.2
    have := P.X1; have := P.Y1; have := P.t1
    by_contra hc
    nlinarith
  rcases R_pos P.Q.hh h869 hx x1 with R | ⟨x68, h78⟩
  · have k1 := curv_bare_edge h0 P.Q.h1 (by linarith) x1 (by rw [← P.Q.X_eq]; exact bX.le)
    have k2 := curv_active_edge h0 P.Q.h1 P.Q.comp.2.2.1 (by rw [← P.Q.Y_eq]; exact aY)
    have n := no_pair P.m P.Q P.f2 P.f3 k1 k2
    have J := curvJ_third_nonneg P.Q.hh P.Q.h1 y0.le y1
    have S := circS_pos h0 P.Q.h1 x
    have s2 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have K := K_ge A.h₃ A.h₁
    have q1 : 2.44 * h * sin (2 * x) / circS h x ^ 2 ≤
        (W H c + W M a) * h * sin (2 * x) / circS h x ^ 2 := by gcongr
    have q2 := R8_eq (h := h) cx
    have q3 : 0 < 2 * cos x ^ 2 * (Rf h (tan x) - 2.356) :=
      mul_pos (by positivity) (by linarith)
    have q4 : 2.356 * cos (2 * y) ≤ 2.356 := by linarith [cos_le_one (2 * y)]
    have l0 : 0 ≤ (2.25 + 0.25 * b + 0.45 * a) * curvJ (1 / 3) h y :=
      mul_nonneg (by linarith [A.h₁, A.h₂]) J
    have : 0 < (1 - h ^ 2) * ((W H c + W M a) * h * sin (2 * x) / circS h x ^ 2
        - 2.356 * cos (2 * x) - 2.356 * cos (2 * y)) := mul_pos p0 (by linarith)
    linarith
  · have cx2 : 0.6025 ≤ cos x ^ 2 := by
      have : (0.7774 : ℝ) ≤ cos 0.68 := by num_bound
      have := this.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
        x68.le)
      nlinarith
    have low := P.Y_low (by norm_num) cx2
    have X0 := dot_gt_of_bare A.h₃ A.h₁ P.ca A.lo₂ bX.le
    have Y1 := dot_lt_of_active A.h₂ A.h₁ P.ba A.lo₃ aY.le
    have Y0 : 0.216 ≤ Y := by
      have := P.pY
      nlinarith [cos_sq_le_one y]
    exact no_bare_of_bd P (by linarith) bX aY (by linarith)
      (bd_strip X0.le P.X1 Y0 Y1.le (by nlinarith [P.X1]))

set_option maxHeartbeats 1000000 in
/-- "Only `x` bare, `x ≥ .58`", the table for `y = -s ≤ 0`. -/
theorem no_bare_neg (hy : y ≤ 0)
    (bX : W H c + W M a < (2.25 + 0.25 * c + 0.45 * a) * (1 + X) ^ (1 / 3 : ℝ))
    (aY : (2.25 + 0.25 * b + 0.45 * a) * (1 + Y) ^ (1 / 3 : ℝ) < W H b + W M a) : False := by
  have A := P.m.adm
  have h0 := P.Q.h0
  have h1 := P.Q.h1
  have p0 := sub_pos.2 P.h2
  have h63 : 0.3969 ≤ h ^ 2 := by nlinarith [P.Q.hh]
  have x1 := (abs_lt.1 P.Q.comp.2.1).2
  have x0 := P.x0 (by linarith [dot_gt_of_bare A.h₃ A.h₁ P.ca A.lo₂ bX.le])
  have cx := cos_pos_of_abs P.Q.comp.2.1
  obtain ⟨s, rfl⟩ : ∃ s, y = -s := ⟨-y, by ring⟩
  have s0 : 0 ≤ s := by linarith
  have s1 := (abs_lt.1 P.Q.comp.2.2.1).1
  have eX := P.pX
  have eQ := P.e_eq
  have X1 := P.X1
  have t1 := P.t1
  have Q1 := P.Q1
  have Q0 : 0 ≤ x + -s := by
    have := P.z0; have := P.Q.comp.2.2.2; have := (abs_lt.1 P.Q.comp.1).2; linarith
  have sQ : 0 ≤ sin (x + -s) := sin_nonneg_of_nonneg_of_le_pi Q0 (by linarith)
  -- `2 r ≤ 1 - sin s` with `r = .185/p`: both `cos² x` and `sin² Q₀` are at least `r`
  have ps : 0.37 ≤ (1 - h ^ 2) * (1 - sin s) := by
    have e : 2 * (cos x * sin (x + -s)) = sin (2 * x - s) - sin s := by
      have a := sin_add (x + -s) x
      have b := sin_sub (x + -s) x
      rw [show x + -s + x = 2 * x - s by ring] at a
      rw [show x + -s - x = -s by ring, sin_neg] at b
      linarith
    have l1 := sin_le_one (2 * x - s)
    have : 0.185 ≤ (1 - h ^ 2) * (cos x * sin (x + -s)) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have : ((1 - h ^ 2) * (cos x * sin (x + -s))) ^ 2 =
          ((1 - h ^ 2) * cos x ^ 2) * ((1 - h ^ 2) * sin (x + -s) ^ 2) := by ring
      rw [this, eX, eQ]
      nlinarith
    nlinarith
  have ssin0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi s0 (by linarith)
  have sin_low {u v : ℝ} (u0 : 0 ≤ u) (uv : u ≤ v) (v1 : v ≤ π / 2) : sin u ≤ sin v :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) v1 uv
  have h795 : h ≤ 0.795 := by
    by_contra hc
    nlinarith
  have s398 : s < 0.398 := by
    by_contra hc
    have a : (0.387 : ℝ) ≤ sin 0.398 := by num_bound
    have := a.trans (sin_low (by norm_num) (not_lt.1 hc) (by linarith))
    nlinarith
  have h70 : 0.28 ≤ s → h ≤ 0.70 := by
    intro hs
    have a : (0.276 : ℝ) ≤ sin 0.28 := by num_bound
    have := a.trans (sin_low (by norm_num) hs (by linarith))
    by_contra hc
    nlinarith
  -- `x ≥ q + s`
  have Qlow {u v : ℝ} (u1 : u ≤ 1) (hu : sin u ≤ v) (hv : (1 - h ^ 2) * v ^ 2 < 0.185) :
      u ≤ x + -s := by
    by_contra hc
    have hc := not_le.1 hc
    have l := (sin_low Q0 hc.le (by linarith [pi_gt_three])).trans hu
    have : (1 - h ^ 2) * sin (x + -s) ^ 2 ≤ (1 - h ^ 2) * v ^ 2 := by gcongr
    linarith
  have q586 : 0.586 + s ≤ x := by
    have := Qlow (u := 0.586) (v := 0.5531) (by norm_num) (by num_bound) (by nlinarith)
    linarith
  -- (R8)
  have k1 := curv_bare_edge h0 h1 x0 x1 (by rw [← P.Q.X_eq]; exact bX.le)
  have k2 := curv_active_edge h0 h1 P.Q.comp.2.2.1 (by rw [← P.Q.Y_eq]; exact aY)
  have n := no_pair P.m P.Q P.f2 P.f3 k1 k2
  rw [curvJ_neg] at n
  have S := circS_pos h0 h1 x
  have s2 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have K := K_ge A.h₃ A.h₁
  have q1 : 2.44 * h * sin (2 * x) / circS h x ^ 2 ≤
      (W H c + W M a) * h * sin (2 * x) / circS h x ^ 2 := by gcongr
  have q2 := R8_eq (h := h) cx
  have cs : 2.356 - 2.356 * cos (2 * -s) = 4.712 * sin s ^ 2 := by
    rw [show 2 * -s = -(2 * s) by ring, cos_neg, cos_two_mul, cos_sq']; ring
  have cx2 : 0.613 ≤ 2 * cos x ^ 2 := by nlinarith
  have l1 : 2.25 + 0.25 * b + 0.45 * a ≤ 2.367 := by linarith [A.h₁, A.h₂, P.ba]
  have l0 : 0 < 2.25 + 0.25 * b + 0.45 * a := by linarith [A.h₁, A.h₂]
  -- one row of the table
  have row {R J u H₀ : ℝ} (hR : R ≤ Rf h (tan x)) (R0 : 2.356 ≤ R) (J0 : 0 ≤ J)
      (hJ : curvJ (1 / 3) h s ≤ J * (h * (1 - h ^ 2))) (hu0 : 0 ≤ u) (hu : u ≤ sin s)
      (hH : h ≤ H₀) (num : 2.367 * H₀ * J < 0.613 * (R - 2.356) + 4.712 * u ^ 2) : False := by
    have a1 : 0.613 * (R - 2.356) ≤ 2 * cos x ^ 2 * (Rf h (tan x) - 2.356) :=
      mul_le_mul cx2 (by linarith) (by linarith) (by positivity)
    have a2 : u ^ 2 ≤ sin s ^ 2 := by gcongr
    have a3 : (2.25 + 0.25 * b + 0.45 * a) * curvJ (1 / 3) h s ≤
        (1 - h ^ 2) * (2.367 * H₀ * J) := by
      calc _ ≤ (2.25 + 0.25 * b + 0.45 * a) * (J * (h * (1 - h ^ 2))) := by gcongr
        _ ≤ 2.367 * (J * (H₀ * (1 - h ^ 2))) := by gcongr
        _ = _ := by ring
    have : 0 < (1 - h ^ 2) * ((W H c + W M a) * h * sin (2 * x) / circS h x ^ 2
        - 2.356 * cos (2 * x) - 2.356 * cos (2 * -s) - 2.367 * H₀ * J) :=
      mul_pos p0 (by linarith)
    linarith
  obtain ⟨R1, R2, R3, R4⟩ := R_table P.Q.hh x1
  obtain ⟨J1, J2, J3⟩ := J_table P.Q.hh h1 s0
  rcases le_or_gt s 0.14 with s14 | s14
  · rcases le_or_gt h 0.75 with h75 | h75
    · exact row (R1 h75 (by linarith)) (by norm_num) (by norm_num) (J1 s14) le_rfl ssin0 h75
        (by norm_num)
    · have := Qlow (u := 0.707) (v := 0.6496) (by norm_num) (by num_bound) (by nlinarith)
      exact row (R2 h75.le h795 (by linarith)) (by norm_num) (by norm_num) (J1 s14) le_rfl ssin0
        h795 (by norm_num)
  rcases le_or_gt s 0.28 with s28 | s28
  · have : (0.1395 : ℝ) ≤ sin 0.14 := by num_bound
    exact row (R3 h795 (by linarith)) (by norm_num) (by norm_num) (J2 s28) (by norm_num)
      (this.trans (sin_low (by norm_num) s14.le (by linarith))) h795 (by norm_num)
  · have : (0.276 : ℝ) ≤ sin 0.28 := by num_bound
    exact row (R4 (h70 s28.le) (by linarith)) (by norm_num) (by norm_num) (J3 s398.le)
      (by norm_num) (this.trans (sin_low (by norm_num) s28.le (by linarith))) (h70 s28.le)
      (by norm_num)

/-- the edge at `X` is active -/
theorem HHPos.active : (2.25 + 0.25 * c + 0.45 * a) * (1 + X) ^ (1 / 3 : ℝ) < W H c + W M a := by
  by_contra hc
  have bX := lt_of_le_of_ne (not_lt.1 hc) P.not_switch.symm
  rcases lt_or_ge ((2.25 + 0.25 * b + 0.45 * a) * (1 + Y) ^ (1 / 3 : ℝ)) (W H b + W M a) with q | q
  · rcases lt_or_ge x 0.58 with x58 | x58
    · exact no_bare_small P x58 bX q
    · rcases lt_or_ge 0 y with y0 | y0
      · exact no_bare_pos P x58 y0 bX q
      · exact no_bare_neg P y0 bX q
  · exact no_both_bare P bX.le q

end

/-- exchanging the two `H` corners -/
theorem IsMinHHM.swap {a b c t X Y : ℝ} (m : IsMinHHM a b c t X Y) : IsMinHHM a c b t Y X := by
  have sw {a b c t X Y : ℝ} (A : Adm a b c t X Y) : Adm a c b t Y X := by
    refine ⟨⟨A.h₁, A.h₃, A.h₂, by linarith [A.sum]⟩, A.lo₁, A.lo₃, A.lo₂, ?_, ?_, ?_, ?_⟩
    · rw [contact_comm]; exact A.le₁
    · rw [contact_comm]; exact A.le₃
    · rw [contact_comm]; exact A.le₂
    · have := A.height
      unfold HeightGe at this ⊢
      rw [gramD_swap]
      exact ⟨this.1, by linarith [this.2]⟩
  refine ⟨sw m.adm, fun s₁ s₂ s₃ B => ?_⟩
  have := m.le s₁ s₃ s₂ (sw B)
  rwa [← score_swap M H H a b c t X Y, ← score_swap M H H a b c s₁ s₃ s₂] at this

/-- **Section 4.** -/
theorem hhmBothActive : HHMBothActive := by
  intro a b c t X Y m ht f2 f3
  have one {a b c t X Y : ℝ} (m : IsMinHHM a b c t X Y) (ht : t = contact (1 + b) (1 + c))
      (f2 : X < contact (1 + c) (1 + a)) (f3 : Y < contact (1 + a) (1 + b)) : Active a c X := by
    obtain ⟨h, z, x, y, Q⟩ := exists_cir m.adm
    have A := m.adm
    have t0 : 0.5 ≤ t := by
      rw [ht]
      exact (contactBounds b c A.h₂ (by linarith [A.sum, A.h₁, A.h₃]) A.h₃
        (by linarith [A.sum, A.h₁, A.h₂])).2.2.2.2.1
    exact HHPos.active ⟨m, Q, f2, f3, t0, (adm_lt A).1⟩
  exact ⟨one m ht f2 f3, one m.swap (by rw [contact_comm]; exact ht)
    (by rw [contact_comm]; exact f3) (by rw [contact_comm]; exact f2)⟩

end KeplerHand.Hex
