module

public import KeplerHand.Ch3B.Motion
public import KeplerHand.Ch3A.Pair

/-! Chapter 3, "Motion on either side of the right position", the case `t < v`: the first two
estimates by the steps of the text.

* `neg_sgn_le`: `s ≤ arctan (tan .398 / .63) < .589` by the cap on the planar complement.
* `cauchy_parallel`: `(W-2h²)² ≤ (1-h²)(2+2t-4h²)`, Cauchy's inequality for the components, parallel to
  the plane of the face, of the direction `u₁` and of the sum `u₂+u₃` of the endpoint directions.
* `dot_ge`: `t ≥ -.2062 + (.2062+v)²/1.2062`.
* `vt_le`: `(v-t)/W ≤ .228`, and `z_le`: `z = (v-t)/(2√(W(1+t))) < .13`. -/

@[expose] public section

open Real
namespace KeplerHand.Supported

/-- `arctan (tan .398 / .63) < .589` -/
theorem arctan_cap : arctan (tan 0.398 / 0.63) < 0.589 := by
  have p := pi_gt_three
  have c1 : 0 < cos 0.398 := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c2 : 0 < cos 0.589 := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h : sin 0.398 * cos 0.589 < 0.63 * (sin 0.589 * cos 0.398) := by
    have a1 : sin 0.398 < 0.3877 := by num_bound
    have a2 : cos 0.589 < 0.8316 := by num_bound
    have a3 : 0.5555 < sin 0.589 := by num_bound
    have a4 : 0.9218 < cos 0.398 := by num_bound
    have a5 : 0 < sin 0.398 := by num_bound
    calc sin 0.398 * cos 0.589 < 0.3877 * 0.8316 := by gcongr
      _ < 0.63 * (0.5555 * 0.9218) := by norm_num
      _ < _ := by gcongr
  rw [← arctan_tan (x := 0.589) (by linarith) (by linarith)]
  apply arctan_strictMono
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_div, div_lt_div_iff₀ (by positivity) c2]
  linarith

/-- The cap on the planar complement gives `|b| < .589` for `b ≤ 0`. -/
theorem neg_sgn_le {t X Y : ℝ} (ht : t < 1) (hX : X ≤ 0.63) (hY : Y ≤ 0.63)
    (hh : HeightGe 0.63 t X Y) : -sgnAng t X Y < 0.589 := by
  obtain ⟨h, x, y, w, h63, h1, hc, rfl, rfl, rfl⟩ :=
    circleExists 0.63 t X Y (by norm_num) (by norm_num) ht (by linarith) (by linarith) hh
  have h0 : 0 < h := by linarith
  rw [(circleFormulas h x y w h0 h1 hc).2.2.1]
  unfold circB
  have hx := abs_lt.1 hc.1
  rcases le_total 0 x with hx0 | hx0
  · have : 0 ≤ arctan (tan x / h) := arctan_nonneg.2
      (div_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two hx0 hx.2.le) h0.le)
    linarith
  · obtain ⟨s, rfl⟩ : ∃ s, x = -s := ⟨-x, by ring⟩
    have s0 : 0 ≤ s := by linarith
    have hs := (neg_partner h63 h1 s0 hc hX hY).2.2.1
    have p := pi_gt_three
    rw [tan_neg, neg_div, arctan_neg, neg_neg]
    refine lt_of_le_of_lt (arctan_mono ?_) arctan_cap
    have t0 : 0 ≤ tan s := tan_nonneg_of_nonneg_of_le_pi_div_two s0 (by linarith)
    have t1 : tan s ≤ tan 0.398 :=
      (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hs).le
    exact div_le_div₀ (t0.trans t1) t1 (by norm_num) h63

/-- Cauchy's inequality on the parallel components, with `W = X + Y`. The defect is
`(X-Y)²` times the square of the second vector plus the slack in the height. -/
theorem cauchy_parallel {h t X Y : ℝ} (ht : t < 1) (hB : 0 ≤ 2 + 2 * t - 4 * h ^ 2)
    (hh : HeightGe h t X Y) :
    (X + Y - 2 * h ^ 2) ^ 2 ≤ (1 - h ^ 2) * (2 + 2 * t - 4 * h ^ 2) := by
  have h2 := hh.2
  have e : (2 - 2 * t) * ((1 - h ^ 2) * (2 + 2 * t - 4 * h ^ 2) - (X + Y - 2 * h ^ 2) ^ 2)
      = (X - Y) ^ 2 * (2 + 2 * t - 4 * h ^ 2) + 4 * ((1 - h ^ 2) * gramD t X Y
        - 2 * h ^ 2 * ((1 - t) * (1 - X) * (1 - Y))) := by unfold gramD; ring
  have h3 : 0 ≤ (2 - 2 * t) * ((1 - h ^ 2) * (2 + 2 * t - 4 * h ^ 2) - (X + Y - 2 * h ^ 2) ^ 2) := by
    rw [e]; have := mul_nonneg (sq_nonneg (X - Y)) hB; linarith
  have := nonneg_of_mul_nonneg_right h3 (by linarith)
  linarith

/-- `t ≥ -.2062 + (.2062+v)²/1.2062` -/
theorem dot_ge {t X Y : ℝ} (ht : t < 1) (hl : -0.2062 ≤ t) (hh : HeightGe 0.63 t X Y) :
    -0.2062 + (0.2062 + (X + Y - 1)) ^ 2 / 1.2062 ≤ t := by
  have h := cauchy_parallel ht (by norm_num; linarith) hh
  have : (0.2062 + (X + Y - 1)) ^ 2 / 1.2062 ≤ t + 0.2062 := by
    rw [div_le_iff₀ (by norm_num)]
    norm_num at h ⊢; linarith
  linarith

/-- `(v-t)/W ≤ .228` -/
theorem vt_le {t X Y : ℝ} (ht : t < 1) (hl : -0.2062 ≤ t)
    (hh : HeightGe 0.63 t X Y) : X + Y - 1 - t ≤ 0.228 * (X + Y) := by
  have h := dot_ge ht hl hh
  obtain ⟨x, hx⟩ : ∃ x, x = 0.2062 + (X + Y - 1) := ⟨_, rfl⟩
  rw [← hx] at h
  have e : x ^ 2 / 1.2062 = 0.772 * x - 0.772 ^ 2 * 1.2062 / 4
      + (x - 0.772 * 1.2062 / 2) ^ 2 / 1.2062 := by ring
  have h2 : 0 ≤ (x - 0.772 * 1.2062 / 2) ^ 2 / 1.2062 := by positivity
  rw [e] at h
  linarith

/-- `z < .13` -/
theorem z_le {v t W : ℝ} (hW : 0 < W) (ht : v = W - 1) (h : v - t ≤ 0.228 * W) :
    (v - t) / (2 * √(W * (1 + t))) < 0.13 := by
  have h1 : 0.772 * W ≤ 1 + t := by linarith
  have h2 : 0 < 1 + t := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have : 0.878 * W ≤ √(W * (1 + t)) := by
    apply le_sqrt_of_sq_le
    nlinarith [mul_le_mul_of_nonneg_left h1 hW.le, sq_nonneg W]
  linarith

/-! The same for the two fixed contacts. -/
section
variable {a b c X Y t : ℝ}

theorem below_tlo (T : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) : -0.2062 ≤ t :=
  (T.height63 t X Y (abs_le.2 ⟨by linarith, by linarith [h.v1]⟩)
    (abs_le.2 ⟨by linarith [h.X0], by linarith [h.X1]⟩)
    (abs_le.2 ⟨by linarith [h.Y0], by linarith [h.Y1]⟩) hh).2.2.2.1

theorem below_s (_ : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (_ : -1 < t)
    (hh : HeightGe 0.63 t X Y) : -sgnAng t X Y < 0.589 :=
  neg_sgn_le (by linarith [h.v1]) h.X1 h.Y1 hh

theorem below_dot (T : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) : -0.2062 + (0.2062 + (X + Y - 1)) ^ 2 / 1.2062 ≤ t :=
  dot_ge (by linarith [h.v1]) (below_tlo T h h1 ht0 hh) hh

theorem below_vt (T : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) : (X + Y - 1) - t ≤ 0.228 * (X + Y) :=
  vt_le (by linarith [h.v1]) (below_tlo T h h1 ht0 hh) hh

theorem below_z (T : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) : ((X + Y - 1) - t) / (2 * √((X + Y) * (1 + t))) < 0.13 :=
  z_le h.W0 rfl (below_vt T h h1 ht0 hh)
end

end KeplerHand.Supported
