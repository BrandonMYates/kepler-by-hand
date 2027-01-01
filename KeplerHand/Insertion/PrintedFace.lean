module

public import KeplerHand.Insertion.Interior

/-! Section 7.2 of the paper, "The interior face": the displayed formulas and printed numbers that
the proof files state in another form or use only inside a proof. The proof itself is in `Motion.lean`,
`Range.lean`, `Displacement.lean`, `Gain.lean`, `Collect.lean` and does not use this file. The full
list, with the names in those files, is `coverage/Sec07-1-2.md`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ins.PrintedFace

/-! ### An angle restriction -/

/-- `B` as printed -/
theorem B_def (x : ℝ) : B x = arccos (0.63 / √0.6031 * √((1 - x) / (1 + x))) := rfl

/-- `2π - 4(1.174) > π/2` and `π - 2(1.174) > π/4` -/
theorem numbers : π / 2 < 2 * π - 4 * 1.174 ∧ π / 4 < π - 2 * 1.174 := by
  constructor <;> linarith [pi_gt]

/-- `Z = b_j + b_k ≤ B(X) + B(Y)` -/
theorem Z_le {t X Y : ℝ} (h : TriDots t X Y) (hh : HeightGe 0.63 t X Y) :
    ang t X Y = sgnAng X Y t + sgnAng Y t X ∧ ang t X Y ≤ B X + B Y := by
  have e := ang_eq_sgn t X Y
  refine ⟨e, ?_⟩
  linarith [(abs_le.1 (sgn_le_B h.rot (heightGe_rot hh))).2,
    (abs_le.1 (sgn_le_B h.rot.rot (heightGe_rot (heightGe_rot hh)))).2]

theorem B_le {x : ℝ} (h0 : -1 < x) (h : x ≤ 0.63) : B x < 1.174 :=
  (B_mono h0 h (by norm_num)).trans_lt B_63

/-- `B(X) > π/4` forces `X > 0` -/
theorem pos_of_B {x : ℝ} (h0 : -1 < x) (h : π / 4 < B x) : 0 < x := by
  by_contra hc; push Not at hc
  linarith [B_mono h0 hc (by norm_num), B_zero, pi_gt]

/-- The three faces at `T`, with incident dots `x₁ x₂ x₃` and bases `t₁ t₂ t₃`: all three angles
exceed `2π - 4(1.174) > π/2`, and `B(x) ≥ π - 2(1.174) > π/4` because each incident edge appears twice
in the sum `2π`. Hence the incident dots are positive. -/
theorem three_angles {x₁ x₂ x₃ t₁ t₂ t₃ : ℝ} (d₁ : TriDots t₁ x₂ x₃) (d₂ : TriDots t₂ x₃ x₁)
    (d₃ : TriDots t₃ x₁ x₂) (e₁ : HeightGe 0.63 t₁ x₂ x₃) (e₂ : HeightGe 0.63 t₂ x₃ x₁)
    (e₃ : HeightGe 0.63 t₃ x₁ x₂) (h₁ : x₁ ≤ 0.63) (h₂ : x₂ ≤ 0.63) (h₃ : x₃ ≤ 0.63)
    (hs : ang t₁ x₂ x₃ + ang t₂ x₃ x₁ + ang t₃ x₁ x₂ = 2 * π) :
    (2 * π - 4 * 1.174 < ang t₁ x₂ x₃ ∧ 2 * π - 4 * 1.174 < ang t₂ x₃ x₁ ∧
      2 * π - 4 * 1.174 < ang t₃ x₁ x₂) ∧
    (π - 2 * 1.174 ≤ B x₁ ∧ π - 2 * 1.174 ≤ B x₂ ∧ π - 2 * 1.174 ≤ B x₃) ∧
    0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ := by
  have z1 := (Z_le d₁ e₁).2
  have z2 := (Z_le d₂ e₂).2
  have z3 := (Z_le d₃ e₃).2
  have b1 := B_le d₃.lo₂ h₁
  have b2 := B_le d₁.lo₂ h₂
  have b3 := B_le d₁.lo₃ h₃
  have hn := numbers.2
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
    pos_of_B d₃.lo₂ (by linarith), pos_of_B d₁.lo₂ (by linarith), pos_of_B d₁.lo₃ (by linarith)⟩

/-- `t = XY + √((1-X²)(1-Y²)) cos Z ≤ .63² + .6031 cos(4(1.174)) < .39` -/
theorem t_display {t X Y : ℝ} (h : TriDots t X Y) (hX : 0 < X) (hX' : X ≤ 0.63) (hY : 0 < Y)
    (hY' : Y ≤ 0.63) (hZ : 2 * π - 4 * 1.174 ≤ ang t X Y) :
    t = X * Y + √((1 - X ^ 2) * (1 - Y ^ 2)) * cos (ang t X Y) ∧
    X * Y + √((1 - X ^ 2) * (1 - Y ^ 2)) * cos (ang t X Y) ≤ 0.63 ^ 2 + 0.6031 * cos (4 * 1.174) ∧
    0.63 ^ 2 + 0.6031 * cos (4 * 1.174) < 0.39 := by
  have x1 : 0 < 1 - X ^ 2 := by nlinarith
  have e : √((1 - X ^ 2) * (1 - Y ^ 2)) = √(1 - X ^ 2) * √(1 - Y ^ 2) := Real.sqrt_mul x1.le _
  have h1 : cos (ang t X Y) ≤ cos (4 * 1.174) := by
    rw [← cos_two_pi_sub (4 * 1.174)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_gt]) (angRange t X Y h).2.le hZ
  have h2 : cos (4 * 1.174) < -0.016 := by
    rw [← cos_two_pi_sub (4 * 1.174)]
    exact (cos_le_cos_of_nonneg_of_le_pi (y := 2 * π - 4 * 1.174) (x := 1.587) (by norm_num)
      (by linarith [pi_lt]) (by linarith [pi_gt])).trans_lt (by num_bound)
  have h3 := sin_mul_ge hX hX' hY hY'
  have h4 : X * Y ≤ 0.63 * 0.63 := by gcongr
  rw [e]
  refine ⟨(tt_of h).symm, ?_, by linarith⟩
  nlinarith

/-- `1.79³(1.39) < 8`, which gives `C > 0` on a base -/
theorem cube_number : (1.79 : ℝ) ^ 3 * 1.39 < 8 := by norm_num
theorem insC_pos {b c t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h0 : -1 < t) (ht : t < 0.39) :
    0 < insC b c t := by
  have c3 := cr_cube (x := 1 + t) (by linarith)
  have c0 : 0 < cr (1 + t) := cr_pos (by linarith)
  have : 1.79 * cr (1 + t) < 2 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [mul_pow, c3]; linarith [cube_number]
  have e : insC b c t = 2 + 0.46 * (b + c) - 1.79 * cr (1 + t) := rfl
  rw [e]; linarith

/-! ### Two contacts at fixed `Z` -/

/-- `K = W_j+W_k`, `M = W_i+K/2 = 1.26+.87a+.46y`, `δ = (W_j-W_k)/2 = .23(b-c)` -/
theorem K_M_delta (a b c : ℝ) :
    (0.26 + 0.87 * a) + ((1 + 0.46 * b) + (1 + 0.46 * c)) / 2 = 1.26 + 0.87 * a + 0.46 * ((b + c) / 2) ∧
    ((1 + 0.46 * b) - (1 + 0.46 * c)) / 2 = 0.23 * (b - c) := by
  constructor <;> ring

/-- the displayed score `R`, in terms of `M, W_i, K, δ` -/
theorem R_display (a b c t X Y : ℝ) {Wi K M δ y : ℝ} (hW : Wi = 0.26 + 0.87 * a)
    (hK : K = (1 + 0.46 * b) + (1 + 0.46 * c)) (hM : M = Wi + K / 2) (hy : y = (b + c) / 2)
    (hδ : δ = 0.23 * (b - c)) :
    insScoreIn a b c t X Y = M * ang t X Y - (Wi + K) * Astar + δ * (ang X Y t - ang Y t X)
      + 1.79 * (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y + 0.916 * a + 2.12 * y + 0.78 * (0.5 - t) := by
  subst hW hK hM hy hδ
  unfold insScoreIn insC insD sgnAng; ring

/-- `t < XY` and `F = √(1+2tXY-t²-X²-Y²) = √((1-X²)(1-Y²)) sin Z > 0` throughout the motion -/
theorem F_display {Y Z X : ℝ} (h : Mv Y Z X) : tt Y (cos Z) X < X * Y ∧
    √(1 + 2 * tt Y (cos Z) X * X * Y - tt Y (cos Z) X ^ 2 - X ^ 2 - Y ^ 2) =
      √((1 - X ^ 2) * (1 - Y ^ 2)) * sin Z ∧ 0 < √((1 - X ^ 2) * (1 - Y ^ 2)) * sin Z := by
  have hX := h.X0; have hX' := h.X1; have hY := h.Y0; have hY' := h.Y1
  have x1 : 0 < 1 - X ^ 2 := by nlinarith
  have y1 : 0 < 1 - Y ^ 2 := by nlinarith
  have s : 0 < sin Z := sin_pos_of_pos_of_lt_pi (by linarith [h.Z0, pi_gt]) h.Z1
  have p : 0 < √((1 - X ^ 2) * (1 - Y ^ 2)) := Real.sqrt_pos.2 (mul_pos x1 y1)
  refine ⟨h.lt_mul, ?_, mul_pos p s⟩
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos p s)]
  have e1 := Real.mul_self_sqrt (mul_pos x1 y1).le
  have e : √((1 - X ^ 2) * (1 - Y ^ 2)) = √(1 - X ^ 2) * √(1 - Y ^ 2) := Real.sqrt_mul x1.le _
  have e2 : tt Y (cos Z) X = X * Y + √((1 - X ^ 2) * (1 - Y ^ 2)) * cos Z := by rw [e]; rfl
  rw [e2]
  linear_combination (sin Z ^ 2 + cos Z ^ 2) * e1 + ((1 - X ^ 2) * (1 - Y ^ 2)) * sin_sq_add_cos_sq Z

/-- the plane height `h` of a face, by (2.1): `h²/(1-h²) = D/(2∏(1-t_i))` -/
noncomputable def hgt (t X Y : ℝ) : ℝ := √(gramD t X Y / (gramD t X Y + gramM2 t X Y))
theorem hgt_ratio {t X Y : ℝ} (h : TriDots t X Y) :
    hgt t X Y ^ 2 / (1 - hgt t X Y ^ 2) = gramD t X Y / gramM2 t X Y := by
  have hM : 0 < gramM2 t X Y := by
    unfold gramM2
    exact mul_pos two_pos (mul_pos (mul_pos (by linarith [h.hi₁]) (by linarith [h.hi₂]))
      (by linarith [h.hi₃]))
  have hD := h.pos
  unfold hgt
  rw [Real.sq_sqrt (by positivity)]
  have e : 1 - gramD t X Y / (gramD t X Y + gramM2 t X Y) = gramM2 t X Y / (gramD t X Y + gramM2 t X Y) := by
    rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; ring
  rw [e, div_div_div_cancel_right₀ (by positivity)]

/-- `(log(h²/(1-h²)))' = (1+Y-X-t)/((1-t)(1-X²)) > 0` -/
theorem height_display {Y Z X : ℝ} (h : Mv Y Z X) :
    HasDerivAt (fun X => Real.log (hgt (tt Y (cos Z) X) X Y ^ 2 / (1 - hgt (tt Y (cos Z) X) X Y ^ 2)))
      ((1 + Y - X - tt Y (cos Z) X) / ((1 - tt Y (cos Z) X) * (1 - X ^ 2))) X ∧
    0 < (1 + Y - X - tt Y (cos Z) X) / ((1 - tt Y (cos Z) X) * (1 - X ^ 2)) := by
  refine ⟨h.height_deriv.congr_of_eventuallyEq ?_, h.height_pos⟩
  have h1 : ∀ᶠ s in nhds X, 0 < s := lt_mem_nhds h.X0
  have h2 : ∀ᶠ s in nhds X, s < 1 := gt_mem_nhds (by linarith [h.X1])
  filter_upwards [h1, h2] with s s0 s1
  have T := (cosineRule s Y Z (abs_lt.2 ⟨by linarith, s1⟩)
    (abs_lt.2 ⟨by linarith [h.Y0], by linarith [h.Y1]⟩) (by linarith [h.Z0, pi_gt]) h.Z1).1
  have T : TriDots (tt Y (cos Z) s) s Y := T
  rw [hgt_ratio T]

/-- `|δ| < .06` and `1.79(1+t)^{1/3} > 1.65` -/
theorem delta_lt {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hs : a + b + c ≤ 0.26) :
    |0.23 * (b - c)| < 0.06 := abs_lt.2 ⟨by linarith, by linarith⟩
theorem lam_gt {t : ℝ} (h : -0.2062 ≤ t) : 1.65 < 1.79 * (1 + t) ^ (1 / 3 : ℝ) := by
  have : 0.922 ≤ cr (1 + t) := le_cr (by linarith) (by norm_num; linarith)
  unfold cr at this; linarith

/-- `b_i ≤ 1.174` for `t ≥ 0`, otherwise `b_i ≤ B(0) < .63` -/
theorem b_cap {t X Y : ℝ} (h : TriDots t X Y) (hh : HeightGe 0.63 t X Y) (h1 : t ≤ 0.63) :
    sgnAng t X Y ≤ 1.174 ∧ (t < 0 → sgnAng t X Y ≤ B 0) ∧ B 0 < 0.63 := by
  have hb := (abs_le.1 (sgn_le_B h hh)).2
  exact ⟨hb.trans (B_le h.lo₁ h1).le, fun h0 => hb.trans (B_mono h.lo₁ h0.le (by norm_num)), B_zero⟩

/-- `1.79 b_i/(3(1+t)^{2/3}) < .78` with the printed power -/
theorem coef_display {t X Y : ℝ} (h : TriDots t X Y) (hh : HeightGe 0.63 t X Y) (h0 : -0.2063 < t)
    (h1 : t ≤ 0.63) : 1.79 * sgnAng t X Y / (3 * (1 + t) ^ (2 / 3 : ℝ)) < 0.78 := by
  have e : (1 + t) ^ (2 / 3 : ℝ) = cr (1 + t) ^ 2 := by
    unfold cr; rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  rw [e]; exact coef_t h hh h0 h1

/-! ### A displacement estimate -/

section
variable {a b c t : ℝ}

/-- `v = X+Y-1`, `d = Y-X`, `q_* = d/(1-v)`, `F₀ = F(v)`, `L = Z - Z₀`, `Z₀ = Z(v)` -/
theorem v_q_display : Ch2.vv a b c = Ch2.ct c a + Ch2.ct a b - 1 ∧
    Ch2.qst a b c = (Ch2.ct a b - Ch2.ct c a) / (1 - Ch2.vv a b c) ∧
    Ldis a b c t = ang t (Ch2.ct c a) (Ch2.ct a b) - ang (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b) :=
  ⟨rfl, rfl, rfl⟩

/-- `|q_*| ≤ |q|`, `q = (b-c)/(2-2y)`, `|q| ≤ 1.15y`, `δ q_* ≥ .46(1-y) q_*²` -/
theorem q_display (h : Two a b c t) : |Ch2.qst a b c| ≤ |(b - c) / (2 - 2 * ((b + c) / 2))| ∧
    |(b - c) / (2 - 2 * ((b + c) / 2))| ≤ 1.15 * ((b + c) / 2) ∧
    0.46 * (1 - (b + c) / 2) * Ch2.qst a b c ^ 2 ≤ 0.23 * (b - c) * Ch2.qst a b c := by
  obtain ⟨-, -, -, -, -, -, q1, -, q3, -, -⟩ := Ch2B.refBounds a b c h.lifts
  have e : Ch2.qq b c = (b - c) / (2 - 2 * ((b + c) / 2)) := by unfold Ch2.qq; congr 1; ring
  rw [e] at q1 q3
  exact ⟨q1, q3, (Collect.ref_of h.a0 h.b0 h.c0 h.sum).dq⟩

/-- `max(a,y) ≤ a+y-3ay ≤ v ≤ a+y-2.2ay`, and `a²+y² ≤ (a+y-3ay)² ≤ v²` -/
theorem v_display (h : Two a b c t) :
    max a ((b + c) / 2) ≤ a + (b + c) / 2 - 3 * a * ((b + c) / 2) ∧
    a + (b + c) / 2 - 3 * a * ((b + c) / 2) ≤ Ch2.vv a b c ∧
    Ch2.vv a b c ≤ a + (b + c) / 2 - 2.2 * a * ((b + c) / 2) ∧
    a ^ 2 + ((b + c) / 2) ^ 2 ≤ (a + (b + c) / 2 - 3 * a * ((b + c) / 2)) ^ 2 ∧
    a ^ 2 + ((b + c) / 2) ^ 2 ≤ Ch2.vv a b c ^ 2 := by
  have r := Collect.ref_of h.a0 h.b0 h.c0 h.sum
  have a0 := h.a0; have b0 := h.b0; have c0 := h.c0; have s := h.sum
  have y0 : 0 ≤ (b + c) / 2 := by linarith
  have ay := mul_nonneg a0 y0
  refine ⟨max_le (by nlinarith) (by nlinarith), r.lo, r.hi, ?_, r.sq⟩
  nlinarith [mul_nonneg ay (by linarith : 0 ≤ 0.26 - a - (b + c) / 2)]

/-- `2XY - v > .49` -/
theorem mid_display (h : Two a b c t) :
    0.49 < 2 * (Ch2.ct c a * Ch2.ct a b) - Ch2.vv a b c := by
  have d2 := h.d_sq.2
  have : 2 * (Ch2.ct c a * Ch2.ct a b) - Ch2.vv a b c =
    (1 + Ch2.vv a b c ^ 2 - (Ch2.ct a b - Ch2.ct c a) ^ 2) / 2 := by unfold Ch2.vv; ring
  rw [this]; nlinarith [sq_nonneg (Ch2.vv a b c)]

/-- `|b_i| ≤ .589` for `L ≥ 0`, and `|b_i| ≤ |L| ≤ .56` for `L < 0` -/
theorem b_display (h : Two a b c t) :
    (0 ≤ Ldis a b c t → |sgnAng t (Ch2.ct c a) (Ch2.ct a b)| ≤ 0.589) ∧
    (Ldis a b c t < 0 → |sgnAng t (Ch2.ct c a) (Ch2.ct a b)| ≤ |Ldis a b c t| ∧ |Ldis a b c t| ≤ 0.56) := by
  rcases le_total (Ch2.vv a b c) t with ht | ht
  · obtain ⟨s1, s2⟩ := h.sgn_pos ht
    have k := h.sgn_le_L ht
    have l := h.L_lo
    refine ⟨fun h0 => ?_, fun _ => ?_⟩
    · rw [abs_of_nonneg s1]; linarith
    · rw [abs_of_nonneg s1, abs_of_nonpos s2]; exact ⟨k, by linarith⟩
  · obtain ⟨s1, s2⟩ := h.sgn_neg ht
    refine ⟨fun _ => ?_, fun h0 => absurd s2 (not_le.2 h0)⟩
    rw [abs_of_nonpos s1]; linarith [cap_589 h.tri h.height h.X_bd.2 h.Y_bd.2]

/-- `1.79/(1+v)^{2/3} > 1.534` -/
theorem weight_display (h : Two a b c t) : 1.534 < 1.79 / (1 + Ch2.vv a b c) ^ (2 / 3 : ℝ) := by
  have v0 := h.v_bd.1
  have e : (1 + Ch2.vv a b c) ^ (2 / 3 : ℝ) = cr (1 + Ch2.vv a b c) ^ 2 := by
    unfold cr; rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  rw [e, lt_div_iff₀ (pow_pos (cr_pos (by linarith)) 2)]
  exact h.weight_ge

/-- `1.534(.578)C/2` with `C = .120`, `.1446` is at least `Q = .044`, `.064` -/
theorem gain_numbers : (0.044 : ℝ) ≤ 1.534 * 0.578 * 0.120 / 2 ∧ (0.064 : ℝ) ≤ 1.534 * 0.578 * 0.1446 / 2 := by
  norm_num

/-- (I2) as printed -/
theorem I2_display (h : Two a b c t) {M v q F₀ L σ Q : ℝ} (hM : M = 1.26 + 0.87 * a + 0.46 * ((b + c) / 2))
    (hv : v = Ch2.vv a b c) (hq : q = Ch2.qst a b c) (hF : F₀ = F0 a b c) (hL : L = Ldis a b c t)
    (hσ : σ = M - 1.79 * (1 + v) ^ (1 / 3 : ℝ) - 0.23 * (b - c) * q + 0.78 * F₀)
    (hQ : Q = if 0 ≤ L then 0.044 else 0.064) :
    insScoreIn a b c v (Ch2.ct c a) (Ch2.ct a b) + σ * L + Q * L ^ 2 + 0.78 * (v - t - F₀ * L) ≤
      insScoreIn a b c t (Ch2.ct c a) (Ch2.ct a b) := by
  subst hσ hQ hL hF hq hv hM
  exact (i2 a b c t h).2.2
end

/-! ### Collecting terms -/

section
variable {a b c v q : ℝ}

/-- `f(v) = ρv - .1964v² + .103v³ ≤ .471405v - .169v²` with `ρ = √2/3` -/
theorem f_le (v0 : 0 ≤ v) (v1 : v ≤ 0.26) :
    √2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3 ≤ 0.471405 * v - 0.169 * v ^ 2 := by
  have h2 : √2 / 3 ≤ 0.471405 := by
    have : √2 ≤ 1.414215 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have k1 := mul_le_mul_of_nonneg_right h2 v0
  have k2 := mul_nonneg (sq_nonneg v) (sub_nonneg.2 v1)
  nlinarith

/-- the lower bound for `R₀` before collecting: constant `.39+.26(π-2A)-(3A-π)`, then
`(.916+.87(π-2A))a + (2.12-.46(3A-π))y` and the correction `-.471405Mv+.169Mv²-.78v` -/
theorem before_collecting {Z e J : ℝ} (h : Collect.Ref a b c v q)
    (hZ : π - Astar - Z ≤ √2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3 + 0.16 * q ^ 2)
    (he : e = J * q) (hJ : 0.9428 ≤ J) :
    (0.39 + 0.26 * (π - 2 * Astar) - (3 * Astar - π))
      + (0.916 + 0.87 * (π - 2 * Astar)) * a + (2.12 - 0.46 * (3 * Astar - π)) * ((b + c) / 2)
      + (-0.471405 * Collect.Mm a b c * v + 0.169 * Collect.Mm a b c * v ^ 2 - 0.78 * v)
      - 0.16 * Collect.Mm a b c * q ^ 2 + 0.9428 * (0.23 * (b - c)) * q ≤ Collect.R0 a b c v Z e := by
  have dq : 0 ≤ 0.23 * (b - c) * q := by
    refine le_trans (mul_nonneg ?_ (sq_nonneg q)) h.dq
    linarith [h.b0, h.c0, h.sum, h.a0]
  have hde : 0.9428 * (0.23 * (b - c)) * q ≤ 0.23 * (b - c) * e := by
    rw [he]; nlinarith [mul_le_mul_of_nonneg_right hJ dq]
  have hM : 0 ≤ Collect.Mm a b c := by
    have := h.a0; have := h.b0; have := h.c0
    unfold Collect.Mm; positivity
  have hMZ := mul_le_mul_of_nonneg_left (hZ.trans (add_le_add_left (f_le h.v0 h.v2) _)) hM
  unfold Collect.R0
  have e1 : Collect.Mm a b c * (π - Astar) - (0.26 + 0.87 * a + (2 + 0.46 * (b + c))) * Astar
      + 0.916 * a + 2.12 * ((b + c) / 2) + 0.78 * 0.5 = (0.39 + 0.26 * (π - 2 * Astar) - (3 * Astar - π))
      + (0.916 + 0.87 * (π - 2 * Astar)) * a + (2.12 - 0.46 * (3 * Astar - π)) * ((b + c) / 2) := by
    unfold Collect.Mm; ring
  linarith

/-- the constant is at least `.01542`; the coefficients of `a`, `y` after `v ≤ a+y` are at least
`.132`, `.492` -/
theorem collect_numbers : 0.01542 ≤ 0.39 + 0.26 * (π - 2 * Astar) - (3 * Astar - π) ∧
    0.132 ≤ 0.916 + 0.87 * (π - 2 * Astar) - 0.471405 * 1.26 - 0.78 ∧
    0.492 ≤ 2.12 - 0.46 * (3 * Astar - π) - 0.471405 * 1.26 - 0.78 := by
  have := Astar_lt; have := pi_gt
  refine ⟨by linarith, by linarith, by linarith⟩

/-- the coefficients of `a²`, `y²` and the (positive) mixed coefficient, with `v ≤ a+y-2.2ay` on the
terms with constant coefficient, `v ≤ a+y` elsewhere and `v² ≥ a²+y²` -/
theorem mixed_numbers : (-0.198 : ℝ) ≤ -0.471405 * 0.87 + 0.169 * 1.26 ∧
    (-0.004 : ℝ) ≤ -0.471405 * 0.46 + 0.169 * 1.26 ∧
    (0 : ℝ) < 2.2 * (0.471405 * 1.26 + 0.78) - 0.471405 * (0.87 + 0.46) := by norm_num

/-- `.7071-.48v-.36q² ≤ F₀ ≤ .70711-.3535v` and `1+.308v ≤ (1+v)^{1/3} ≤ 1+v/3`, with
`F₀ = (1-v)√((1+v)/2)√(1-q²)` and `√(1-q²) ≥ 1-.504q²` -/
theorem F0_cbrt_display (h0 : 0 ≤ v) (h1 : v ≤ 0.26) (hq : q ^ 2 ≤ 0.0225) :
    (0.7071 - 0.48 * v - 0.36 * q ^ 2 ≤ (1 - v) * √((1 + v) / 2) * √(1 - q ^ 2) ∧
      (1 - v) * √((1 + v) / 2) * √(1 - q ^ 2) ≤ 0.70711 - 0.3535 * v) ∧
    (1 + 0.308 * v ≤ (1 + v) ^ (1 / 3 : ℝ) ∧ (1 + v) ^ (1 / 3 : ℝ) ≤ 1 + v / 3) ∧
    1 - 0.504 * q ^ 2 ≤ √(1 - q ^ 2) :=
  ⟨⟨(Collect.F0_lo h0 h1 hq).1, Collect.F0_hi h0 h1⟩, ⟨Collect.cbrt_lo h0 h1, Collect.cbrt_hi h0⟩,
    Collect.skew_lo hq⟩

/-- `.16(1.487)+.78(.36)(.572)-(.9428-.572)(.46)(.87) < .252`; `M ≤ 1.487`, `1-y ≥ .87` -/
theorem cost_number :
    (0.16 : ℝ) * 1.487 + 0.78 * 0.36 * 0.572 - (0.9428 - 0.572) * 0.46 * 0.87 < 0.252 := by norm_num
theorem M_le (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hs : a + b + c ≤ 0.26) :
    1.26 + 0.87 * a + 0.46 * ((b + c) / 2) ≤ 1.487 ∧ (b + c) / 2 ≤ 0.13 ∧ 0.87 ≤ 1 - (b + c) / 2 :=
  ⟨by linarith, by linarith, by linarith⟩

/-- `(1-X)(1-Y) ≤ (1-v)²/4` and `(1-v)² ≤ 1-1.74a` -/
theorem square_display {X Y : ℝ} (h : Collect.Ref a b c v q) (hv : v = X + Y - 1) :
    (1 - X) * (1 - Y) ≤ (1 - v) ^ 2 / 4 ∧ (1 - v) ^ 2 ≤ 1 - 1.74 * a := by
  refine ⟨Collect.prod_le hv, ?_⟩
  nlinarith [h.v2, h.max₁, h.v0, mul_nonneg h.v0 (sub_nonneg.2 h.v2)]

variable {X Y t F L u : ℝ}

/-- for `L ≥ 0` the last two terms of (I2) are at least `(-.107+.169a)L²` -/
theorem last_two_up (h : Collect.Ref a b c v q) (hv : v = X + Y - 1) (hF : F = Collect.F0 v q)
    (hr : v - t - F * L = -((1 - X) * (1 - Y) * (1 - cos L)) + F * (sin L - L))
    (hL : 0 ≤ L) (hL' : L ≤ 0.572) :
    (-0.107 + 0.169 * a) * L ^ 2 ≤ 0.044 * L ^ 2 + 0.78 * (v - t - F * L) := by
  have v0 := h.v0; have v2 := h.v2; have a0 := h.a0
  have F1 : F ≤ 0.70711 := by rw [hF]; linarith [Collect.F0_hi (q := q) v0 v2]
  have F2 : 0 ≤ F := by rw [hF]; linarith [(Collect.F0_lo v0 v2 h.q2).2]
  obtain ⟨-, q1⟩ := square_display h hv
  have a1 : a ≤ 0.26 := h.max₁.trans v2
  have cc : 0 ≤ 1 - cos L := by linarith [cos_le_one L]
  have p1 : (1 - X) * (1 - Y) * (1 - cos L) ≤ (1 - 1.74 * a) / 8 * L ^ 2 := by
    have e1 : 1 - cos L ≤ L ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := L)]
    calc _ ≤ (1 - 1.74 * a) / 4 * (1 - cos L) :=
          mul_le_mul_of_nonneg_right ((Collect.prod_le hv).trans (by linarith)) cc
      _ ≤ (1 - 1.74 * a) / 4 * (L ^ 2 / 2) := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ = _ := by ring
  have p2 : -(0.0675 * L ^ 2) ≤ F * (sin L - L) := by
    have e2 : L - sin L ≤ 0.572 / 6 * L ^ 2 := by
      nlinarith [sin_ge_sub_cube hL, mul_nonneg (sq_nonneg L) (sub_nonneg.2 hL')]
    have e3 : F * (L - sin L) ≤ 0.70711 * (0.572 / 6 * L ^ 2) :=
      mul_le_mul F1 e2 (by linarith [sin_le hL]) (by norm_num)
    nlinarith [sq_nonneg L]
  rw [hr]; nlinarith [sq_nonneg L, mul_nonneg a0 (sq_nonneg L)]

/-- `.132-.198(.26)-.102L+.169L² > .065` by completing the square, and `.44-.512(.572) > .065` -/
theorem square_numbers (L : ℝ) : 0.065 < 0.132 - 0.198 * 0.26 - 0.102 * L + 0.169 * L ^ 2 ∧
    (0.065 : ℝ) < 0.44 - 0.512 * 0.572 := by
  refine ⟨?_, by norm_num⟩
  nlinarith [sq_nonneg (L - 0.051 / 0.169)]

/-- the last minimum at `L = 0` and at `L = .26+1.2v` for `v = 0, .26` -/
theorem ends_up : (0 : ℝ) < 0.01542 + 0.0215 * 0.26 - 0.107 * 0.26 ^ 2 ∧
    (0 : ℝ) < 0.01542 + 0.065 * 0.26 + 0.0215 * 0.572 - 0.107 * 0.572 ^ 2 ∧
    (0.26 : ℝ) + 1.2 * 0.26 = 0.572 := by norm_num

/-- `F₀(u - sin u) ≥ .578(1/6-.56²/120)u³` -/
theorem cubic_display (hF : 0.578 ≤ F) (hu : 0 ≤ u) (hu' : u ≤ 0.56) :
    0.578 * (1 / 6 - 0.56 ^ 2 / 120) * u ^ 3 ≤ F * (u - sin u) := by
  have e2 : (1 / 6 - 0.56 ^ 2 / 120) * u ^ 3 ≤ u - sin u := by
    have k : u ^ 5 ≤ 0.56 ^ 2 * u ^ 3 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hu' 2) (pow_nonneg hu 3)
      nlinarith
    nlinarith [sin_le_sub_cube_add_pow_five hu]
  have := pow_nonneg hu 3
  have := mul_le_mul hF e2 (by positivity) (by linarith)
  linarith

/-- the quadratic loss less the cubic gain is below `.0011` -/
theorem loss_number (hu : 0 ≤ u) : 0.0335 * u ^ 2 - 0.073 * u ^ 3 < 0.0011 := by
  nlinarith [mul_nonneg hu (sq_nonneg (u - 0.306)), sq_nonneg (u - 0.306)]

/-- the lower bound for `L ≥ 0`: `.01542+.065v+.0215L-.107L² > 0` -/
theorem final_up (h : Collect.Ref a b c v q) (hv : v = X + Y - 1) (hF : F = Collect.F0 v q)
    (hr : v - t - F * L = -((1 - X) * (1 - Y) * (1 - cos L)) + F * (sin L - L))
    (hL : 0 ≤ L) (hL' : L ≤ 0.26 + 1.2 * v) :
    0.01542 + 0.065 * v + 0.0215 * L - 0.107 * L ^ 2 ≤
      0.01542 + 0.132 * a - 0.198 * a ^ 2 + 0.44 * ((b + c) / 2)
      + (0.0215 - 0.102 * a - 0.512 * ((b + c) / 2)) * L + 0.044 * L ^ 2 + 0.78 * (v - t - F * L) ∧
    0 < 0.01542 + 0.065 * v + 0.0215 * L - 0.107 * L ^ 2 := by
  have v1 := h.v1; have v2 := h.v2
  have a0 := h.a0; have a1 : a ≤ 0.26 := h.max₁.trans v2
  have y0 : 0 ≤ (b + c) / 2 := by linarith [h.b0, h.c0]
  have L1 : L ≤ 0.572 := by linarith
  refine ⟨?_, Collect.min_up h.v0 v2 hL hL'⟩
  have l2 := last_two_up h hv hF hr hL L1
  generalize (b + c) / 2 = y at *
  have ca : 0.065 ≤ 0.132 - 0.198 * a - 0.102 * L + 0.169 * L ^ 2 := by
    linarith [(square_numbers L).1]
  have k1 := mul_le_mul_of_nonneg_left ca a0
  have k2 : 0.065 * y ≤ (0.44 - 0.512 * L) * y := mul_le_mul_of_nonneg_right (by linarith) y0
  nlinarith

/-- the lower bound for `L = -u ≤ 0`: `.01542-.0216u-.0335u²+.073u³ > 0` -/
theorem final_down (h : Collect.Ref a b c v q) (hv : v = X + Y - 1) (hF : F = Collect.F0 v q)
    (hr : v - t - F * (-u) = -((1 - X) * (1 - Y) * (1 - cos (-u))) + F * (sin (-u) - (-u)))
    (hu : 0 ≤ u) (hu' : u ≤ 0.56) :
    0.01542 - 0.0216 * u - 0.0335 * u ^ 2 + 0.073 * u ^ 3 ≤
      0.01542 + 0.080 * a + 0.44 * ((b + c) / 2)
      - (0.0216 + 0.044 * a + 0.46 * ((b + c) / 2)) * u + 0.064 * u ^ 2 + 0.78 * (v - t - F * (-u)) ∧
    0 < 0.01542 - 0.0216 * u - 0.0335 * u ^ 2 + 0.073 * u ^ 3 := by
  have v0 := h.v0; have v2 := h.v2; have a0 := h.a0
  have F2 : 0.578 ≤ F := by rw [hF]; exact (Collect.F0_lo v0 v2 h.q2).2
  have y0 : 0 ≤ (b + c) / 2 := by linarith [h.b0, h.c0]
  refine ⟨?_, Collect.min_down hu hu'⟩
  generalize (b + c) / 2 = y at *
  rw [hr, cos_neg, sin_neg]
  have cc : 0 ≤ 1 - cos u := by linarith [cos_le_one u]
  have p1 : (1 - X) * (1 - Y) * (1 - cos u) ≤ u ^ 2 / 8 := by
    have e1 : 1 - cos u ≤ u ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := u)]
    calc _ ≤ 1 / 4 * (1 - cos u) :=
          mul_le_mul_of_nonneg_right ((Collect.prod_le hv).trans (by nlinarith)) cc
      _ ≤ 1 / 4 * (u ^ 2 / 2) := mul_le_mul_of_nonneg_left e1 (by norm_num)
      _ = _ := by ring
  have p2 := cubic_display F2 hu hu'
  have k1 : 0 ≤ (0.080 - 0.044 * u) * a := mul_nonneg (by linarith) a0
  have k2 : 0 ≤ (0.44 - 0.46 * u) * y := mul_nonneg (by linarith) y0
  have := pow_nonneg hu 3
  nlinarith
end

/-- **The interior estimate with the printed lower bounds** for the score at two contacts. The bounds
for `R₀ + σL` are `Collect.up_ge` and `Collect.down_ge`. -/
theorem R_lower {a b c t : ℝ} (h : Two a b c t) :
    (0 ≤ Ldis a b c t → 0.01542 + 0.065 * Ch2.vv a b c + 0.0215 * Ldis a b c t - 0.107 * Ldis a b c t ^ 2
      ≤ insScoreIn a b c t (Ch2.ct c a) (Ch2.ct a b)) ∧
    (Ldis a b c t < 0 → 0.01542 - 0.0216 * (-Ldis a b c t) - 0.0335 * (-Ldis a b c t) ^ 2
      + 0.073 * (-Ldis a b c t) ^ 3 ≤ insScoreIn a b c t (Ch2.ct c a) (Ch2.ct a b)) := by
  obtain ⟨l0, l1, i2⟩ := i2 a b c t h
  have r := Collect.ref_of h.a0 h.b0 h.c0 h.sum
  have hT := h.tri
  have hv : Ch2.vv a b c = Ch2.ct c a + Ch2.ct a b - 1 := rfl
  have hq15 : |(Ch2.ct a b - Ch2.ct c a) / (1 - (Ch2.ct c a + Ch2.ct a b - 1))| ≤ 0.15 :=
    r.skew.trans (by linarith [r.sum, r.a0])
  obtain ⟨T0, g0, z0, J, J0, -, eJ⟩ := Ch2B.refAngles sgnArctan hT.lo₂ hT.hi₂ hT.lo₃ hT.hi₃
    (hv ▸ r.v0) (by linarith [r.v2]) hq15
  rw [← hv] at T0 g0 z0 eJ
  have eq : (Ch2.ct a b - Ch2.ct c a) / (1 - Ch2.vv a b c) = Ch2.qst a b c := rfl
  rw [eq] at z0 eJ
  have hX := hT.lo₂; have hX' := hT.hi₂; have hY := hT.lo₃; have hY' := hT.hi₃
  have sX := sqrt_pos.2 (by nlinarith : 0 < 1 - Ch2.ct c a ^ 2)
  have sY := sqrt_pos.2 (by nlinarith : 0 < 1 - Ch2.ct a b ^ 2)
  have key : ∀ s, TriDots s (Ch2.ct c a) (Ch2.ct a b) → s = Ch2.ct c a * Ch2.ct a b +
      √(1 - Ch2.ct c a ^ 2) * √(1 - Ch2.ct a b ^ 2) * cos (ang s (Ch2.ct c a) (Ch2.ct a b)) := by
    intro s hs
    rw [cosAng _ _ _ hs]; field_simp; ring
  have hF : F0 a b c = √(1 - Ch2.ct c a ^ 2) * √(1 - Ch2.ct a b ^ 2) *
      sin (ang (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b)) := by
    rw [sinAng _ _ _ T0]; unfold F0; field_simp
  have hr := Collect.cosine_rule (t := t) (L := Ldis a b c t) hv (key _ T0) (by
    have := key t hT
    rw [show ang t (Ch2.ct c a) (Ch2.ct a b) = ang (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b)
      + Ldis a b c t by unfold Ldis; ring] at this
    exact this) hF
  have hZ : π - Astar - ang (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b) ≤ √2 / 3 * Ch2.vv a b c
      - 0.1964 * Ch2.vv a b c ^ 2 + 0.103 * Ch2.vv a b c ^ 3 + 0.16 * Ch2.qst a b c ^ 2 := by linarith
  have e0 : insScoreIn a b c (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b) = Collect.R0 a b c (Ch2.vv a b c)
      (ang (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b))
      (ang (Ch2.ct c a) (Ch2.ct a b) (Ch2.vv a b c) - ang (Ch2.ct a b) (Ch2.vv a b c) (Ch2.ct c a)) := by
    unfold insScoreIn Collect.R0 Collect.Mm insD
    rw [g0]; unfold sgnAng at g0; linear_combination (2 + 0.46 * (b + c)) * g0
  have e1 : sig a b c = Collect.sig a b c (Ch2.vv a b c) (Ch2.qst a b c) := by
    unfold sig Collect.sig Mi Collect.Mm; rw [F0_eq r]
  rw [e0, e1] at i2
  constructor
  · intro hl
    rw [ite_eq_left hl] at i2
    have g := Collect.up_ge r hZ eJ J0 hl (by linarith [r.v2])
    have p := (final_up (t := t) r hv (F0_eq r) hr hl l1).1
    linarith
  · intro hl
    rw [ite_eq_right (not_le.2 hl)] at i2
    have e : Ldis a b c t = -(-Ldis a b c t) := (neg_neg _).symm
    have g := Collect.down_ge r hZ eJ J0 (u := -Ldis a b c t) (by linarith)
    have p := (final_down (t := t) (u := -Ldis a b c t) r hv (F0_eq r) (by rw [neg_neg]; exact hr)
      (by linarith) (by linarith)).1
    rw [neg_neg] at g p
    rw [neg_sq] at p ⊢
    linarith

end KeplerHand.Ins.PrintedFace
