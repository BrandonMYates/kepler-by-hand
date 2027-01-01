module

public import KeplerHand.HexHHM.S3MainB

/-! Chapter 8, Section 3, third part: "First derivatives" for `z ≥ .45`, and the assembly. -/

@[expose] public section

open Real Filter Topology
namespace KeplerHand.HexHHM

/-! ### `V_1'` from below -/

theorem arctan_ge {t : ℝ} (ht : 0 ≤ t) : 3 * t / (3 + t ^ 2) ≤ arctan t := by
  have hm : MonotoneOn (fun t : ℝ => arctan t - 3 * t / (3 + t ^ 2)) (Set.Ici 0) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => arctan t - 3 * t / (3 + t ^ 2))
        (1 / (1 + x ^ 2) - (3 * (3 + x ^ 2) - 3 * x * (2 * x)) / (3 + x ^ 2) ^ 2) x := by
      intro x
      have h3 : (3 + x ^ 2) ≠ 0 := by positivity
      have e1 : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
      have e2 : HasDerivAt (fun t : ℝ => 3 + t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 3
      exact (hasDerivAt_arctan x).sub (e1.div e2 h3)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]
      have : 1 / (1 + x ^ 2) - (3 * (3 + x ^ 2) - 3 * x * (2 * x)) / (3 + x ^ 2) ^ 2
          = 4 * x ^ 4 / ((1 + x ^ 2) * (3 + x ^ 2) ^ 2) := by field_simp; ring
      rw [this]; positivity
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp at this; linarith

/-- `sin x cos x β ≥ sin² x cos² x/h` -/
theorem circB_low {h x : ℝ} (h63 : 0.63 ≤ h) (hx : 0 ≤ x) (hx' : x < π / 2) :
    sin x ^ 2 * cos x ^ 2 / h ≤ sin x * cos x * circB h x := by
  have h0 : 0 < h := by linarith
  have c0 : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx'⟩
  have s0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  have a := arctan_ge (t := tan x / h) (div_nonneg (by rw [tan_eq_sin_div_cos]; positivity) h0.le)
  have sc := sin_sq_add_cos_sq x
  have b : sin x * cos x / h ≤ 3 * (tan x / h) / (3 + (tan x / h) ^ 2) := by
    rw [tan_eq_sin_div_cos]
    have e : 3 * (sin x / cos x / h) / (3 + (sin x / cos x / h) ^ 2)
        = sin x * cos x / h * (3 * h ^ 2 / (3 * h ^ 2 * cos x ^ 2 + sin x ^ 2)) := by
      field_simp
    rw [e]
    have d : 0 < 3 * h ^ 2 * cos x ^ 2 + sin x ^ 2 := by positivity
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [one_le_div d]
    have e2 : cos x ^ 2 = 1 - sin x ^ 2 := by linarith
    rw [e2]
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ 3 * h ^ 2 - 1) (sq_nonneg (sin x))]
  have := mul_le_mul_of_nonneg_left (b.trans a) (mul_nonneg s0 c0.le)
  unfold circB
  refine le_trans (le_of_eq ?_) this
  ring

theorem Y1_neg (m h x : ℝ) : Y1 m h (-x) = Y1 m h x := by
  unfold Y1; rw [circS_neg, circB_neg, mul_neg, mul_neg, sin_neg]; ring

/-- the constant `G = 2.25·2^{1/3} h^{-1/3}` -/
noncomputable def GG (h : ℝ) : ℝ := 2.25 * 2 ^ (1 / 3 : ℝ) * h ^ (-(1 / 3) : ℝ)

theorem Y1_third_low {h x : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (hx : 0 ≤ x) (hx' : x < π / 2) :
    GG h - 5.56 * ((1 - h ^ 2) * sin x ^ 4) ≤ 2.25 * Y1 (1 / 3) h x := by
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have S0 := circS_pos h0 h1 x
  have sc := sin_sq_add_cos_sq x
  obtain ⟨P0, P3, -⟩ := root_bounds (by linarith : 0 < 2 * circS h x)
  obtain ⟨g0, g3, -⟩ := root_bounds (by norm_num : (0 : ℝ) < 2)
  have u0 : 0 < h ^ (-(1 / 3) : ℝ) := by positivity
  have u3 : (h ^ (-(1 / 3) : ℝ)) ^ 3 = 1 / h := by
    rw [← rpow_natCast, ← rpow_mul h0.le, show (-(1 / 3) : ℝ) * (3 : ℕ) = -1 by norm_num,
      rpow_neg_one, one_div]
  have bl := circB_low h63 hx hx'
  unfold GG Y1
  rw [sin_two_mul]
  set P := (2 * circS h x) ^ (1 / 3 : ℝ) with hP
  set g := (2 : ℝ) ^ (1 / 3 : ℝ) with hg
  set u := h ^ (-(1 / 3) : ℝ) with hu
  set S := circS h x with hS
  set B := circB h x with hB
  set σ := sin x ^ 2 with hσ
  have σ0 : 0 ≤ σ := sq_nonneg _
  have c2 : cos x ^ 2 = 1 - σ := by linarith
  have σ1 : 0 ≤ 1 - σ := c2 ▸ sq_nonneg _
  set d := 2 / 3 * ((1 - h ^ 2) * σ / h ^ 2) with hd
  have d0 : 0 ≤ d := by positivity
  have Se : S = h ^ 2 * (1 + 3 / 2 * d) := by
    rw [hS, hd]; unfold circS; field_simp; ring
  -- `W = (2S)^{1/3} h/S`
  set W := P / S * h with hW
  have W0 : 0 < W := by positivity
  have k1 : g * u ≤ W * (1 + d) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    have e1 : (g * u) ^ 3 = 2 / h := by rw [mul_pow, g3, u3]; ring
    have e2 : (W * (1 + d)) ^ 3 = 2 / h * ((1 + d) ^ 3 / (1 + 3 / 2 * d) ^ 2) := by
      have : (W * (1 + d)) ^ 3 = P ^ 3 / S ^ 3 * h ^ 3 * (1 + d) ^ 3 := by rw [hW]; ring
      rw [this, P3, Se]; field_simp
    rw [e1, e2]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [one_le_div (by positivity)]
    nlinarith [pow_nonneg d0 3, sq_nonneg d]
  have k2 : W * (1 + d * (1 - σ)) ≤
      P / S * (1 / 3 * ((1 - h ^ 2) * (2 * sin x * cos x)) * B + h) := by
    have : h * (1 + d * (1 - σ)) ≤ 1 / 3 * ((1 - h ^ 2) * (2 * sin x * cos x)) * B + h := by
      have e : h * (d * (1 - σ)) = 2 / 3 * (1 - h ^ 2) * (σ * cos x ^ 2 / h) := by
        rw [c2, hd]; field_simp
      have := mul_le_mul_of_nonneg_left bl (by positivity : 0 ≤ 2 / 3 * (1 - h ^ 2))
      nlinarith
    calc W * (1 + d * (1 - σ)) = P / S * (h * (1 + d * (1 - σ))) := by rw [hW]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have k3 : g * u * (1 - d * σ) ≤ W * (1 + d * (1 - σ)) := by
    rcases le_total 0 (1 - d * σ) with c | c
    · refine (mul_le_mul_of_nonneg_right k1 c).trans ?_
      nlinarith [mul_nonneg W0.le (mul_nonneg (sq_nonneg d) σ0)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) c).trans (by positivity)
  -- the constant `5.56`
  have k4 : 1.5 * (g * u) ≤ 5.56 * h ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [mul_pow, mul_pow, g3, u3]
    have h7 : 0.63 ^ 7 ≤ h ^ 7 := pow_le_pow_left₀ (by norm_num) h63 7
    rw [show 1.5 ^ 3 * (2 * (1 / h)) = 6.75 / h by ring, div_le_iff₀ h0]
    norm_num at h7 ⊢; nlinarith
  have k5 : 2.25 * (g * u * (d * σ)) ≤ 5.56 * ((1 - h ^ 2) * sin x ^ 4) := by
    have e : 2.25 * (g * u * (d * σ)) = 1.5 * (g * u) * ((1 - h ^ 2) * σ ^ 2 / h ^ 2) := by
      rw [hd]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right k4 (by positivity)).trans (le_of_eq ?_)
    rw [hσ]; field_simp
  nlinarith [k2, k3, k5]

/-- the lower bound of `V_1'` -/
theorem dV_low {h x lam : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (hx : |x| < π / 2) (hl : 2.25 ≤ lam) :
    GG h + (1 - h ^ 2) * Lw x ≤ dmaj lam (1 / 3) (-0.589) h x := by
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have key : ∀ {y : ℝ}, 0 ≤ y → y < π / 2 →
      GG h - 5.56 * ((1 - h ^ 2) * sin y ^ 4) ≤ lam * Y1 (1 / 3) h y := by
    intro y hy hy'
    refine (Y1_third_low h63 h1 hy hy').trans (mul_le_mul_of_nonneg_right hl ?_)
    unfold Y1
    have := circS_pos h0 h1 y
    have b : 0 ≤ circB h y := hy.trans (circB_ge h0 h1 hy hy')
    have s : 0 ≤ sin (2 * y) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    positivity
  have : GG h - 5.56 * ((1 - h ^ 2) * sin x ^ 4) ≤ lam * Y1 (1 / 3) h x := by
    rcases le_total 0 x with c | c
    · exact key c (abs_lt.1 hx).2
    · have := key (y := -x) (by linarith) (by linarith [(abs_lt.1 hx).1])
      rwa [Y1_neg, sin_neg, Even.neg_pow (by decide)] at this
  unfold dmaj Lw; linarith

/-! ### `L` -/

theorem hasDerivAt_Lw (w : ℝ) :
    HasDerivAt Lw (2.356 * cos (2 * w) - 22.24 * (sin w ^ 3 * cos w)) w := by
  have a : HasDerivAt (fun w : ℝ => sin (2 * w)) (cos (2 * w) * 2) w :=
    ((hasDerivAt_id w).const_mul 2).sin.congr_deriv (by simp)
  have b := ((hasDerivAt_sin w).pow 4)
  refine ((a.const_mul 1.178).sub (b.const_mul 5.56)).congr_deriv ?_
  push_cast; ring

/-- `0 < L' < 4.2` on `|w| ≤ .43` -/
theorem Lw_deriv {w : ℝ} (hw : |w| ≤ 0.43) :
    0 < 2.356 * cos (2 * w) - 22.24 * (sin w ^ 3 * cos w) ∧
      2.356 * cos (2 * w) - 22.24 * (sin w ^ 3 * cos w) < 4.2 := by
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have p3 := pi_gt_three
  have s1 : sin w ≤ 0.4169 := (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) w2).trans
    (by num_bound)
  have s2 : -0.4169 ≤ sin w := by
    have := (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
      (by linarith : -w ≤ 0.43)).trans (by num_bound : sin 0.43 ≤ 0.4169)
    rw [sin_neg] at this; linarith
  have c0 : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sc := sin_sq_add_cos_sq w
  have c1 : cos w ≤ 1 - sin w ^ 2 / 2 := by nlinarith [sq_nonneg (sin w ^ 2)]
  have e : cos (2 * w) = 1 - 2 * sin w ^ 2 := by rw [cos_two_mul]; linarith
  rw [e]
  set s := sin w
  have ss : s ^ 2 ≤ 0.4169 ^ 2 := by nlinarith
  rcases le_total 0 s with c | c
  · have a1 : s ^ 3 ≤ 0.4169 ^ 3 := pow_le_pow_left₀ c s1 3
    have a2 : s ^ 3 * cos w ≤ s ^ 3 * (1 - s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left c1 (by positivity)
    have a3 : s ^ 3 * (1 - s ^ 2 / 2) ≤ 0.4169 ^ 3 * (1 - 0.4169 ^ 2 / 2) := by
      have : 0 ≤ (0.4169 - s) * (1 - (0.4169 ^ 2)*2) := mul_nonneg (by linarith) (by norm_num)
      have q : s ^ 5 = s ^ 3 * s ^ 2 := by ring
      nlinarith [mul_nonneg (by linarith : 0 ≤ 0.4169 ^ 3 - s ^ 3)
        (by nlinarith : 0 ≤ 1 - s ^ 2 / 2 - 0.4169 ^ 3), pow_nonneg c 3,
        mul_nonneg (pow_nonneg c 3) (by linarith : 0 ≤ 0.4169 ^ 2 - s ^ 2),
        mul_nonneg (mul_nonneg (by linarith : 0 ≤ 0.4169 - s) c) c,
        mul_nonneg (by linarith : 0 ≤ 0.4169 - s) c]
    have a4 : 0 ≤ s ^ 3 * cos w := by positivity
    constructor
    · norm_num at a3 ss; linarith
    · nlinarith [sq_nonneg s]
  · have a1 : 0 ≤ -s ^ 3 := by have := pow_nonneg (neg_nonneg.2 c) 3; nlinarith
    have a2 : (-s) ^ 3 ≤ 0.4169 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have a3 : 0 ≤ -s ^ 3 * cos w := mul_nonneg a1 c0.le
    have a4 : -s ^ 3 * cos w ≤ -s ^ 3 * 1 := mul_le_mul_of_nonneg_left (cos_le_one w) a1
    constructor
    · norm_num at ss; nlinarith
    · norm_num at a2; nlinarith [sq_nonneg s]

theorem Lw_diff {v w : ℝ} (hv : -0.43 ≤ v) (hvw : v ≤ w) (hw : w ≤ 0.43) :
    Lw v ≤ Lw w ∧ Lw w ≤ Lw v + 4.2 * (w - v) := by
  have I : ∀ x ∈ interior (Set.Icc v w), |x| ≤ 0.43 := fun x hx => by
    rw [interior_Icc] at hx; exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have C : ContinuousOn Lw (Set.Icc v w) := fun x _ => (hasDerivAt_Lw x).continuousAt.continuousWithinAt
  have D : DifferentiableOn ℝ Lw (interior (Set.Icc v w)) :=
    fun x _ => (hasDerivAt_Lw x).differentiableAt.differentiableWithinAt
  constructor
  · exact monotoneOn_of_deriv_nonneg (convex_Icc v w) C D
      (fun x hx => by rw [(hasDerivAt_Lw x).deriv]; exact (Lw_deriv (I x hx)).1.le)
      (Set.left_mem_Icc.2 hvw) (Set.right_mem_Icc.2 hvw) hvw
  · have := (convex_Icc v w).image_sub_le_mul_sub_of_deriv_le C D
      (fun x hx => by rw [(hasDerivAt_Lw x).deriv]; exact (Lw_deriv (I x hx)).2.le)
      v (Set.left_mem_Icc.2 hvw) w (Set.right_mem_Icc.2 hvw) hvw
    linarith

/-! ### `U'` from above -/

/-- `A = U_1'` -/
noncomputable def AA (h w : ℝ) : ℝ := dmaj 2.66 (1 / 4) 0.325 h w

theorem AA_zero {h : ℝ} (h0 : 0 < h) :
    AA h 0 = 2.66 * 2 ^ (1 / 4 : ℝ) * h ^ (-(1 / 2) : ℝ) := by
  have e : circS h 0 = h ^ 2 := by unfold circS; simp
  have e2 : (2 * h ^ 2) ^ (1 / 4 : ℝ) = 2 ^ (1 / 4 : ℝ) * h ^ (1 / 2 : ℝ) := by
    rw [mul_rpow (by norm_num) (by positivity), ← rpow_natCast h 2, ← rpow_mul h0.le]; norm_num
  have e3 : h ^ (1 / 2 : ℝ) = h ^ (-(1 / 2) : ℝ) * h := by
    nth_rewrite 3 [← rpow_one h]; rw [← rpow_add h0]; norm_num
  unfold AA dmaj Y1
  rw [e, e2, e3]; simp only [mul_zero, sin_zero, zero_mul, zero_add, sub_zero]
  field_simp

theorem BB_eq {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : (1 - h ^ 2) * BB h = AA h 0 - GG h := by
  have : 1 - h ^ 2 ≠ 0 := by nlinarith
  rw [AA_zero h0]; unfold BB GG; field_simp

section
variable {h z x y : ℝ}

theorem Caps.cos_pos' (H : Caps h z x y) {w : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z) : 0 < cos w :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hwz.trans_lt H.lt_half⟩

/-- integrating (R5): `U_1'(w) ≤ U_1'(0) - p (k sin² w + .65 sin 2w)` for `0 ≤ w ≤ z` -/
theorem AA_le (H : Caps h z x y) {w : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z) :
    AA h w ≤ AA h 0 - (1 - h ^ 2) * (kk h * sin w ^ 2 + 0.65 * sin (2 * w)) := by
  set D : ℝ → ℝ := fun v => AA h v + (1 - h ^ 2) * (kk h * sin v ^ 2 + 0.65 * sin (2 * v)) with hD
  have hd : ∀ v, 0 ≤ v → v ≤ z → HasDerivAt D (-cmaj 2.66 (1 / 4) 0.325 h v
      + (1 - h ^ 2) * (kk h * sin (2 * v) + 1.30 * cos (2 * v))) v := by
    intro v h2 h3
    have a : HasDerivAt (fun w : ℝ => sin (2 * w)) (cos (2 * v) * 2) v :=
      ((hasDerivAt_id v).const_mul 2).sin.congr_deriv (by simp)
    have b := ((hasDerivAt_sin v).pow 2)
    refine ((hasDeriv_dmaj H.h0 H.h1 (H.cos_pos' h2 h3) 2.66 (1 / 4) 0.325).add
      (((b.const_mul (kk h)).add (a.const_mul 0.65)).const_mul (1 - h ^ 2))).congr_deriv ?_
    rw [sin_two_mul v]; push_cast; ring
  have := antitoneOn_of_deriv_nonpos (convex_Icc 0 z) (f := D)
    (fun v hv => (hd v hv.1 hv.2).continuousAt.continuousWithinAt)
    (fun v hv => by
      rw [interior_Icc] at hv
      exact (hd v hv.1.le hv.2.le).differentiableAt.differentiableWithinAt)
    (fun v hv => by
      rw [interior_Icc] at hv
      rw [(hd v hv.1.le hv.2.le).deriv]; linarith [H.R5_active' hv.1.le hv.2.le])
    (Set.left_mem_Icc.2 (hw.trans hwz)) (⟨hw, hwz⟩ : w ∈ Set.Icc 0 z) hw
  simp only [hD, sin_zero, mul_zero] at this
  norm_num at this; linarith

/-- `U_1'` decreases on `[0, z]` -/
theorem AA_anti (H : Caps h z x y) {w : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z) : AA h z ≤ AA h w := by
  have hd : ∀ v, 0 ≤ v → v ≤ z → HasDerivAt (AA h) (-cmaj 2.66 (1 / 4) 0.325 h v) v :=
    fun v h2 h3 => hasDeriv_dmaj H.h0 H.h1 (H.cos_pos' h2 h3) 2.66 (1 / 4) 0.325
  exact antitoneOn_of_deriv_nonpos (convex_Icc 0 z)
    (fun v hv => (hd v hv.1 hv.2).continuousAt.continuousWithinAt)
    (fun v hv => by
      rw [interior_Icc] at hv
      exact (hd v hv.1.le hv.2.le).differentiableAt.differentiableWithinAt)
    (fun v hv => by
      rw [interior_Icc] at hv
      rw [(hd v hv.1.le hv.2.le).deriv]
      have a := H.R5_active' hv.1.le hv.2.le
      have b := H.R5_second' hv.1.le hv.2.le
      have := mul_nonneg H.p_pos.le (by linarith : 0 ≤ kk h * sin (2 * v) + 1.30 * cos (2 * v))
      linarith)
    (⟨hw, hwz⟩ : w ∈ Set.Icc 0 z) (Set.right_mem_Icc.2 (hw.trans hwz)) hwz

/-- on the bare branch `U'` drops below `U_1'` by the dot term `K p sin 2z β/(4S)` -/
theorem dU_bare (H : Caps h z x y) (hz : 0 ≤ z) {K : ℝ} (hK0 : 2.92 ≤ K)
    (hK : K ≤ 2.66 * (1 + circT h z) ^ (1 / 4 : ℝ)) :
    dmaj K 0 0.325 h z ≤ AA h z - 2.92 / (4 * 0.815) * ((1 - h ^ 2) * sin (2 * z) * z) := by
  have S0 := H.S_pos
  have b := circB_ge H.h0 H.h1 hz H.lt_half
  have s : 0 ≤ (1 - h ^ 2) * sin (2 * z) := mul_nonneg H.p_pos.le
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [H.lt_half]))
  rw [show 1 + circT h z = 2 * circS h z by rw [circT_eq]; ring] at hK
  unfold AA dmaj Y1
  rw [rpow_zero]
  set P := (2 * circS h z) ^ (1 / 4 : ℝ)
  have a1 : K * (1 / circS h z * h) ≤ 2.66 * P * (1 / circS h z * h) :=
    mul_le_mul_of_nonneg_right hK (by have := H.h0; positivity)
  have a2 : 2.92 / (4 * 0.815) * ((1 - h ^ 2) * sin (2 * z) * z) ≤
      2.66 * P / (4 * circS h z) * ((1 - h ^ 2) * sin (2 * z) * circB h z) := by
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left b s) (mul_nonneg s hz) ?_
    · exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith [H.S_le])
    · exact div_nonneg (by linarith) (by positivity)
  have e : 2.66 * (P / circS h z * (1 / 4 * ((1 - h ^ 2) * sin (2 * z)) * circB h z + h)) =
      2.66 * P * (1 / circS h z * h)
       + 2.66 * P / (4 * circS h z) * ((1 - h ^ 2) * sin (2 * z) * circB h z) := by
    field_simp; ring
  rw [e]
  have e' : K * (1 / circS h z * (0 * ((1 - h ^ 2) * sin (2 * z)) * circB h z + h)) =
     K * (1 / circS h z * h) := by ring
  rw [e']; linarith

theorem Caps.qq_le (H : Caps h z x y) (hp : 0.315 ≤ 1 - h ^ 2) : qq h ≤ 0.88 := by
  refine (monotone_arcsin (sqrt_le_sqrt (?_ : 0.185 / (1 - h ^ 2) ≤ 0.5874))).trans
    (by num_bound : arcsin √0.5874 ≤ 0.88)
  rw [div_le_iff₀ H.p_pos]; linarith

/-- (R7) compares the derivatives as long as `z ≤ φ - .03` -/
theorem deriv_low (h7 : R7) (H : Caps h z x y) (hp : 0.315 ≤ 1 - h ^ 2) {w : ℝ} (hw : 0.45 ≤ w)
    (hwz : w ≤ z) (hφ : w ≤ π / 2 - qq h - 0.03) :
    AA h w < GG h + (1 - h ^ 2) * Lw (qq h - w) := by
  have a := mul_pos H.p_pos (h7 h w H.h63 H.h1 hp hw hφ)
  have b := AA_le H (by linarith) hwz
  have c := BB_eq H.h0 H.h1
  linarith

/-- `z > φ - .03` forces a dot above `.592` -/
theorem high_dot (H : Caps h z x y) (hz : π / 2 - qq h - 0.03 ≤ z) (h0 : 0 ≤ π / 2 - qq h - 0.03) :
    0.592 ≤ circT h z := by
  have c := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [H.lt_half, pi_pos]) hz
  rw [show π / 2 - qq h - 0.03 = π / 2 - (qq h + 0.03) by ring, cos_pi_div_two_sub, sin_add] at c
  have c0 := (cos_pos_of_abs H.comp.1).le
  have s0 := H.sin_qq_pos
  have k0 := H.cos_qq_pos
  have sc := sin_sq_add_cos_sq (qq h)
  have e1 : sin 0.03 ≤ 0.03 := sin_le (by norm_num)
  have c1 : cos z ≤ sin (qq h) + 0.03 * cos (qq h) := by
    nlinarith [mul_le_mul_of_nonneg_left (cos_le_one 0.03) s0.le,
      mul_le_mul_of_nonneg_left e1 k0.le]
  have c2 := pow_le_pow_left₀ c0 c1 2
  have c3 : cos z ^ 2 ≤ sin (qq h) ^ 2 + 0.0309 := by
    nlinarith [sq_nonneg (sin (qq h) - cos (qq h)), sq_nonneg (sin (qq h))]
  have c4 := mul_le_mul_of_nonneg_left c3 H.p_pos.le
  have r := H.sin_qq_sq
  rw [eq_div_iff H.p_pos.ne'] at r
  unfold circT; nlinarith [H.p_le]

/-- first derivatives: `V` active, `x < .43`, `z ≥ .45` -/
theorem deriv_contra (h7 : R7) (H : Caps h z x y) {lam s K : ℝ} (hl : 2.25 ≤ lam)
    (hT : circT h x ≤ 0.37) (hz : 0.45 ≤ z) (hx : x < 0.43) (hK0 : 2.92 ≤ K)
    (hU : s = AA h z ∨ s = dmaj K 0 0.325 h z ∧ K ≤ 2.66 * (1 + circT h z) ^ (1 / 4 : ℝ))
    (hb : π / 2 - qq h - 0.03 < z → s = dmaj K 0 0.325 h z ∧
      K ≤ 2.66 * (1 + circT h z) ^ (1 / 4 : ℝ))
    (heq : dmaj lam (1 / 3) (-0.589) h x = s) : False := by
  have hp := H.rot.active_p hT
  have q1 := H.qq_le hp
  have q2 := H.qq_gt
  have φ := (le_abs_self z).trans H.abs_le_phi
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hx1 : qq h - z ≤ x := by linarith [H.pair_ge]
  have v1 := dV_low H.h63 H.h1 H.comp.2.1 hl
  have L1 := (Lw_diff (by linarith : -0.43 ≤ qq h - z) hx1 hx.le).1
  have L2 := mul_le_mul_of_nonneg_left L1 H.p_pos.le
  have s2 : 0 ≤ (1 - h ^ 2) * sin (2 * z) := mul_nonneg H.p_pos.le
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [H.lt_half]))
  rcases le_or_gt z (π / 2 - qq h - 0.03) with c | c
  · have a := deriv_low h7 H hp hz le_rfl c
    have : s ≤ AA h z := by
      rcases hU with h | ⟨h, h'⟩
      · exact h.le
      · have := dU_bare H (by linarith) hK0 h'
        have := mul_nonneg s2 (by linarith : 0 ≤ z)
        rw [h]; linarith
    linarith
  · obtain ⟨hb', hK⟩ := hb c
    have d := dU_bare H (by linarith) hK0 hK
    have a := deriv_low h7 H hp (by linarith) c.le le_rfl
    have a' := AA_anti H (by linarith : 0 ≤ π / 2 - qq h - 0.03) c.le
    have L3 := (Lw_diff (by linarith : -0.43 ≤ qq h - z)
      (by linarith : qq h - z ≤ qq h - (π / 2 - qq h - 0.03)) (by linarith)).2
    have L4 := mul_le_mul_of_nonneg_left (L3.trans (by linarith :
      _ ≤ Lw (qq h - z) + 0.126)) H.p_pos.le
    have sn : 0.7 ≤ sin (2 * z) := by
      have c1 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith)
        (by linarith : 1.32 ≤ 2 * z)
      have c2 : cos 1.32 ≤ 0.25 := by num_bound
      have c3 := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
        (by linarith : 2 * z ≤ π - 1.17)
      rw [cos_pi_sub] at c3
      have c4 : cos 1.17 ≤ 0.4 := by num_bound
      have c5 : cos (2 * z) ^ 2 ≤ 0.4 ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have c6 : 0 ≤ sin (2 * z) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      nlinarith [sin_sq_add_cos_sq (2 * z)]
    have m : (1 - h ^ 2) * 0.462 ≤ (1 - h ^ 2) * sin (2 * z) * z := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) H.p_pos.le
    have := H.p_pos
    linarith

end
end KeplerHand.HexHHM
