module

public import KeplerHand.Circle

/-! Curvature of the angular factor `(2S)^m β` on a circle (Chapter 2, Section 3):
proofs of `BranchCurv` and `CubeCurv`. -/

@[expose] public section

open Filter Topology Real
namespace KeplerHand

theorem hasDerivAt_circS (h x : ℝ) :
    HasDerivAt (circS h) ((1 - h ^ 2) * sin (2 * x)) x := by
  have := (((hasDerivAt_sin x).pow 2).const_mul (1 - h ^ 2)).const_add (h ^ 2)
  refine this.congr_deriv ?_
  rw [sin_two_mul]; push_cast; ring

theorem hasDerivAt_circB {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) :
    HasDerivAt (circB h) (h / circS h x) x := by
  have := (((hasDerivAt_tan c.ne').div_const h).arctan)
  refine this.congr_deriv ?_
  have S := circS_pos h0 h1 x
  rw [circS_eq] at *
  rw [tan_eq_sin_div_cos]
  field_simp

/-- first derivative of `(2S)^m β` -/
noncomputable def Y1 (m h x : ℝ) : ℝ :=
  (2 * circS h x) ^ m / circS h x * (m * ((1 - h ^ 2) * sin (2 * x)) * circB h x + h)

theorem hasDerivAt_pow_circS {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (m x : ℝ) :
    HasDerivAt (fun x => (2 * circS h x) ^ m)
      ((2 * circS h x) ^ m / circS h x * (m * ((1 - h ^ 2) * sin (2 * x)))) x := by
  have S := circS_pos h0 h1 x
  have := ((hasDerivAt_circS h x).const_mul 2).rpow_const (p := m) (Or.inl (by positivity))
  refine this.congr_deriv ?_
  rw [rpow_sub_one (by positivity)]; field_simp

theorem hasDerivAt_Y {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) (m : ℝ) :
    HasDerivAt (fun x => (2 * circS h x) ^ m * circB h x) (Y1 m h x) x := by
  refine ((hasDerivAt_pow_circS h0 h1 m x).mul (hasDerivAt_circB h0 h1 c)).congr_deriv ?_
  unfold Y1; ring

theorem hasDerivAt_sin2 (x : ℝ) : HasDerivAt (fun x => sin (2 * x)) (2 * cos (2 * x)) x := by
  have := (hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  refine this.congr_deriv ?_
  simp; ring

theorem hasDerivAt_cos2 (x : ℝ) : HasDerivAt (fun x => cos (2 * x)) (-2 * sin (2 * x)) x := by
  have := (hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  refine this.congr_deriv ?_
  simp; ring

theorem hasDerivAt_Y1 {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) (m : ℝ) :
    HasDerivAt (Y1 m h) (-curvJ m h x) x := by
  have S := circS_pos h0 h1 x
  have a := (hasDerivAt_pow_circS h0 h1 m x).div (hasDerivAt_circS h x) S.ne'
  have b := ((((hasDerivAt_sin2 x).const_mul (1 - h ^ 2)).const_mul m).mul
    (hasDerivAt_circB h0 h1 c)).add_const h
  refine (a.mul b).congr_deriv ?_
  unfold curvJ
  simp only [Pi.mul_apply, Pi.div_apply]
  field_simp
  ring

theorem eventually_cos_pos {x : ℝ} (H : |x| < π / 2) : ∀ᶠ y in 𝓝 x, 0 < cos y := by
  have : ∀ᶠ y in 𝓝 x, |y| < π / 2 := (isOpen_lt continuous_abs continuous_const).mem_nhds H
  exact this.mono fun y => cos_pos_of_abs

theorem branchCurv : BranchCurv := by
  intro F E h x lam r m e e₀ h0 h1 hx eq le
  have T (y : ℝ) : 1 + circT h y = 2 * circS h y := by rw [circT_eq]; ring
  have p (y : ℝ) : (2 * circS h y) ^ (0 : ℝ) = 1 := rpow_zero _
  refine ⟨fun y => lam * ((2 * circS h y) ^ m * circB h y) +
      r * ((2 * circS h y) ^ (0 : ℝ) * circB h y) + e₀ - e * (2 * circS h y - 1),
    fun y => lam * Y1 m h y + r * Y1 0 h y - e * (2 * ((1 - h ^ 2) * sin (2 * y))),
    lam * -curvJ m h x + r * -curvJ 0 h x - e * (2 * ((1 - h ^ 2) * (2 * cos (2 * x)))),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [p]; rw [eq, T, circT_eq]; ring
  · filter_upwards [le] with y hy
    refine hy.trans (le_of_eq ?_)
    simp only [p]; rw [T, circT_eq]; ring
  · filter_upwards [eventually_cos_pos hx] with y c
    exact ((((hasDerivAt_Y h0 h1 c m).const_mul lam).add
      ((hasDerivAt_Y h0 h1 c 0).const_mul r)).add_const e₀).sub
      ((((hasDerivAt_circS h y).const_mul 2).sub_const 1).const_mul e)
  · have c := cos_pos_of_abs hx
    exact (((hasDerivAt_Y1 h0 h1 c m).const_mul lam).add
      ((hasDerivAt_Y1 h0 h1 c 0).const_mul r)).sub
      ((((hasDerivAt_sin2 x).const_mul (1 - h ^ 2)).const_mul 2).const_mul e)
  · apply le_of_eq; ring

theorem circS_neg (h x : ℝ) : circS h (-x) = circS h x := by unfold circS; rw [sin_neg]; ring
theorem circB_neg (h x : ℝ) : circB h (-x) = -circB h x := by
  unfold circB; rw [tan_neg, neg_div, arctan_neg]
theorem curvJ_neg (m h x : ℝ) : curvJ m h (-x) = -curvJ m h x := by
  unfold curvJ
  rw [circS_neg, circB_neg, mul_neg, sin_neg, cos_neg]; ring

theorem curvJ_zero (m h : ℝ) : curvJ m h 0 = 0 := by
  have := curvJ_neg m h 0
  rw [neg_zero] at this; linarith

theorem circB_ge {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (x0 : 0 ≤ x) (x1 : x < π / 2) :
    x ≤ circB h x := by
  have t : 0 ≤ tan x := tan_nonneg_of_nonneg_of_le_pi_div_two x0 x1.le
  have : tan x ≤ tan x / h := by rw [le_div_iff₀ h0]; nlinarith
  calc x = arctan (tan x) := (arctan_tan (by linarith [pi_pos]) x1).symm
    _ ≤ _ := arctan_strictMono.monotone this

theorem hasDerivAt_curvJ_third {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) :
    HasDerivAt (curvJ (1/3) h) ((2 * circS h x) ^ (1/3 : ℝ) / circS h x ^ 3 * (1/3) *
      ((1 - h ^ 2) * sin (2 * x)) *
      ((4 * h ^ 2 - ((1 - h ^ 2) * sin (2 * x)) ^ 2 / 9) * circB h x
        - h * ((1 - h ^ 2) * sin (2 * x)))) x := by
  have S := circS_pos h0 h1 x
  have dS := hasDerivAt_circS h x
  have d1 := (hasDerivAt_sin2 x).const_mul (1 - h ^ 2)
  have d2 := ((hasDerivAt_cos2 x).const_mul (2 * (1 - h ^ 2)))
  have a := (hasDerivAt_pow_circS h0 h1 (1/3) x).div (dS.pow 2) (pow_ne_zero 2 S.ne')
  have b := (d1.const_mul ((1 - 2 * (1/3)) * h)).sub
    ((((dS.mul d2).sub ((d1.pow 2).const_mul (1 - 1/3))).const_mul (1/3)).mul
      (hasDerivAt_circB h0 h1 c))
  refine (a.mul b).congr_deriv ?_
  have e1 : (1 - h ^ 2) * cos (2 * x) = 1 + h ^ 2 - 2 * circS h x := by
    unfold circS; rw [cos_two_mul, cos_sq']; ring
  have e2 : ((1 - h ^ 2) * sin (2 * x)) ^ 2 = 4 * (circS h x - h ^ 2) * (1 - circS h x) := by
    have := sin_sq_add_cos_sq (2 * x)
    linear_combination (1 - h ^ 2) ^ 2 * this -
      ((1 - h ^ 2) * cos (2 * x) + (1 + h ^ 2 - 2 * circS h x)) * e1
  have e1' : cos (2 * x) = (1 + h ^ 2 - 2 * circS h x) / (1 - h ^ 2) := by
    rw [eq_div_iff (by nlinarith)]; linarith
  simp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.pow_apply]
  set p := 1 - h ^ 2 with hp
  have p0 : 0 < p := by rw [hp]; nlinarith
  set s := sin (2 * x)
  rw [e1']
  set Q := (2 * circS h x) ^ (1/3 : ℝ)
  set β := circB h x
  set Z := circS h x
  have e3 : (p * s) ^ 2 = 4 * (Z - h ^ 2) * (1 - Z) := e2
  norm_num only [Nat.cast_ofNat, pow_one, Pi.pow_apply]
  field_simp
  linear_combination (-81 * Q * p * s * β) * e3

theorem curvJ_third_strictMono {h : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) :
    StrictMonoOn (curvJ (1/3) h) (Set.Ico 0 (π / 2)) := by
  have h0 : 0 < h := by linarith
  have cp {x : ℝ} (hx : x ∈ Set.Ico 0 (π / 2)) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _)
    (fun x hx => (hasDerivAt_curvJ_third h0 h1 (cp hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_curvJ_third h0 h1
      (cp (interior_subset hx))).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ico] at hx
  have S := circS_pos h0 h1 x
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have s0 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have s1 : sin (2 * x) ≤ 1 := sin_le_one _
  have s2 : sin (2 * x) < 2 * x := sin_lt (by linarith [hx.1])
  have b := circB_ge h0 h1 hx.1.le hx.2
  refine mul_pos (by positivity) ?_
  set p := 1 - h ^ 2 with hp
  have pl : p ≤ 0.6031 := by rw [hp]; nlinarith
  have q1 : (p * sin (2 * x)) ^ 2 ≤ p ^ 2 := by
    rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 (sin_sq_le_one (2 * x)))]
  have q2 : 2 * p < 4 * h ^ 2 - (p * sin (2 * x)) ^ 2 / 9 := by nlinarith
  have x0 : 0 < x := hx.1
  have : 2 * p * x < (4 * h ^ 2 - (p * sin (2 * x)) ^ 2 / 9) * circB h x :=
    calc 2 * p * x < (4 * h ^ 2 - (p * sin (2 * x)) ^ 2 / 9) * x := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by linarith)
  have : h * (p * sin (2 * x)) ≤ p * sin (2 * x) := by nlinarith [mul_pos p0 s0]
  nlinarith

theorem mul_arctan_mono {T a b : ℝ} (T0 : 0 ≤ T) (a0 : 0 < a) (ab : a ≤ b) :
    a * arctan (T / a) ≤ b * arctan (T / b) := by
  have d (x : ℝ) (x0 : 0 < x) : HasDerivAt (fun x => x * arctan (T / x))
      (arctan (T / x) - (T / x) / (1 + (T / x) ^ 2)) x := by
    have := (hasDerivAt_id x).mul (((hasDerivAt_const x T).div (hasDerivAt_id x) x0.ne').arctan)
    refine this.congr_deriv ?_
    simp only [id]
    simp
    field_simp
    ring
  have key (t : ℝ) (t0 : 0 ≤ t) : t / (1 + t ^ 2) ≤ arctan t := by
    have h1 : sin (2 * arctan t) ≤ 2 * arctan t := by
      have := arctan_nonneg.2 t0
      exact sin_le (by linarith)
    have : sin (2 * arctan t) = 2 * (t / (1 + t ^ 2)) := by
      rw [sin_two_mul, sin_arctan, cos_arctan]
      have : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
      rw [mul_assoc, div_mul_div_comm, this, mul_one]
    linarith
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (fun x hx => (d x (lt_of_lt_of_le a0 hx)).continuousAt.continuousWithinAt)
    (fun x hx => (d x (lt_of_lt_of_le a0 (interior_subset hx))).hasDerivWithinAt)
    (fun x hx => ?_) (Set.self_mem_Ici) ab ab
  have : 0 < x := lt_of_lt_of_le a0 (interior_subset hx)
  have := key (T / x) (by positivity)
  linarith

theorem curvJ_third_nonneg {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 ≤ x) (x1 : x < π / 2) :
    0 ≤ curvJ (1/3) h x := by
  rcases x0.eq_or_lt with rfl | x0
  · rw [curvJ_zero]
  · have := curvJ_third_strictMono hh h1 ⟨le_rfl, by linarith⟩ ⟨x0.le, x1⟩ x0
    rw [curvJ_zero] at this; exact this.le

/-- `J_{1/3}/(h (1-h²))` decreases with `h`, for every angle. -/
theorem curvJ_third_div_anti {h h' x : ℝ} (hh : 0.63 ≤ h) (hle : h ≤ h') (h1' : h' < 1)
    (x0 : 0 ≤ x) (x1 : x < π / 2) :
    curvJ (1/3) h' x / (h' * (1 - h' ^ 2)) ≤ curvJ (1/3) h x / (h * (1 - h ^ 2)) := by
  have h0 : 0 < h := by linarith
  have h1 : h < 1 := by linarith
  have h0' : 0 < h' := by linarith
  have c : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], x1⟩
  have t : 0 ≤ tan x := tan_nonneg_of_nonneg_of_le_pi_div_two x0 x1.le
  let b := 2 * sin x ^ 2 * (1 + 2 * sin x ^ 2) / 3
  let a := 2 * cos x ^ 2 * (3 - 2 * sin x ^ 2) / 3
  have s2 : sin x ^ 2 ≤ 1 := sin_sq_le_one x
  have b0 : 0 ≤ b := by positivity
  have a0 : 0 ≤ a := by
    have : 0 ≤ 3 - 2 * sin x ^ 2 := by linarith
    positivity
  let N (h : ℝ) := sin (2 * x) - a * (h * circB h x) + b * (circB h x / h)
  have form (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : curvJ (1/3) h x / (h * (1 - h ^ 2)) =
      (2 * circS h x) ^ (1/3 : ℝ) / circS h x ^ 2 * (1/3) * N h := by
    have p0 : 0 < 1 - h ^ 2 := by nlinarith
    have S := circS_pos h0 h1 x
    simp only [curvJ, N, a, b]
    have e : cos (2 * x) = 1 - 2 * sin x ^ 2 := by rw [cos_two_mul, cos_sq']; ring
    have e' : sin (2 * x) ^ 2 = 4 * sin x ^ 2 * (1 - sin x ^ 2) := by
      rw [sin_two_mul, ← cos_sq']; ring
    rw [mul_pow, e, e', cos_sq']
    generalize (2 * circS h x) ^ (1/3 : ℝ) / circS h x ^ 2 = Q
    unfold circS
    field_simp
    ring
  have Nle : N h' ≤ N h := by
    have := mul_arctan_mono t h0 hle
    have m1 : h * circB h x ≤ h' * circB h' x := this
    have m2 : circB h' x / h' ≤ circB h x / h := by
      have : circB h' x ≤ circB h x :=
        arctan_strictMono.monotone (div_le_div_of_nonneg_left t h0 hle)
      have : 0 ≤ circB h' x := arctan_nonneg.2 (by positivity)
      have : 0 ≤ circB h x := arctan_nonneg.2 (by positivity)
      gcongr
    have := mul_le_mul_of_nonneg_left m1 a0
    have := mul_le_mul_of_nonneg_left m2 b0
    simp only [N]; linarith
  have S := circS_pos h0 h1 x
  have S' := circS_pos h0' h1' x
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have N0 : 0 ≤ N h := by
    have := div_nonneg (curvJ_third_nonneg hh h1 x0 x1) (mul_pos h0 p0).le
    rw [form h h0 h1] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have Sle : circS h x ≤ circS h' x := by
    have : h ^ 2 ≤ h' ^ 2 := by nlinarith
    unfold circS; nlinarith
  rw [form h h0 h1, form h' h0' h1']
  have pw (S : ℝ) (S0 : 0 < S) : (2 * S) ^ (1/3 : ℝ) / S ^ 2 * (1/3) =
      2 ^ (1/3 : ℝ) / 3 * S ^ (-(5/3) : ℝ) := by
    rw [mul_rpow (by norm_num) S0.le, ← rpow_natCast S 2, mul_div_assoc, ← rpow_sub S0]
    norm_num; ring
  rw [pw _ S, pw _ S']
  have : circS h' x ^ (-(5/3) : ℝ) ≤ circS h x ^ (-(5/3) : ℝ) :=
    rpow_le_rpow_of_nonpos S Sle (by norm_num)
  calc _ ≤ 2 ^ (1/3 : ℝ) / 3 * circS h' x ^ (-(5/3) : ℝ) * N h :=
        mul_le_mul_of_nonneg_left Nle (by positivity)
    _ ≤ _ := by gcongr

theorem cubeCurv : CubeCurv :=
  ⟨curvJ_neg, fun _ _ _ hh h1 x0 xy y1 =>
    curvJ_third_strictMono hh h1 ⟨x0, by linarith⟩ ⟨by linarith, y1⟩ xy,
   fun _ _ _ hh hle h1 x0 x1 =>
    curvJ_third_div_anti hh hle h1 x0.le (by linarith [pi_gt_three])⟩

end KeplerHand
