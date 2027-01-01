module

public import KeplerHand.CircleCurv
public import KeplerHand.Numerics

/-! Chapter 8, Section 6 ("The bottom section"), first part: the function `Y(z) = (2S_z)^{1/3} β(z)`
at the height `h = .63` and the cost of asymmetry. `p = 1 - .63² = .6031`. -/

@[expose] public section

open Real Set
namespace KeplerHand.HexHHM

/-- `Y(z) = (2S_z)^{1/3} β(z)` at `h = .63` -/
noncomputable def Ys (z : ℝ) : ℝ := (2 * circS 0.63 z) ^ (1 / 3 : ℝ) * circB 0.63 z
/-- its derivative -/
noncomputable def Yd (z : ℝ) : ℝ := Y1 (1 / 3) 0.63 z

theorem cos_pos' {x : ℝ} (hx : |x| ≤ 0.765) : 0 < cos x := by
  have := abs_le.1 hx
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩

theorem hasDerivAt_Ys {x : ℝ} (hx : |x| ≤ 0.765) : HasDerivAt Ys (Yd x) x :=
  hasDerivAt_Y (by norm_num) (by norm_num) (cos_pos' hx) (1 / 3)
theorem hasDerivAt_Yd {x : ℝ} (hx : |x| ≤ 0.765) :
    HasDerivAt Yd (-curvJ (1 / 3) 0.63 x) x :=
  hasDerivAt_Y1 (by norm_num) (by norm_num) (cos_pos' hx) (1 / 3)

theorem Yd_neg (x : ℝ) : Yd (-x) = Yd x := by
  unfold Yd Y1; rw [circS_neg, circB_neg, show 2 * -x = -(2 * x) by ring, sin_neg]; ring

theorem Yd_anti : AntitoneOn Yd (Icc 0 0.765) := by
  have ab {x : ℝ} (hx : x ∈ Icc (0:ℝ) 0.765) : |x| ≤ 0.765 := by
    rw [abs_of_nonneg hx.1]; exact hx.2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun x hx => (hasDerivAt_Yd (ab hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_Yd (ab (interior_subset hx))).hasDerivWithinAt) (fun x hx => ?_)
  have h := interior_subset hx
  have := curvJ_third_nonneg (h := 0.63) le_rfl (by norm_num) h.1 (by linarith [h.2, pi_gt_three])
  linarith

/-- `Y' ≤ 2^{1/3} h^{-1/3} < 1.47` on `[-.765, .765]` -/
theorem Yd_lt {x : ℝ} (hx : |x| ≤ 0.765) : Yd x < 1.47 := by
  have h1 : Yd |x| ≤ Yd 0 :=
    Yd_anti ⟨le_rfl, by norm_num⟩ ⟨abs_nonneg x, hx⟩ (abs_nonneg x)
  have h2 : Yd |x| = Yd x := by
    rcases abs_choice x with h | h <;> rw [h]
    exact Yd_neg x
  have h3 : Yd 0 < 1.47 := by unfold Yd Y1 circS circB; num_bound
  linarith

/-- `0 < Y'` -/
theorem Yd_pos {x : ℝ} (hx : |x| ≤ 0.765) : 0 < Yd x := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 0.765 → 0 < Yd y := by
    intro y h0 h1
    have hS := circS_pos (h := 0.63) (by norm_num) (by norm_num) y
    have hs : 0 ≤ sin (2 * y) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
    have hB : 0 ≤ circB 0.63 y := by
      unfold circB
      exact arctan_nonneg.2 (div_nonneg
        (tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith [pi_gt_three])) (by norm_num))
    unfold Yd Y1
    have : (0:ℝ) < 1 - 0.63 ^ 2 := by norm_num
    positivity
  rcases le_total 0 x with h | h
  · exact key x h (by rwa [abs_of_nonneg h] at hx)
  · rw [← Yd_neg]; exact key (-x) (by linarith) (by rwa [abs_of_nonpos h] at hx)

/-- `Y'(m) > 1.4` for `0 ≤ m ≤ .35` -/
theorem Yd_gt {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 0.35) : 1.4 < Yd m := by
  have h2 : Yd 0.35 ≤ Yd m := Yd_anti ⟨h0, by linarith⟩ ⟨by norm_num, by norm_num⟩ h1
  have h3 : 1.4 < Yd 0.35 := by unfold Yd Y1 circS circB; num_bound
  linarith

/-- `Y` increases, with slope at most `1.47` -/
theorem Ys_slope {x y : ℝ} (hx : -0.765 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.765) :
    0 ≤ Ys y - Ys x ∧ Ys y - Ys x ≤ 1.47 * (y - x) := by
  have ab {z : ℝ} (hz : z ∈ Icc x y) : |z| ≤ 0.765 :=
    abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  constructor
  · have := monotoneOn_of_hasDerivWithinAt_nonneg (f := Ys) (f' := Yd) (convex_Icc x y)
      (fun z hz => (hasDerivAt_Ys (ab hz)).continuousAt.continuousWithinAt)
      (fun z hz => (hasDerivAt_Ys (ab (interior_subset hz))).hasDerivWithinAt)
      (fun z hz => (Yd_pos (ab (interior_subset hz))).le) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    linarith
  · have d : ∀ z ∈ Icc x y, HasDerivAt (fun z => 1.47 * z - Ys z) (1.47 - Yd z) z := fun z hz => by
      have := ((hasDerivAt_id z).const_mul 1.47).sub (hasDerivAt_Ys (ab hz))
      exact this.congr_deriv (by ring)
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => sub_nonneg.2 (Yd_lt (ab (interior_subset hz))).le) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    simp only at this; linarith

/-- the two printed substitutions, `J(.765) < .77` and `J(.350) < .176` (with `J = curvJ / p`) -/
theorem J_values : curvJ (1 / 3) 0.63 0.765 < (1 - 0.63 ^ 2) * 0.77 ∧
    curvJ (1 / 3) 0.63 0.35 < (1 - 0.63 ^ 2) * 0.176 := by
  constructor <;> · unfold curvJ circS circB; num_bound

theorem J_le {x c : ℝ} (hx : -0.765 ≤ x) (hc : x ≤ c) (h0 : 0 ≤ c) (hc' : c ≤ 0.765) :
    curvJ (1 / 3) 0.63 x ≤ curvJ (1 / 3) 0.63 c := by
  have pi3 := pi_gt_three
  have hcn := curvJ_third_nonneg (h := 0.63) le_rfl (by norm_num) h0 (by linarith)
  rcases le_total 0 x with h | h
  · exact (curvJ_third_strictMono (h := 0.63) le_rfl (by norm_num)).monotoneOn
      ⟨h, by linarith⟩ ⟨h0, by linarith⟩ hc
  · have h1 := curvJ_third_nonneg (h := 0.63) le_rfl (by norm_num) (x := -x) (by linarith)
      (by linarith)
    rw [curvJ_neg] at h1; linarith

/-- Taylor's formula: `Y(m+w) + Y(m-w) ≥ 2Y(m) - p (.473) w²`. -/
theorem Ys_asym {m w : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 0.35) (w0 : 0 ≤ w) (hw : m + w ≤ 0.765) :
    2 * Ys m - (1 - 0.63 ^ 2) * 0.473 * w ^ 2 ≤ Ys (m + w) + Ys (m - w) := by
  obtain ⟨j1, j2⟩ := J_values
  have a1 {s : ℝ} (hs : s ∈ Icc 0 w) : |m + s| ≤ 0.765 :=
    abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have a2 {s : ℝ} (hs : s ∈ Icc 0 w) : |m - s| ≤ 0.765 :=
    abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have p1 (s : ℝ) : HasDerivAt (fun s => m + s) 1 s := by simpa using (hasDerivAt_id s).const_add m
  have p2 (s : ℝ) : HasDerivAt (fun s => m - s) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub m
  have d1 : ∀ s ∈ Icc 0 w, HasDerivAt
      (fun s => Yd (m + s) - Yd (m - s) + 2 * ((1 - 0.63 ^ 2) * 0.473) * s)
      (-curvJ (1 / 3) 0.63 (m + s) - curvJ (1 / 3) 0.63 (m - s) + 2 * ((1 - 0.63 ^ 2) * 0.473)) s := by
    intro s hs
    have := (((hasDerivAt_Yd (a1 hs)).comp s (p1 s)).sub
      ((hasDerivAt_Yd (a2 hs)).comp s (p2 s))).add
        ((hasDerivAt_id s).const_mul (2 * ((1 - 0.63 ^ 2) * 0.473)))
    refine this.congr_deriv ?_
    ring
  have m1' : MonotoneOn (fun s => Yd (m + s) - Yd (m - s) + 2 * ((1 - 0.63 ^ 2) * 0.473) * s)
      (Icc 0 w) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
      (fun z hz => (d1 z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d1 z (interior_subset hz)).hasDerivWithinAt) (fun s hs => ?_)
    have hs := interior_subset hs
    have k1 := J_le (x := m + s) (c := 0.765) (by linarith [hs.1]) (by linarith [hs.2])
      (by norm_num) le_rfl
    have k2 := J_le (x := m - s) (c := 0.35) (by linarith [hs.2]) (by linarith [hs.1])
      (by norm_num) (by norm_num)
    linarith
  have g1 : ∀ s ∈ Icc 0 w, 0 ≤ Yd (m + s) - Yd (m - s) + 2 * ((1 - 0.63 ^ 2) * 0.473) * s := by
    intro s hs
    have := m1' ⟨le_rfl, w0⟩ hs hs.1
    simpa using this
  have d0 : ∀ s ∈ Icc 0 w, HasDerivAt
      (fun s => Ys (m + s) + Ys (m - s) + (1 - 0.63 ^ 2) * 0.473 * s ^ 2)
      (Yd (m + s) - Yd (m - s) + 2 * ((1 - 0.63 ^ 2) * 0.473) * s) s := by
    intro s hs
    have := (((hasDerivAt_Ys (a1 hs)).comp s (p1 s)).add
      ((hasDerivAt_Ys (a2 hs)).comp s (p2 s))).add
        ((hasDerivAt_pow 2 s).const_mul ((1 - 0.63 ^ 2) * 0.473))
    refine this.congr_deriv ?_
    push_cast; ring
  have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
      (fun z hz => (d0 z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d0 z (interior_subset hz)).hasDerivWithinAt)
      (fun s hs => g1 s (interior_subset hs)) ⟨le_rfl, w0⟩ ⟨w0, le_rfl⟩ w0
  simp only [add_zero, sub_zero] at this
  linarith

/-- `T(m+w) + T(m-w) - 2T(m) = 4p cos Q sin² w`, `Q = 2m` -/
theorem circT_asym (h m w : ℝ) : circT h (m + w) + circT h (m - w) - 2 * circT h m
    = 4 * (1 - h ^ 2) * cos (2 * m) * sin w ^ 2 := by
  unfold circT
  rw [cos_add, cos_sub, cos_two_mul]
  linear_combination (-4 * (1 - h ^ 2) * cos m ^ 2) * sin_sq_add_cos_sq w
    - 4 * (1 - h ^ 2) * sin w ^ 2 * sin_sq_add_cos_sq m

/-- the printed constant `p[4(.589) cos(.70) (sin(.472)/.472)² - 2.367(.473)] > .32` -/
theorem asym_const : 0.32 < (1 - 0.63 ^ 2) *
    (4 * 0.589 * cos 0.70 * (sin 0.472 / 0.472) ^ 2 - 2.367 * 0.473) := by num_bound

theorem sin_chord {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 0.472) : sin 0.472 / 0.472 * w ≤ sin w := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show (0.472:ℝ) ∈ Icc 0 π from ⟨by norm_num, by linarith [pi_gt_three]⟩)
    (show (0:ℝ) ≤ 1 - w / 0.472 by linarith [(div_le_one (by norm_num : (0:ℝ) < 0.472)).2 w1])
    (show (0:ℝ) ≤ w / 0.472 by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, sin_zero, zero_add] at h
  rw [div_mul_cancel₀ _ (by norm_num : (0.472:ℝ) ≠ 0)] at h
  calc _ = w / 0.472 * sin 0.472 := by ring
    _ ≤ _ := h

/-- **Cost of asymmetry.** Replacing `x = m + w`, `y = m - w` by their mean costs at most
`.106 B²`. Here `lam₀ = 2.25 + .45 a` and `b, c` are the lifts on the two edges. -/
theorem asymmetry_cost {m w l b c : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 0.35) (w1 : |w| ≤ 0.472)
    (hw : m + |w| ≤ 0.765) (l0 : 0 ≤ l) (l1 : l ≤ 2.367) (b0 : 0 ≤ b) (c0 : 0 ≤ c) :
    2 * l * Ys m + 0.25 * (b + c) * Ys m + 1.178 * circT 0.63 m - 0.106 * (b + c) ^ 2 ≤
      (l + 0.25 * b) * Ys (m + w) + (l + 0.25 * c) * Ys (m - w)
        + 0.589 * (circT 0.63 (m + w) + circT 0.63 (m - w)) := by
  have wn := abs_nonneg w
  have hY : 2 * Ys m - (1 - 0.63 ^ 2) * 0.473 * w ^ 2 ≤ Ys (m + w) + Ys (m - w) := by
    have := Ys_asym m0 m1 wn hw
    rcases abs_choice w with h | h
    · rwa [h] at this
    · rw [h] at this
      rw [neg_sq, sub_neg_eq_add, ← sub_eq_add_neg] at this; linarith
  have hT := circT_asym 0.63 m w
  have hs : (sin 0.472 / 0.472 * |w|) ^ 2 ≤ sin w ^ 2 := by
    have h1 := sin_chord wn w1
    have h2 : 0 ≤ sin 0.472 / 0.472 := by num_bound
    have h3 : sin |w| ^ 2 = sin w ^ 2 := by
      rcases abs_choice w with h | h <;> rw [h]
      rw [sin_neg, neg_sq]
    rw [← h3]; exact pow_le_pow_left₀ (by positivity) h1 2
  have hc : cos 0.70 ≤ cos (2 * m) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three]) (by linarith)
  have hc0 : 0 < cos (0.70:ℝ) := by num_bound
  rw [mul_pow, sq_abs] at hs
  have hs' : cos 0.70 * ((sin 0.472 / 0.472) ^ 2 * w ^ 2) ≤ cos (2 * m) * sin w ^ 2 :=
    mul_le_mul hc hs (by positivity) (hc0.le.trans hc)
  have hw2 := mul_le_mul_of_nonneg_right asym_const.le (sq_nonneg w)
  have e1 : Ys m - 1.47 * |w| ≤ Ys (m + w) ∧ Ys m - 1.47 * |w| ≤ Ys (m - w) := by
    rcases le_total 0 w with h | h
    · rw [abs_of_nonneg h] at hw ⊢
      have k1 := Ys_slope (x := m) (y := m + w) (by linarith) (by linarith) hw
      have k2 := Ys_slope (x := m - w) (y := m) (by linarith) (by linarith) (by linarith)
      constructor <;> linarith [k1.1, k2.2]
    · rw [abs_of_nonpos h] at hw ⊢
      have k1 := Ys_slope (x := m) (y := m - w) (by linarith) (by linarith) (by linarith)
      have k2 := Ys_slope (x := m + w) (y := m) (by linarith) (by linarith) (by linarith)
      constructor <;> linarith [k1.1, k2.2]
  have e2 := mul_le_mul_of_nonneg_left e1.1 (by linarith : 0 ≤ 0.25 * b)
  have e3 := mul_le_mul_of_nonneg_left e1.2 (by linarith : 0 ≤ 0.25 * c)
  have e4 := mul_le_mul_of_nonneg_left hY l0
  have e5 : l * ((1 - 0.63 ^ 2) * 0.473 * w ^ 2) ≤ 2.367 * ((1 - 0.63 ^ 2) * 0.473 * w ^ 2) :=
    mul_le_mul_of_nonneg_right l1 (by have := sq_nonneg w; norm_num at *; positivity)
  have e6 : 0 ≤ 0.106 * (b + c) ^ 2 - 0.25 * 1.47 * (b + c) * |w| + 0.32 * w ^ 2 := by
    rw [← sq_abs w]
    nlinarith [sq_nonneg (0.32 * |w| - 0.18375 * (b + c)), sq_nonneg (b + c)]
  norm_num at *
  linarith

end KeplerHand.HexHHM
