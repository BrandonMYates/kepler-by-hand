module

public import KeplerHand.Ch2B.Free
public import KeplerHand.Ch2B.Disp

/-! Section 2.5, "One free edge", line by line: the displayed formulas and printed numbers that the
main proof uses only inside longer arguments, each as printed. Coverage list: coverage/Sec02-5-6.md. -/

@[expose] public section

open Real
namespace KeplerHand.Ch2B.Printed
open KeplerHand.Ch2 Lab

/-! ### (2.9), (2.10) and the derivatives -/

/-- `d = Y - X` as printed in (2.9) -/
theorem d_formula {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ct a b - ct c a = (b - c) / (2 * (1 + a)) * (1 - (2 * a + a ^ 2) / ((1 + b) * (1 + c))) := by
  rw [dd_eq ha hb hc]; unfold gg
  have : (1 + a) ≠ 0 := by positivity
  field_simp

/-- (2.9): the chain `y ≤ v ≤ x ≤ .26 - .072a + 1.1a² < .316` -/
theorem chain {a b c : ℝ} (h : Lifts a b c) :
    (b + c) / 2 ≤ vv a b c ∧ vv a b c ≤ xx a b c ∧ xx a b c ≤ 0.26 - 0.072 * a + 1.1 * a ^ 2 ∧
      0.26 - 0.072 * a + 1.1 * a ^ 2 < 0.316 := by
  obtain ⟨h1, h2, h3, -⟩ := refBounds a b c h
  obtain ⟨a0, a1, -⟩ := h
  exact ⟨h1, h2, h3, by norm_num at *; nlinarith [mul_nonneg a0 (sub_nonneg.2 a1)]⟩

/-- `|d| ≤ min (v, .13)` -/
theorem d_min {a b c : ℝ} (h : Lifts a b c) : |ct a b - ct c a| ≤ min (vv a b c) 0.13 := by
  obtain ⟨-, -, -, -, h5, h6, -⟩ := refBounds a b c h
  exact le_min h5 h6

/-- `y ≤ .26 - a/2` -/
theorem y_le {a b c : ℝ} (h : Lifts a b c) : (b + c) / 2 ≤ 0.26 - a / 2 := by
  obtain ⟨-, -, -, -, -, -, hs⟩ := h; norm_num at *; linarith

/-- (2.10) -/
theorem R_formula (i j k : Lab) (a b c t X Y : ℝ)
    (h1 : Cedge k i c a X = 0) (h2 : Cedge i j a b Y = 0) :
    let K := W j b + W k c
    let δ := (W j b - W k c) / 2
    let M := W i a + K / 2
    R i j k a b c t X Y = M * ang t X Y - (W i a + K) * Astar + δ * (ang X Y t - ang Y t X)
      + (K - Cedge j k b c t) * sgnAng t X Y
      + (price i j k * a + price j k i * b + price k i j * c) := by
  unfold R term; rw [h1, h2]; unfold sgnAng; ring

/-- `√D Z' = -1` -/
theorem dZ {t X Y : ℝ} (h : TriDots t X Y) :
    √(gramD t X Y) * deriv (fun s => ang s X Y) t = -1 := by
  rw [(angDeriv₁ t X Y h).deriv]
  have := h.sqrt_pos; field_simp

theorem dJ {t X Y : ℝ} (h : TriDots t X Y) : HasDerivAt (fun s => ang X Y s)
    ((Y - X * t) / ((1 - t ^ 2) * √(gramD t X Y))) t := by
  simpa only [gramD_rot] using angDeriv₃ X Y t h.rot
theorem dK {t X Y : ℝ} (h : TriDots t X Y) : HasDerivAt (fun s => ang Y s X)
    ((X - Y * t) / ((1 - t ^ 2) * √(gramD t X Y))) t := by
  have := angDeriv₂ Y t X h.rot.rot
  rwa [gramD_rot X Y t, gramD_rot t X Y] at this

/-- `√D (α_j' + α_k') = (1+v)/(1+t)` -/
theorem dSum {t X Y : ℝ} (h : TriDots t X Y) :
    √(gramD t X Y) * deriv (fun s => ang X Y s + ang Y s X) t = (1 + (X + Y - 1)) / (1 + t) := by
  have hd : HasDerivAt (fun s => ang X Y s + ang Y s X) _ t := (dJ h).add (dK h)
  rw [hd.deriv]
  have h0 := h.sqrt_pos
  have h1 : 0 < 1 + t := by linarith [h.lo₁]
  have h2 : 0 < 1 - t := by linarith [h.hi₁]
  have e : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
  rw [e]; field_simp; ring

/-- `√D (α_j' - α_k') = d/(1-t)` -/
theorem dDiff {t X Y : ℝ} (h : TriDots t X Y) :
    √(gramD t X Y) * deriv (fun s => ang X Y s - ang Y s X) t = (Y - X) / (1 - t) := by
  have hd : HasDerivAt (fun s => ang X Y s - ang Y s X) _ t := (dJ h).sub (dK h)
  rw [hd.deriv]
  have h0 := h.sqrt_pos
  have h1 : 0 < 1 + t := by linarith [h.lo₁]
  have h2 : 0 < 1 - t := by linarith [h.hi₁]
  have e : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
  rw [e]; field_simp; ring

/-! ### Beyond the switch -/

/-- `.686 W_j < 1` except at `F` -/
theorem W_686 {l : Lab} (hl : l ≠ F) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 0.26) : 0.686 * W l u < 1 := by
  cases l <;> simp [W, wt, sl] at * <;> norm_num at * <;> linarith

/-- `1.46 (.63 + .216u) < 1 + .46u` -/
theorem F_dot {u : ℝ} (h0 : 0 ≤ u) : 1.46 * (0.63 + 0.216 * u) < 1 + 0.46 * u := by
  norm_num at *; linarith

/-- the display at a root, `o = W_i/W_j`, `r = W_k/W_j` -/
theorem root_display {Wi Wj Wk X Y t : ℝ} (hj : 0 < Wj) (hk : 0 < Wk) (hjk : Wk ≤ Wj)
    (ht : t < Wk / Wj) (hY : Y < Wi / Wj)
    (hr : -Wi * (1 - t ^ 2) + Wj * (Y - t * X) + Wk * (X - t * Y) = 0) :
    X + Wk / Wj * Y = ((1 - t ^ 2) * (Wi / Wj) - (1 - (Wk / Wj) ^ 2) * Y) / (Wk / Wj - t) ∧
    (Wk / Wj + t) * (Wi / Wj) ≤ X + Wk / Wj * Y := by
  obtain ⟨r, hrd⟩ : ∃ r, r = Wk / Wj := ⟨_, rfl⟩
  obtain ⟨o, hod⟩ : ∃ o, o = Wi / Wj := ⟨_, rfl⟩
  have e1 : Wk = r * Wj := by rw [hrd]; field_simp
  have e2 : Wi = o * Wj := by rw [hod]; field_simp
  have r0 : 0 < r := by rw [hrd]; exact div_pos hk hj
  have r1 : r ≤ 1 := by rw [hrd, div_le_one hj]; exact hjk
  rw [← hrd, ← hod]
  rw [← hrd] at ht
  rw [← hod] at hY
  have hs : 0 < r - t := sub_pos.2 ht
  have hroot : (X + r * Y) * (r - t) = (1 - t ^ 2) * o - (1 - r ^ 2) * Y := by
    have : Wj * ((X + r * Y) * (r - t) - ((1 - t ^ 2) * o - (1 - r ^ 2) * Y)) = 0 := by
      rw [e1, e2] at hr; linear_combination hr
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hj.ne'
    · linarith
  refine ⟨by rw [eq_div_iff hs.ne']; exact hroot, ?_⟩
  refine le_of_mul_le_mul_right ?_ hs
  rw [hroot]
  nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2) (sub_nonneg.2 hY.le)]

/-! ### (2.12) -/

/-- `D = 2P(1+t) - (t-v)²` -/
theorem D_formula (t X Y : ℝ) :
    gramD t X Y = 2 * ((1 - X) * (1 - Y)) * (1 + t) - (t - (X + Y - 1)) ^ 2 := by unfold gramD; ring

/-- `sin B = (t-v)/√(2P(1+t))` -/
theorem sinB {t X Y : ℝ} (h : TriDots t X Y) :
    sin (sgnAng t X Y) = (t - (X + Y - 1)) / √(2 * ((1 - X) * (1 - Y)) * (1 + t)) := by
  rw [(sinSgn t X Y h).1]; unfold rdot; congr 1
  · ring
  · congr 1; ring

variable {X Y t : ℝ}

/-- `√((1+t)/W) = exp (arsinh (r sin B))` -/
theorem ratio_exp (h : Setup X Y t) :
    √((1 + t) / (1 + (X + Y - 1))) = exp (arsinh (rr X Y * sin (sgnAng t X Y))) :=
  ((h.rsin Set.right_mem_uIcc).2.2).symm

/-- `r ≤ 1/√8` -/
theorem r_le (h : Setup X Y t) : rr X Y ≤ 1 / √8 := by
  refine le_of_sq (by positivity) ?_
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  simpa using h.rr_le

/-- `dL/dB = -2(1+t)/(2+t+v)`, as the quotient of the two derivatives in `t` -/
theorem dL_dB (h : Setup X Y t) : ∃ L' B', HasDerivAt (fun s => ang s X Y - ang (X + Y - 1) X Y) L' t ∧
    HasDerivAt (fun s => sgnAng s X Y) B' t ∧ 0 < B' ∧
    L' / B' = -2 * (1 + t) / (2 + t + (X + Y - 1)) := by
  have ht : t ∈ Set.uIcc (X + Y - 1) t := Set.right_mem_uIcc
  have h0 := (h.sqrtD ht).1
  have h1 : 0 < 1 + t := by linarith [h.t0]
  have h2 : 0 < 2 + t + (X + Y - 1) := by linarith [h.v0]
  have hB := h.dB ht
  refine ⟨_, _, (h.dZ ht).sub_const _, hB, ?_, ?_⟩
  · apply div_pos _ h0; apply div_pos <;> linarith
  · have h3 : 0 < 2 + (X + Y - 1) + t := by linarith
    generalize X + Y - 1 = v at *
    field_simp; try ring

/-- `L = -B - A` with the printed integral -/
theorem L_display (h : Setup X Y t) : ang t X Y - ang (X + Y - 1) X Y = -sgnAng t X Y -
    ∫ u in (0:ℝ)..|sgnAng t X Y|, rr X Y * sin u / √(1 + rr X Y ^ 2 * sin u ^ 2) := by
  have : (∫ u in (0:ℝ)..|sgnAng t X Y|, rr X Y * sin u / √(1 + rr X Y ^ 2 * sin u ^ 2)) =
      IA (rr X Y) |sgnAng t X Y| := by unfold IA kA; simp only [mul_pow]
  rw [this, IA_abs]; exact h.L_eq

/-- `A ≤ r(1-cos s) - s z³/9` -/
theorem A_le (h : Setup X Y t) (hs : |sgnAng t X Y| ≤ 0.81) :
    IA (rr X Y) |sgnAng t X Y| ≤ rr X Y * (1 - cos |sgnAng t X Y|)
      - |sgnAng t X Y| * (rr X Y * sin |sgnAng t X Y|) ^ 3 / 9 :=
  IA_le h.rr_pos.le (abs_nonneg _) hs (h.sin_small hs).2

/-- `(1+x²)^{-1/2} ≤ 1 - 4x²/9` on `[0,.26]` -/
theorem inv_sqrt_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.26) : 1 / √(1 + x ^ 2) ≤ 1 - 4 * x ^ 2 / 9 := by
  have hx : x ^ 2 ≤ 0.0676 := by nlinarith
  have hq : 0 ≤ 1 - 4 * x ^ 2 / 9 := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine le_of_sq (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx),
    mul_nonneg (sq_nonneg x) (sq_nonneg (x ^ 2))]

/-- `sin u ≥ (u/s) sin s` -/
theorem sin_concave {u s : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ s) (h2 : s ≤ 0.81) : u / s * sin s ≤ sin u := by
  have hpi := pi_gt_three
  rcases (h0.trans h1).eq_or_lt with e | hs
  · have : u = 0 := by linarith
    subst this; simp
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (⟨le_rfl, by linarith⟩ : (0:ℝ) ∈ Set.Icc 0 π) (⟨hs.le, by linarith⟩ : s ∈ Set.Icc 0 π)
    (by rw [sub_nonneg, div_le_one hs]; exact h1 : (0:ℝ) ≤ 1 - u / s) (div_nonneg h0 hs.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hc
  rwa [div_mul_cancel₀ _ hs.ne'] at hc

/-- `z < .26` -/
theorem z_lt (h : Setup X Y t) (hs : |sgnAng t X Y| ≤ 0.81) : rr X Y * sin |sgnAng t X Y| < 0.26 := by
  have h0 := abs_nonneg (sgnAng t X Y)
  have h2 : sin |sgnAng t X Y| ≤ 0.7272 := by
    have a := sin_hi5 (x := 0.81) (by norm_num)
    have b := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three])
      (by linarith [pi_gt_three]) hs
    norm_num at a ⊢; linarith
  have h3 : rr X Y ≤ 0.3536 := le_of_sq (by norm_num) (h.rr_le.trans (by norm_num))
  have := mul_le_mul_of_nonneg_left h2 h.rr_pos.le
  norm_num at *; linarith

/-- `P_ν'` -/
noncomputable def dPnu (ν x : ℝ) : ℝ := ν + ν ^ 2 * x - x ^ 2 / 3
theorem Pnu_deriv (ν z : ℝ) : HasDerivAt (Pnu ν) (dPnu ν z) z := by
  have := ((((hasDerivAt_id z).const_mul ν).const_add 1).add
    (((hasDerivAt_pow 2 z).const_mul (ν ^ 2)).div_const 2)).sub ((hasDerivAt_pow 3 z).div_const 9)
  refine this.congr_deriv ?_
  unfold dPnu; norm_num; ring

/-- `P_ν' > 0` on `[-.26,.26]` -/
theorem dPnu_pos {ν x : ℝ} (hν : ν = 1 / 2 ∨ ν = 2 / 3) (h0 : -0.26 ≤ x) (h1 : x ≤ 0.26) :
    0 < dPnu ν x := by
  have : x ^ 2 ≤ 0.0676 := by nlinarith
  unfold dPnu; norm_num at *; rcases hν with rfl | rfl <;> nlinarith

/-- the displayed identity for `ν P_ν - (1+x²/2) P_ν'` -/
theorem Pnu_identity (ν x : ℝ) : ν * Pnu ν x - (1 + x ^ 2 / 2) * dPnu ν x =
    x ^ 2 * (1 / 2 * (ν ^ 3 - ν) + 1 / 3 - (ν / 9 + ν ^ 2 / 2) * x + x ^ 2 / 6) := by
  unfold Pnu dPnu; ring

/-- its sign -/
theorem Pnu_identity_nonneg {ν x : ℝ} (hν : ν = 1 / 2 ∨ ν = 2 / 3) (h0 : -0.26 ≤ x) (h1 : x ≤ 0.26) :
    0 ≤ x ^ 2 * (1 / 2 * (ν ^ 3 - ν) + 1 / 3 - (ν / 9 + ν ^ 2 / 2) * x + x ^ 2 / 6) := by
  apply mul_nonneg (sq_nonneg x)
  norm_num at *; rcases hν with rfl | rfl <;> nlinarith [sq_nonneg x]

/-- `B{φ(r sin B)-1} ≥ B{P_ν(r sin B)-1}` -/
theorem phi_ge {ν : ℝ} (hν : ν = 1 / 2 ∨ ν = 2 / 3) (h : Setup X Y t) (hs : |sgnAng t X Y| ≤ 0.81) :
    sgnAng t X Y * (Pnu ν (rr X Y * sin (sgnAng t X Y)) - 1) ≤
      sgnAng t X Y * (exp (ν * arsinh (rr X Y * sin (sgnAng t X Y))) - 1) := by
  obtain ⟨z0, z1⟩ := h.sin_small hs
  rcases le_total 0 (sgnAng t X Y) with hB | hB
  · rw [abs_of_nonneg hB] at z0 z1
    exact power_side hν (by norm_num at *; linarith) z1 (Or.inl ⟨hB, z0⟩)
  · rw [abs_of_nonpos hB, sin_neg] at z0 z1
    exact power_side hν (by norm_num at *; linarith) (by norm_num at *; linarith)
      (Or.inr ⟨hB, by linarith⟩)

/-- `tan(s/2)/s ≤ 1/2 + .045 s²` -/
theorem tan_half_div {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 0.81) : tan (s / 2) / s ≤ 1 / 2 + 0.045 * s ^ 2 := by
  have hpi := pi_gt_three
  have hs : 0 < sin s := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos (s / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs2 : 0 < sin (s / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e1 : 1 - cos s = tan (s / 2) * sin s := by
    have a : cos s = 1 - 2 * sin (s / 2) ^ 2 := by
      have := cos_two_mul (s / 2); rw [mul_div_cancel₀ s two_ne_zero] at this
      rw [this]; linarith [sin_sq_add_cos_sq (s / 2)]
    have b : sin s = 2 * sin (s / 2) * cos (s / 2) := by
      have := sin_two_mul (s / 2); rwa [mul_div_cancel₀ s two_ne_zero] at this
    rw [a, b, tan_eq_sin_div_cos]; field_simp; ring
  have := tan_half h0.le h1
  rw [e1, mul_comm] at this
  have := le_of_mul_le_mul_left this hs
  rw [div_le_iff₀ h0]; linarith

end KeplerHand.Ch2B.Printed
