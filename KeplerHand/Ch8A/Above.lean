module

public import KeplerHand.Ch8A.TwoHM
public import KeplerHand.Ch8A.Pair
public import KeplerHand.Ch3B.Below

/-! Chapter 8, Section 2, "One free side at or above its switch".

* `rb_deriv`: `F ∂ₜR` above the switch is (R3); `gd_deriv`: the derivative of (R3)
* `gram_mid`: `F > .54` on `[.26,.63]`
* `gain`: the gain from an interior minimum to contact
* `free_of_switch`: only contact and the switch need checking
* `freeMHX`, `freeXHM`: the free sides `HX`, `HM` of `HMX`; `freeHHM`: `HM` in `HHM`
* `freeHMX`: the free side `MX`, by the `HL` argument of Chapter 3 -/

@[expose] public section

open Real Set
namespace KeplerHand.Hex
open Supported (Lifts Adm)
open Supported (Two TrigLib)
open Lab

theorem trigLib : TrigLib :=
  ⟨cosAng, sinAng, angRange, angDeriv₁, sgnDeriv, sgnArctan, sgnRange, sinSgn, height63,
    contactBounds, contactSlope⟩

/-- the score without the coefficient of the free side -/
noncomputable def Rb (i j k : Lab) (a b c X Y t : ℝ) : ℝ :=
  W i a * (ang t X Y - Astar) + pr i j k * a + eps i j k * (contact (1 + b) (1 + c) - t)
    + (W j b * (ang X Y t - Astar) + pr j k i * b) + (W k c * (ang Y t X - Astar) + pr k i j * c)
/-- (R3) -/
noncomputable def Gd (i j k : Lab) (a b c X Y t : ℝ) : ℝ :=
  -W i a + (W j b + W k c) * (X + Y) / (2 * (1 + t)) + (W j b - W k c) / 2 * (Y - X) / (1 - t)
    - eps i j k * √(gramD t X Y)

theorem score_eq {i j k : Lab} {a b c : ℝ} (t : ℝ)
    (h1 : C k i c a (contact (1 + c) (1 + a)) = 0) (h2 : C i j a b (contact (1 + a) (1 + b)) = 0) :
    score i j k a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) =
      Rb i j k a b c (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) t
        - C j k b c t * sgnAng t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) := by
  unfold score term Rb; rw [h1, h2]; ring

section
variable {X Y t : ℝ}
/-- the derivatives of the three signed angles -/
theorem sgn_derivs (h : TriDots t X Y) :
    HasDerivAt (fun t => sgnAng t X Y) ((1 + t + X + Y) / (2 * (1 + t)) / √(gramD t X Y)) t ∧
    HasDerivAt (fun t => sgnAng X Y t) ((X + t - Y - 1) / (2 * (1 - t)) / √(gramD t X Y)) t ∧
    HasDerivAt (fun t => sgnAng Y t X) ((Y + t - X - 1) / (2 * (1 - t)) / √(gramD t X Y)) t := by
  have i := hasDerivAt_id t
  have x := hasDerivAt_const t X
  have y := hasDerivAt_const t Y
  have h1 := sgnDeriv _ _ _ _ _ _ t i x y h
  have h2 := sgnDeriv _ _ _ _ _ _ t x y i h.rot
  have h3 := sgnDeriv _ _ _ _ _ _ t y i x h.rot.rot
  have e2 : gramD X Y t = gramD t X Y := by unfold gramD; ring
  have e3 : gramD Y t X = gramD t X Y := by unfold gramD; ring
  refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_, h3.congr_deriv ?_⟩
  · simp only [id]; ring
  · simp only [id, e2]; ring
  · simp only [id, e3]; ring

/-- `Rb` in the signed angles -/
theorem Rb_sgn (i j k : Lab) (a b c X Y : ℝ) : Rb i j k a b c X Y = fun t =>
    W i a * (sgnAng X Y t + sgnAng Y t X - Astar) + pr i j k * a
      + eps i j k * (contact (1 + b) (1 + c) - t)
      + (W j b * (sgnAng Y t X + sgnAng t X Y - Astar) + pr j k i * b)
      + (W k c * (sgnAng t X Y + sgnAng X Y t - Astar) + pr k i j * c) := by
  funext t; unfold Rb; rw [ang_eq_sgn t X Y, ang_eq_sgn X Y t, ang_eq_sgn Y t X]

/-- **(R3)** -/
theorem rb_deriv (i j k : Lab) (a b c : ℝ) (h : TriDots t X Y) :
    HasDerivAt (Rb i j k a b c X Y) (Gd i j k a b c X Y t / √(gramD t X Y)) t := by
  obtain ⟨d1, d2, d3⟩ := sgn_derivs h
  have F : 0 < √(gramD t X Y) := sqrt_pos.2 h.pos
  have p1 : 0 < 1 + t := by linarith [h.lo₁]
  have p2 : 0 < 1 - t := by linarith [h.hi₁]
  rw [Rb_sgn]
  have := (((((d2.add d3).sub_const Astar).const_mul (W i a)).add_const (pr i j k * a)).add
    (((hasDerivAt_id t).const_sub (contact (1 + b) (1 + c))).const_mul (eps i j k))).add
    ((((d3.add d1).sub_const Astar).const_mul (W j b)).add_const (pr j k i * b)) |>.add
    ((((d1.add d2).sub_const Astar).const_mul (W k c)).add_const (pr k i j * c))
  refine this.congr_deriv ?_
  unfold Gd
  field_simp
  ring

/-- the derivative of (R3) -/
theorem gd_deriv (i j k : Lab) (a b c : ℝ) (h : TriDots t X Y) :
    HasDerivAt (Gd i j k a b c X Y) (-((W j b + W k c) * (X + Y) / (2 * (1 + t) ^ 2))
      + (W j b - W k c) / 2 * (Y - X) / (1 - t) ^ 2
      + eps i j k * ((t - X * Y) / √(gramD t X Y))) t := by
  have p1 : 1 + t ≠ 0 := by linarith [h.lo₁]
  have p2 : 1 - t ≠ 0 := by linarith [h.hi₁]
  have F : 0 < √(gramD t X Y) := sqrt_pos.2 h.pos
  have i' := hasDerivAt_id t
  have e1 := (hasDerivAt_const t ((W j b + W k c) * (X + Y))).div
    ((i'.const_add 1).const_mul 2) (by simpa using p1)
  have e2 := (hasDerivAt_const t ((W j b - W k c) / 2 * (Y - X))).div (i'.const_sub 1)
    (by simpa using p2)
  have e3 := sqrtGramDeriv _ _ _ _ _ _ t i' (hasDerivAt_const t X) (hasDerivAt_const t Y) h.pos
  have := (((e1.const_add (-W i a)).add e2).sub (e3.const_mul (eps i j k)))
  refine this.congr_deriv ?_
  simp only [id]
  field_simp
  ring
end

/-- `F > .54` on `[.26,.63]`, by concavity of `D` and substitution at the two ends. -/
theorem gram_mid {a b c X Y t : ℝ} (h : Two a b c X Y) (h1 : 0.26 ≤ t) (h2 : t ≤ 0.63) :
    0.54 ^ 2 ≤ gramD t X Y := by
  rw [Supported.gram_eq]
  have := h.H2; have := h.v0; have := h.v1
  set v := X + Y - 1
  have q : 2 * (1 + t) * (0.2331 - 0.37 * v) ≤ 2 * (1 + t) * ((1 - X) * (1 - Y)) := by
    have : 0 ≤ 1 + t := by linarith
    gcongr
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg h.v0 (sub_nonneg.2 h1),
    mul_nonneg h.v0 (sub_nonneg.2 h.v1), mul_nonneg h.v0 (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h.v1) (sub_nonneg.2 h2)]

theorem tri_mid {a b c X Y t : ℝ} (h : Two a b c X Y) (h1 : 0.26 ≤ t) (h2 : t ≤ 0.63) :
    TriDots t X Y := Supported.tri_of h (by linarith) h2 (by linarith [gram_mid h h1 h2])

/-- the height bound holds automatically there -/
theorem height_mid {a b c X Y t : ℝ} (h : Two a b c X Y) (h1 : 0.26 ≤ t) (h2 : t ≤ 0.63) :
    HeightGe 0.63 t X Y := by
  have g := gram_mid h h1 h2
  refine ⟨by linarith, ?_⟩
  have H3 := @Two.H3 X Y
  have H0 := h.H0
  have : (1 - X) * (1 - Y) ≤ 0.25 := by nlinarith [h.v0, h.v1]
  have q : (1 - t) * ((1 - X) * (1 - Y)) ≤ 0.74 * 0.25 := by gcongr; linarith
  linarith

/-- The gain from an interior minimum to the right end: if `f' = g/F`, `F ≥ f₀` and `g' ≤ G`, then
a minimum of `f` is at an end or loses at most `G (q-p)²/(2 f₀)` against the right end. -/
theorem gain {f g F g' : ℝ → ℝ} {p q f₀ G : ℝ} (hf₀ : 0 < f₀) (hG : 0 ≤ G)
    (df : ∀ x ∈ Icc p q, HasDerivAt f (g x / F x) x) (hF : ∀ x ∈ Icc p q, f₀ ≤ F x)
    (dg : ∀ x ∈ Icc p q, HasDerivAt g (g' x) x) (hg : ∀ x ∈ Icc p q, g' x ≤ G)
    (hp : 0 ≤ f p) (hq : G * (q - p) ^ 2 / (2 * f₀) ≤ f q) : ∀ t ∈ Icc p q, 0 ≤ f t := by
  intro t ht
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩
    (fun x hx => (df x hx).continuousAt.continuousWithinAt)
  refine le_trans ?_ (hmin ht)
  rcases hm.1.eq_or_lt with e | l1
  · rw [← e]; exact hp
  rcases hm.2.eq_or_lt with e | l2
  · rw [e]; exact le_trans (by positivity) hq
  have z : g m = 0 := by
    have := (hmin.isLocalMin (Icc_mem_nhds l1 l2)).hasDerivAt_eq_zero (df m hm)
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · linarith [hF m hm]
  have sub : ∀ x ∈ Icc m q, x ∈ Icc p q := fun x hx => ⟨hm.1.trans hx.1, hx.2⟩
  have s1 : ∀ s ∈ Icc m q, g s ≤ G * (s - m) := by
    intro s hs
    have := Supported.le_of_deriv_nonneg (f := fun x => G * (x - m) - g x)
      (f' := fun x => G - g' x) hs.1
      (fun x hx => ((((hasDerivAt_id x).sub_const m).const_mul G).sub
        (dg x (sub x ⟨hx.1, hx.2.trans hs.2⟩))).congr_deriv (by ring))
      (fun x hx => sub_nonneg.2 (hg x (sub x ⟨hx.1, hx.2.trans hs.2⟩)))
    simp only [sub_self, mul_zero, z] at this
    linarith
  have s2 := Supported.le_of_deriv_nonneg (f := fun x => G * (x - m) ^ 2 / (2 * f₀) - f x)
    (f' := fun x => G * (x - m) / f₀ - g x / F x) hm.2
    (fun x hx => (((((((hasDerivAt_id x).sub_const m).pow 2).const_mul G).div_const (2 * f₀))).sub
      (df x (sub x hx))).congr_deriv (by simp only [id]; field_simp; ring))
    (fun x hx => by
      have f1 := hF x (sub x hx)
      have f2 : 0 < F x := by linarith
      have a := s1 x hx
      have b0 : 0 ≤ G * (x - m) := mul_nonneg hG (sub_nonneg.2 hx.1)
      have b1 : g x / F x ≤ G * (x - m) / F x := by gcongr
      have b2 : G * (x - m) / F x ≤ G * (x - m) / f₀ := by gcongr
      linarith)
  simp only [sub_self] at s2
  have : G * (q - m) ^ 2 / (2 * f₀) ≤ G * (q - p) ^ 2 / (2 * f₀) := by
    have := hm.2
    gcongr
  norm_num at s2
  linarith

/-- the lifts give the contact data -/
theorem two_mk {a b c : ℝ} (h : Lifts a b c) :
    Two a b c (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) :=
  Supported.two_of_lifts trigLib h

theorem ex_pos' (j k : Lab) : 0 < ex j k := by cases j <;> cases k <;> norm_num [ex]

theorem Adm.three {a b c : ℝ} (h : Lifts a b c) : Adm a b c (contact (1 + b) (1 + c))
    (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) := by
  have w := two_mk h
  have c1 := (contactBounds b c h.h₂ (by linarith [h.h₁, h.h₃, h.sum]) h.h₃
    (by linarith [h.h₁, h.h₂, h.sum])).2.2.2.2.1
  have c2 := (Supported.contact_free_le trigLib h).2.2
  exact ⟨h, by linarith, by linarith [w.X0], by linarith [w.Y0], le_rfl, le_rfl, le_rfl,
    height_mid w (by linarith) c2⟩

/-- **Only contact and the switch need checking.** `G` bounds the derivative of (R3). -/
theorem free_of_switch {i j k : Lab} (hB : BelowSwitch i j k) {a b c G : ℝ} (hL : Lifts a b c)
    (h1 : C k i c a (contact (1 + c) (1 + a)) = 0) (h2 : C i j a b (contact (1 + a) (1 + b)) = 0)
    (l0 : 0 < lam j k b c) (hlow : lam j k b c * 1.26 ^ ex j k < W j b + W k c) (hG : 0 ≤ G)
    (hg : ∀ t ∈ Icc (0.26 : ℝ) 0.63, -((W j b + W k c) *
      (contact (1 + c) (1 + a) + contact (1 + a) (1 + b)) / (2 * (1 + t) ^ 2))
      + (W j b - W k c) / 2 * (contact (1 + a) (1 + b) - contact (1 + c) (1 + a)) / (1 - t) ^ 2
      + eps i j k * ((t - contact (1 + c) (1 + a) * contact (1 + a) (1 + b)) /
        √(gramD t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)))) ≤ G)
    (hc : G * 0.37 ^ 2 / (2 * 0.54) ≤ score i j k a b c (contact (1 + b) (1 + c))
      (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) {t : ℝ}
    (H : Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) :
    0 ≤ score i j k a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) := by
  rcases le_or_gt (lam j k b c * (1 + t) ^ ex j k) (W j b + W k c) with ht | ht
  · exact hB a b c t H ht
  have w := two_mk hL
  have c2 := (Supported.contact_free_le trigLib hL).2.2
  have hK : 0 < W j b + W k c := lt_trans (by positivity) hlow
  have e0 := ex_pos' j k
  obtain ⟨T, hT⟩ : ∃ T, T = ((W j b + W k c) / lam j k b c) ^ (1 / ex j k) - 1 := ⟨_, rfl⟩
  have T0 : 0 ≤ 1 + T := by rw [hT, add_sub_cancel]; positivity
  have T1 : lam j k b c * (1 + T) ^ ex j k = W j b + W k c := by
    rw [hT, add_sub_cancel, ← rpow_mul (by positivity), one_div_mul_cancel e0.ne', rpow_one]
    field_simp
  have T2 : 0.26 ≤ T := by
    rw [← T1] at hlow
    have := lt_of_mul_lt_mul_left hlow l0.le
    have := (rpow_lt_rpow_iff (by norm_num) T0 e0).1 this
    linarith
  have T3 : T ≤ t := by
    rw [← T1] at ht
    have := lt_of_mul_lt_mul_left ht l0.le
    have := (rpow_lt_rpow_iff T0 (by linarith [H.lo₁]) e0).1 this
    linarith
  have hbd : ∀ s, T ≤ s → C j k b c s = 0 := by
    intro s hs
    unfold C; apply max_eq_right
    rw [← T1]
    have : lam j k b c * (1 + T) ^ ex j k ≤ lam j k b c * (1 + s) ^ ex j k := by gcongr
    linarith
  have key : ∀ s, T ≤ s → score i j k a b c s (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
      = Rb i j k a b c (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) s := by
    intro s hs; rw [score_eq s h1 h2, hbd s hs]; ring
  have hTc : T ≤ contact (1 + b) (1 + c) := T3.trans H.le₁
  have hTB := hB a b c T ⟨hL, by linarith, H.lo₂, H.lo₃, hTc, le_rfl, le_rfl,
    height_mid w T2 (hTc.trans c2)⟩ T1.le
  rw [key T le_rfl] at hTB
  rw [key _ hTc] at hc
  rw [key t T3]
  have tr : ∀ x ∈ Icc T (contact (1 + b) (1 + c)), x ∈ Icc (0.26 : ℝ) 0.63 :=
    fun x hx => ⟨T2.trans hx.1, hx.2.trans c2⟩
  refine gain (f₀ := 0.54) (G := G) (by norm_num) hG
    (fun x hx => rb_deriv i j k a b c (tri_mid w (tr x hx).1 (tr x hx).2))
    (fun x hx => le_sqrt_of_sq_le (gram_mid w (tr x hx).1 (tr x hx).2))
    (fun x hx => gd_deriv i j k a b c (tri_mid w (tr x hx).1 (tr x hx).2))
    (fun x hx => hg x (tr x hx)) hTB (le_trans ?_ hc) t ⟨T3, H.le₁⟩
  have : contact (1 + b) (1 + c) - T ≤ 0.37 := by linarith
  have : 0 ≤ contact (1 + b) (1 + c) - T := by linarith
  gcongr

/-! ### The free sides `HX`, `HM` -/

/-- the positive part of `δ d` for `b` the lift at `H`: `d` has the sign of `b - c` -/
theorem skew_le {a b c X Y δ Δ : ℝ} (h : Two a b c X Y) (d0 : 0 ≤ δ) (d1 : δ ≤ Δ) :
    δ * (Y - X) ≤ Δ * (b / 2) := by
  have hb := h.h₂; have hc := h.h₃
  have a1 := h.dabs
  have a2 := h.dsgn
  have : Y - X ≤ b / 2 := by
    rcases lt_trichotomy b c with l | l | l
    · have : Y - X ≤ 0 := by nlinarith
      linarith
    · rw [l] at a1; simp at a1; rw [a1]; linarith
    · rw [abs_of_pos (by linarith : 0 < b - c)] at a1
      linarith [le_abs_self (Y - X)]
  calc δ * (Y - X) ≤ δ * (b / 2) := by gcongr
    _ ≤ _ := by gcongr

/-- `δ d/(1-t)² ≤ .469 b/(2 (.37)²) ≤ 1.72 b` -/
theorem skew_div {b t e : ℝ} (hb : 0 ≤ b) (ht : t ≤ 0.63) (h : e ≤ 0.469 * (b / 2)) :
    e / (1 - t) ^ 2 ≤ 1.72 * b := by
  have q : 0.37 ^ 2 ≤ (1 - t) ^ 2 := by gcongr; linarith
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

/-- the loss `1.72 (.37)² b/(2(.54))` is below the surplus `.46 b` -/
theorem gain_lt {b : ℝ} (hb : 0 ≤ b) : 1.72 * b * 0.37 ^ 2 / (2 * 0.54) ≤ 0.46 * b := by
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- `K(1+v)/(2(1+t)²) ≥ 1.22/1.63²` on `HM` -/
theorem curv_hm {K S t : ℝ} (hK : 2.44 ≤ K) (hS : 1 ≤ S) (h1 : 0.26 ≤ t) (ht : t ≤ 0.63) :
    1.22 / 1.63 ^ 2 ≤ K * S / (2 * (1 + t) ^ 2) := by
  have q : (1 + t) ^ 2 ≤ 1.63 ^ 2 := by gcongr; linarith
  have k : 2.44 * 1 ≤ K * S := by gcongr
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem score_rev (i j k : Lab) (a b c t x y : ℝ) :
    score i j k a b c t x y = score k j i c b a y x t := by
  rw [← score_rot k j i, ← score_rot j i k, score_swap]

/-- The free side `HX` of `HMX`. -/
theorem freeMHX (hB : BelowSwitch M H X) (h3 : HMXThree) : FreeSide M H X := by
  intro a b c t hA
  have hL := hA.toLifts
  have ha := hL.h₁; have hb := hL.h₂; have hc := hL.h₃; have hs := hL.sum
  have w := two_mk hL
  refine free_of_switch hB (G := 1.72 * b) hL ?_ ?_ ?_ ?_ (by positivity) ?_ ?_ hA
  · have := C_X_contact contactBounds (j := M) (k := X) ⟨.inr rfl, rfl⟩ ha hc (by linarith)
    rw [contact_comm] at this; rw [← C_swap]; exact this
  · have := C_HM_contact contactBounds hb ha (by linarith)
    rw [contact_comm] at this; rw [← C_swap]; exact this
  · simp only [lam, W, wt, sl]; positivity
  · simp only [lam, ex]; exact switch_low (by simp only [W, wt, sl]; positivity)
  · intro t ht
    have e1 := skew_le w (δ := (W H b - W X c) / 2) (Δ := 0.469)
      (by simp only [W, wt, sl]; linarith) (by simp only [W, wt, sl]; linarith)
    have e2 := skew_div hb ht.2 e1
    have e3 : 0 ≤ (W H b + W X c) * (contact (1 + c) (1 + a) + contact (1 + a) (1 + b)) /
        (2 * (1 + t) ^ 2) := by
      have := w.X0; have := w.Y0
      simp only [W, wt, sl]
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by linarith) (by linarith)
    simp only [eps, zero_mul, add_zero]
    linarith
  · have := h3 c b a ⟨hc, hb, ha, by linarith⟩
    rw [score_rev, contact_comm (1 + b) (1 + c), contact_comm (1 + c) (1 + a),
      contact_comm (1 + a) (1 + b)]
    exact (gain_lt hb).trans this

/-- The free side `HM` of `HMX`. -/
theorem freeXHM (hB : BelowSwitch X H M) (h3 : HMXThree) : FreeSide X H M := by
  intro a b c t hA
  have hL := hA.toLifts
  have ha := hL.h₁; have hb := hL.h₂; have hc := hL.h₃; have hs := hL.sum
  have w := two_mk hL
  refine free_of_switch hB (G := 1.72 * b) hL ?_ ?_ ?_ ?_ (by positivity) ?_ ?_ hA
  · exact C_X_contact contactBounds (j := M) (k := X) ⟨.inr rfl, rfl⟩ hc ha (by linarith)
  · have := C_X_contact contactBounds (j := H) (k := X) ⟨.inl rfl, rfl⟩ hb ha (by linarith)
    rw [contact_comm] at this; rw [← C_swap]; exact this
  · simp only [lam]; positivity
  · simp only [lam, ex, W, wt, sl]; linarith [hm_switch_low hb hc (by linarith)]
  · intro t ht
    have e1 := skew_le w (δ := (W H b - W M c) / 2) (Δ := 0.469)
      (by simp only [W, wt, sl]; linarith) (by simp only [W, wt, sl]; linarith)
    have e2 := skew_div hb ht.2 e1
    have e3 := curv_hm (K := W H b + W M c) (by simp only [W, wt, sl]; linarith)
      (by linarith [w.X0, w.Y0] : 1 ≤ contact (1 + c) (1 + a) + contact (1 + a) (1 + b)) ht.1 ht.2
    have F : 0.54 ≤ √(gramD t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) :=
      le_sqrt_of_sq_le (gram_mid w ht.1 ht.2)
    have e4 : (t - contact (1 + c) (1 + a) * contact (1 + a) (1 + b)) /
        √(gramD t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) ≤ 0.38 / 0.54 := by
      have : 0.5 * 0.5 ≤ contact (1 + c) (1 + a) * contact (1 + a) (1 + b) :=
        mul_le_mul w.X0 w.Y0 (by norm_num) (by linarith [w.X0])
      apply div_le_div₀ (by norm_num) (by linarith [ht.2]) (by norm_num) F
    simp only [eps]
    have : (0.589 : ℝ) * (0.38 / 0.54) ≤ 1.22 / 1.63 ^ 2 := by norm_num
    linarith
  · exact (gain_lt hb).trans (h3 a b c hL)

/-- The free side `HM` of `HHM`: (R3) decreases. -/
theorem freeHHM (hB : BelowSwitch H H M) (hM : FreeSide M H H) : FreeSide H H M := by
  intro a b c t hA
  have hL := hA.toLifts
  have ha := hL.h₁; have hb := hL.h₂; have hc := hL.h₃; have hs := hL.sum
  have w := two_mk hL
  refine free_of_switch hB (G := 0) hL ?_ ?_ ?_ ?_ le_rfl ?_ ?_ hA
  · have := C_HM_contact contactBounds ha hc (by linarith)
    rw [contact_comm] at this; rw [← C_swap]; exact this
  · rw [C_HH_eq]; exact CHH_contact contactBounds ha hb (by linarith)
  · simp only [lam]; positivity
  · simp only [lam, ex, W, wt, sl]; linarith [hm_switch_low hb hc (by linarith)]
  · intro t ht
    have d1 : 0 ≤ (W H b - W M c) / 2 := by simp only [W, wt, sl]; linarith
    have d2 : (W H b - W M c) / 2 ≤ 0.274 := by simp only [W, wt, sl]; linarith
    have e1 : (W H b - W M c) / 2 * (contact (1 + a) (1 + b) - contact (1 + c) (1 + a)) ≤
        0.274 * 0.13 := by
      have := w.dy
      have : contact (1 + a) (1 + b) - contact (1 + c) (1 + a) ≤ 0.13 := by
        linarith [le_abs_self (contact (1 + a) (1 + b) - contact (1 + c) (1 + a))]
      calc _ ≤ (W H b - W M c) / 2 * 0.13 := by gcongr
        _ ≤ _ := by gcongr
    have q : 0.37 ^ 2 ≤ (1 - t) ^ 2 := by gcongr; linarith [ht.2]
    have e2 : (W H b - W M c) / 2 * (contact (1 + a) (1 + b) - contact (1 + c) (1 + a)) /
        (1 - t) ^ 2 ≤ 0.274 * 0.13 / 0.37 ^ 2 :=
      div_le_div₀ (by norm_num) e1 (by norm_num) q
    have e3 := curv_hm (K := W H b + W M c) (by simp only [W, wt, sl]; linarith)
      (by linarith [w.X0, w.Y0] : 1 ≤ contact (1 + c) (1 + a) + contact (1 + a) (1 + b)) ht.1 ht.2
    have F : 0.54 ≤ √(gramD t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) :=
      le_sqrt_of_sq_le (gram_mid w ht.1 ht.2)
    have e4 : -((t - contact (1 + c) (1 + a) * contact (1 + a) (1 + b)) /
        √(gramD t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)))) ≤
        (0.63 ^ 2 - 0.26) / 0.54 := by
      have : contact (1 + c) (1 + a) * contact (1 + a) (1 + b) ≤ 0.63 * 0.63 :=
        mul_le_mul w.X1 w.Y1 (by linarith [w.Y0]) (by norm_num)
      rw [← neg_div]
      apply div_le_div₀ (by norm_num) (by linarith [ht.1]) (by norm_num) F
    simp only [eps]
    have : -((1.22 : ℝ) / 1.63 ^ 2) + 0.274 * 0.13 / 0.37 ^ 2
        + 0.589 * ((0.63 ^ 2 - 0.26) / 0.54) < 0 := by norm_num
    linarith
  · have hA3 := hM c a b _ (Adm.three ⟨hc, ha, hb, by linarith⟩)
    rw [← score_rot M H H] at hA3
    rw [zero_mul, zero_div]
    exact hA3

/-! ### The free side `MX` -/

section MX
variable {a b c X Y t : ℝ}

/-- `|δ d|/(1-t) ≤ .29 (.13)/.37` on `MX` -/
theorem skew_mx (w : Two a b c X Y) (ht : t ≤ 0.63) :
    |(W M b - W .X c) / 2 * (Y - X) / (1 - t)| ≤ 0.29 * 0.13 / 0.37 := by
  have ha := w.h₁; have hb := w.h₂; have hc := w.h₃; have hs := w.sum
  have h1 : |(W M b - W .X c) / 2| ≤ 0.29 := by
    simp only [W, wt, sl]; rw [abs_le]; constructor <;> linarith
  have h2 : |Y - X| ≤ 0.13 := by linarith [w.dy]
  rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
  apply div_le_div₀ (by norm_num) _ (by norm_num) (by linarith)
  exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)

/-- `K ≤ 1.817`, and `W_i ≥ 1.46` -/
theorem W_mx (w : Two a b c X Y) :
    1.46 ≤ W H a ∧ 1.57 ≤ W M b + W .X c ∧ W M b + W .X c ≤ 1.817 := by
  have ha := w.h₁; have hb := w.h₂; have hc := w.h₃; have hs := w.sum
  simp only [W, wt, sl]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- above the switch `.28` the derivative of `R` is negative -/
theorem gd_mx (w : Two a b c X Y) (h1 : X + Y - 1 ≤ t) (ht : t ≤ 0.63) :
    Gd H M .X a b c X Y t ≤ 0 := by
  obtain ⟨g1, g2, g3⟩ := W_mx w
  have g4 := (abs_le.1 (skew_mx w ht)).2
  have hv := w.v0
  unfold Gd
  have : (W M b + W .X c) * (X + Y) / (2 * (1 + t)) ≤ (W M b + W .X c) / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : (W M b + W .X c) * (X + Y) ≤ (W M b + W .X c) * (1 + t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  simp only [eps, zero_mul, sub_zero]
  norm_num at g4
  linarith

/-- the score on the active branch -/
noncomputable def Ra (a b c X Y t : ℝ) : ℝ :=
  Rb H M .X a b c X Y t - (W M b + W .X c - lam M .X b c * (1 + t) ^ (1 / 3 : ℝ)) * sgnAng t X Y

theorem lam_mx (w : Two a b c X Y) : 0 < lam M .X b c ∧
    lam M .X b c * 1.28 ^ (1 / 3 : ℝ) = W M b + W .X c := by
  obtain ⟨-, g2, -⟩ := W_mx w
  have : (0 : ℝ) < 1.28 ^ (1 / 3 : ℝ) := by positivity
  constructor
  · simp only [lam]; positivity
  · simp only [lam]; field_simp

/-- below the switch the edge weight is at most `K` -/
theorem edge_le (w : Two a b c X Y) (h0 : -1 < t) (ht : t ≤ 0.28) :
    0 ≤ lam M .X b c * (1 + t) ^ (1 / 3 : ℝ) ∧
      lam M .X b c * (1 + t) ^ (1 / 3 : ℝ) ≤ W M b + W .X c := by
  obtain ⟨l0, l1⟩ := lam_mx w
  have h0' : 0 ≤ 1 + t := by linarith
  refine ⟨by positivity, ?_⟩
  rw [← l1]; gcongr; linarith

/-- for `v ≤ t ≤ .28`, `F ∂ₜR ≤ -W_i + K/2 + |δ d|/(1-t) < 0` -/
theorem ra_anti (w : Two a b c X Y) {p q : ℝ} (hp : X + Y - 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ 0.28) :
    Ra a b c X Y q ≤ Ra a b c X Y p := by
  have hv := w.v0
  have key := Supported.le_of_deriv_nonneg (f := fun x => -Ra a b c X Y x)
    (f' := fun x => -(Gd H M .X a b c X Y x / √(gramD x X Y)
      - ((W M b + W .X c - lam M .X b c * (1 + x) ^ (1 / 3 : ℝ)) *
          ((1 + x + X + Y) / (2 * (1 + x)) / √(gramD x X Y))
        - lam M .X b c * ((1 + x) ^ (1 / 3 : ℝ) / (3 * (1 + x))) * sgnAng x X Y))) hpq
    (fun x hx => by
      have tr := Supported.tri_above w (by linarith : q ≤ 0.63) x ⟨hp.trans hx.1, hx.2⟩
      have p1 : 0 < 1 + x := by linarith [hx.1]
      have dp : HasDerivAt (fun x : ℝ => (1 + x) ^ (1 / 3 : ℝ)) ((1 + x) ^ (1 / 3 : ℝ) / (3 * (1 + x))) x := by
        have := ((hasDerivAt_id x).const_add 1).rpow_const (p := 1 / 3) (.inl p1.ne')
        refine this.congr_deriv ?_
        simp only [id]
        rw [rpow_sub_one p1.ne']; field_simp
      have := (rb_deriv H M .X a b c tr).sub
        (((dp.const_mul (lam M .X b c)).const_sub (W M b + W .X c)).mul (sgn_derivs tr).1)
      exact (this.congr_deriv (by ring)).fun_neg)
    (fun x hx => by
      have hx1 : X + Y - 1 ≤ x := hp.trans hx.1
      have hx2 : x ≤ 0.28 := hx.2.trans hq
      have tr := Supported.tri_above w (by linarith : q ≤ 0.63) x ⟨hx1, hx.2⟩
      have p1 : 0 < 1 + x := by linarith
      have F : 0 < √(gramD x X Y) := sqrt_pos.2 tr.pos
      obtain ⟨e0, e1⟩ := edge_le w (by linarith) hx2
      obtain ⟨g1, g2, g3⟩ := W_mx w
      have g4 := (abs_le.1 (skew_mx w (by linarith : x ≤ 0.63))).2
      have hβ : √(gramD x X Y) * sgnAng x X Y ≤ x - (X + Y - 1) := by
        rw [sgnArctan _ _ _ tr]
        have r0 : 0 ≤ rdot x X Y / √(gramD x X Y) :=
          div_nonneg (by unfold rdot; linarith) F.le
        have := arctan_le_self r0
        calc _ ≤ √(gramD x X Y) * (rdot x X Y / √(gramD x X Y)) := by gcongr
          _ = rdot x X Y := by field_simp
          _ = _ := by unfold rdot; ring
      have e : -(Gd H M .X a b c X Y x / √(gramD x X Y)
          - ((W M b + W .X c - lam M .X b c * (1 + x) ^ (1 / 3 : ℝ)) *
              ((1 + x + X + Y) / (2 * (1 + x)) / √(gramD x X Y))
            - lam M .X b c * ((1 + x) ^ (1 / 3 : ℝ) / (3 * (1 + x))) * sgnAng x X Y))
          = (W H a + (W M b + W .X c) / 2 - (W M b - W .X c) / 2 * (Y - X) / (1 - x)
            - lam M .X b c * (1 + x) ^ (1 / 3 : ℝ) * ((1 + x + X + Y) / (2 * (1 + x))
              + √(gramD x X Y) * sgnAng x X Y / (3 * (1 + x)))) / √(gramD x X Y) := by
        have p2 : 1 - x ≠ 0 := by linarith
        unfold Gd
        simp only [eps, zero_mul, sub_zero]
        field_simp
        ring
      rw [e]
      apply div_nonneg _ F.le
      have b1 : (1 + x + X + Y) / (2 * (1 + x)) + √(gramD x X Y) * sgnAng x X Y / (3 * (1 + x))
          ≤ 1 := by
        have : √(gramD x X Y) * sgnAng x X Y / (3 * (1 + x)) ≤ (x - (X + Y - 1)) / (3 * (1 + x)) := by
          gcongr
        refine (add_le_add_right this _).trans ?_
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
        nlinarith
      have b2 := mul_le_mul_of_nonneg_left b1 e0
      norm_num at g4
      linarith)
  linarith

/-- for `t < v` the same number times `L` bounds `R - R(v)` from below -/
theorem ra_below (w : Two a b c X Y) (h1 : t ≤ X + Y - 1) (h0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) : Ra a b c X Y (X + Y - 1) ≤ Ra a b c X Y t := by
  have hv0 := w.v0; have hv1 := w.v1
  obtain ⟨c1, c2, c3, c4, tr⟩ := Supported.below_cube trigLib w h1 h0 hh
  have seg := Supported.tri_below w h1 tr
  obtain ⟨g1, g2, g3⟩ := W_mx w
  have b0 : sgnAng (X + Y - 1) X Y = 0 := by
    rw [sgnArctan _ _ _ (Supported.tri_v w)]; unfold rdot; ring_nf; simp
  -- the skew term
  have sk := Supported.le_of_deriv_nonneg
    (f := fun x => -((W M b - W .X c) / 2 * (sgnAng Y x X - sgnAng X Y x)
      + 0.29 * 0.13 / 0.37 * (sgnAng X Y x + sgnAng Y x X)))
    (f' := fun x => (0.29 * 0.13 / 0.37 - (W M b - W .X c) / 2 * (Y - X) / (1 - x)) / √(gramD x X Y)) h1
    (fun x hx => by
      obtain ⟨-, d2, d3⟩ := sgn_derivs (seg x hx)
      have F : 0 < √(gramD x X Y) := sqrt_pos.2 (seg x hx).pos
      have p2 : 1 - x ≠ 0 := by linarith [hx.2]
      refine ((((d3.sub d2).const_mul ((W M b - W .X c) / 2)).add
        ((d2.add d3).const_mul (0.29 * 0.13 / 0.37))).fun_neg).congr_deriv ?_
      field_simp
      ring)
    (fun x hx => div_nonneg (by
      have := (abs_le.1 (skew_mx w (by linarith [hx.2] : x ≤ 0.63))).2
      linarith) (sqrt_nonneg _))
  have hL : ang t X Y - ang (X + Y - 1) X Y = sgnAng X Y t + sgnAng Y t X
      - (sgnAng X Y (X + Y - 1) + sgnAng Y (X + Y - 1) X) := by
    rw [ang_eq_sgn t X Y, ang_eq_sgn (X + Y - 1) X Y]
  rw [hL] at c1 c2
  obtain ⟨l0, -⟩ := lam_mx w
  have e1 := (edge_le w (by linarith : -1 < X + Y - 1) (by linarith)).2
  rw [show 1 + (X + Y - 1) = X + Y by ring] at e1
  have e2 := mul_nonneg l0.le c1
  have e3 := mul_le_mul_of_nonneg_right e1 c2
  have e4 := mul_nonneg (by norm_num at *; linarith :
    0 ≤ W H a - (W M b + W .X c) / 2 - 0.29 * 0.13 / 0.37) c2
  unfold Ra
  rw [Rb_sgn]
  simp only [b0, eps, zero_mul, mul_zero, add_zero, sub_zero]
  linarith

/-- The free side `MX` of `HMX`: the minimum is at contact. -/
theorem freeHMX (h3 : HMXThree) : FreeSide H M .X := by
  intro a b c t hA
  have hL := hA.toLifts
  have ha := hL.h₁; have hb := hL.h₂; have hc := hL.h₃; have hs := hL.sum
  have w := two_mk hL
  have hv0 := w.v0; have hv1 := w.v1
  have k1 : C .X H c a (contact (1 + c) (1 + a)) = 0 := by
    have := C_X_contact contactBounds (j := H) (k := .X) ⟨.inl rfl, rfl⟩ ha hc (by linarith)
    rw [contact_comm] at this; rw [← C_swap]; exact this
  have k2 : C H M a b (contact (1 + a) (1 + b)) = 0 :=
    C_HM_contact contactBounds ha hb (by linarith)
  obtain ⟨l0, l1⟩ := lam_mx w
  have h30 := h3 c a b ⟨hc, ha, hb, by linarith⟩
  rw [← score_rot .X H M] at h30
  have c1 := (contactBounds b c hb (by linarith) hc (by linarith)).2.2.2.2.1
  have c2 := (Supported.contact_free_le trigLib hL).2.2
  have t1 := hA.le₁
  have t0 := hA.lo₁
  have hh := hA.height
  rw [score_eq _ k1 k2] at h30 ⊢
  set X' := contact (1 + c) (1 + a)
  set Y' := contact (1 + a) (1 + b)
  set c₀ := contact (1 + b) (1 + c)
  have up : ∀ s, 0.28 ≤ s → C M .X b c s = 0 := by
    intro s hs
    unfold C; apply max_eq_right
    rw [← l1]; simp only [ex]
    have : lam M .X b c * 1.28 ^ (1 / 3 : ℝ) ≤ lam M .X b c * (1 + s) ^ (1 / 3 : ℝ) := by
      gcongr; linarith
    linarith
  have lo : ∀ s, -1 < s → s ≤ 0.28 → Rb H M .X a b c X' Y' s - C M .X b c s * sgnAng s X' Y'
      = Ra a b c X' Y' s := by
    intro s hs hs'
    have := (edge_le w hs hs').2
    unfold C Ra
    simp only [ex]
    rw [max_eq_left (by linarith)]
  have hi : ∀ s, 0.28 ≤ s → s ≤ c₀ → 0 ≤ Rb H M .X a b c X' Y' s := by
    intro s hs hs'
    have := Supported.le_of_deriv_nonneg (f := fun x => -Rb H M .X a b c X' Y' x)
      (f' := fun x => -(Gd H M .X a b c X' Y' x / √(gramD x X' Y'))) hs'
      (fun x hx => (rb_deriv H M .X a b c
        (tri_mid w (by linarith [hx.1]) (hx.2.trans c2))).fun_neg)
      (fun x hx => neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
        (gd_mx w (by linarith [hx.1]) (hx.2.trans c2)) (sqrt_nonneg _)))
    rw [up c₀ (by linarith)] at h30
    linarith
  rcases le_total 0.28 t with h | h
  · rw [up t h]; linarith [hi t h t1]
  · have h28 : 0 ≤ Ra a b c X' Y' 0.28 := by
      rw [← lo _ (by norm_num) le_rfl, up _ le_rfl]
      linarith [hi 0.28 le_rfl (by linarith)]
    rw [lo t t0 h]
    rcases le_total (X' + Y' - 1) t with g | g
    · exact h28.trans (ra_anti w g h le_rfl)
    · exact (h28.trans (ra_anti w le_rfl (by linarith) le_rfl)).trans (ra_below w g t0 hh)
end MX

end KeplerHand.Hex
#print axioms KeplerHand.Hex.freeHMX
#print axioms KeplerHand.Hex.freeHHM
#print axioms KeplerHand.Hex.freeXHM
#print axioms KeplerHand.Hex.freeMHX
