module

public import KeplerHand.HexHHM.S5b
public import KeplerHand.Circle

/-! Chapter 8, Section 5: the range of the dots, the derivative (R9), and `h = .63`. -/

@[expose] public section

open Real Set Filter Topology
namespace KeplerHand.HexHHM.S5

/-- The larger of the two `HM` dots: `X ≥ 1 - p - √(p (p - .185)) > -.106`. -/
theorem larger_dot {t X Y : ℝ} (ht : t ≤ 0.63) (hX : X < 1) (hYX : Y ≤ X)
    (hh : HeightGe 0.63 t X Y) : -0.106 < X ∧ -1 < t ∧ -1 < X ∧ -1 < Y := by
  obtain ⟨h, z, x, y, h0, h1, hc, rfl, rfl, rfl⟩ := circleExists 0.63 t X Y (by norm_num)
    (by norm_num) (by linarith) hX (by linarith) hh
  have hp : 0 < h := by linarith
  refine ⟨?_, circT_gt hp h1 z, circT_gt hp h1 x, circT_gt hp h1 y⟩
  obtain ⟨p, hpd⟩ : ∃ p, p = 1 - h ^ 2 := ⟨_, rfl⟩
  have p1 : p ≤ 0.6031 := by rw [hpd]; nlinarith
  have p0 : 0 < p := by rw [hpd]; nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = p * |cos (x + y)| := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have hz : cos z = sin (x + y) := by
    rw [← cos_pi_div_two_sub]; congr 1; linarith [hc.2.2.2]
  have w2 : w ^ 2 ≤ p ^ 2 - 0.185 * p := by
    have e : w ^ 2 = p ^ 2 * cos (x + y) ^ 2 := by rw [hw, mul_pow, sq_abs]
    unfold circT at ht
    rw [hz, ← hpd] at ht
    rw [e, cos_sq']
    nlinarith
  -- the average of the two dots
  have av : circT h x + circT h y ≥ 2 * (1 - p - w) := by
    have e : circT h x + circT h y = 2 * (1 - p) - 2 * p * (cos (x + y) * cos (x - y)) := by
      unfold circT; rw [← hpd, cos_add, cos_sub]
      have a := sin_sq_add_cos_sq x
      have b := sin_sq_add_cos_sq y
      linear_combination (-2 * p * sin y ^ 2) * a - (2 * p * (1 - cos x ^ 2)) * b
    have k : cos (x + y) * cos (x - y) ≤ |cos (x + y)| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    rw [e, hw]; nlinarith
  have : w < 1.106 - p := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) (w2.trans_lt ?_)
    nlinarith
  linarith

/-- on the active branch `X < .37` -/
theorem active_le {b a X : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hab : a + b ≤ 0.26) (hX : -1 < X)
    (h : Active b a X) : X ≤ 0.37 := by
  obtain ⟨A0, A3⟩ := cube_rt (by linarith : 0 < 1 + X)
  unfold Active lamHM KHM at h
  generalize (1 + X) ^ (1 / 3 : ℝ) = A at *
  have : A ≤ 1.1103 := by
    by_contra hh; push Not at hh
    nlinarith
  have : A ^ 3 ≤ 1.1103 ^ 3 := pow_le_pow_left₀ A0.le this 3
  norm_num at this; linarith

/-- `HH` in contact is on the bare branch (Chapter 3: `T < contact`) -/
theorem contact_bare {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c ≤ 0.26) :
    FHH b c (contact (1 + b) (1 + c)) = KHH b c := by
  have h1 := (contactBounds b c hb (by linarith) hc (by linarith)).1
  obtain ⟨y, hy⟩ : ∃ y, y = (b + c) / 2 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; linarith
  have y1 : y ≤ 0.13 := by rw [hy]; linarith
  have h2 : 1.5 + y - 1.5 * y ^ 2 ≤ 1 + contact (1 + b) (1 + c) := by
    rw [hy]; nlinarith [sq_nonneg (b - c)]
  have hK : KHH b c = 2.92 + 0.52 * y := by unfold KHH; rw [hy]; ring
  have p : ((2.92 + 0.52 * y) / 2.66) ^ 4 ≤ 1.5 + y - 1.5 * y ^ 2 := by
    -- the difference is convex in `y`, so it lies below its chord
    have e2 : y ^ 2 ≤ 0.13 * y := by nlinarith
    have e3 : y ^ 3 ≤ 0.13 ^ 2 * y := by nlinarith [mul_le_mul_of_nonneg_left e2 y0]
    have e4 : y ^ 4 ≤ 0.13 ^ 3 * y := by nlinarith [mul_le_mul_of_nonneg_left e3 y0]
    ring_nf; ring_nf at e2 e3 e4
    linarith
  unfold FHH
  refine min_eq_left ?_
  rw [hK, ← div_le_iff₀' (by norm_num)]
  calc (2.92 + 0.52 * y) / 2.66 = (((2.92 + 0.52 * y) / 2.66) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (p.trans h2) (by norm_num)

/-- the score as a function of `X`, on the active branch -/
noncomputable def mm (a b c t Y X : ℝ) : ℝ :=
  base a b c + (KHH b c * sgnAng t X Y - 0.325 * t)
    + (lamHM b a * (1 + X) ^ (1 / 3 : ℝ) * sgnAng X Y t + 0.589 * X)
    + (lamHM c a * (1 + Y) ^ (1 / 3 : ℝ) * sgnAng Y t X + 0.589 * Y)

/-- (R9), the formula for `F ∂_X R` -/
theorem deriv_R9 {a b c t X Y : ℝ} (hT : TriDots t X Y) :
    HasDerivAt (mm a b c t Y) (R9 (lamHM b a) (lamHM c a) (KHH b c) t X Y / Fd t X Y) X := by
  have hF : 0 < Fd t X Y := hT.sqrt_pos
  have x0 : 0 < 1 + X := by linarith [hT.lo₂]
  have x1 : 0 < 1 - X := by linarith [hT.hi₂]
  have d1 := sgnDeriv (fun _ => t) (fun x => x) (fun _ => Y) 0 1 0 X (hasDerivAt_const _ _)
    (hasDerivAt_id X) (hasDerivAt_const _ _) hT
  have d2 := sgnDeriv (fun x => x) (fun _ => Y) (fun _ => t) 1 0 0 X (hasDerivAt_id X)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) hT.rot
  have d3 := sgnDeriv (fun _ => Y) (fun _ => t) (fun x => x) 0 0 1 X (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) (hasDerivAt_id X) hT.rot.rot
  have d4 : HasDerivAt (fun x : ℝ => (1 + x) ^ (1 / 3 : ℝ))
      ((1 + X) ^ (1 / 3 : ℝ) / (3 * (1 + X))) X := by
    have := ((hasDerivAt_id X).const_add 1).rpow_const (p := 1 / 3) (Or.inl x0.ne')
    refine this.congr_deriv ?_
    simp only [id]
    rw [Real.rpow_sub x0, Real.rpow_one]; field_simp
  have hs : sgnAng X Y t = arctan (ll t X Y / Fd t X Y) := by
    rw [sgnArctan _ _ _ hT.rot, gramD_rot]
    congr 2; unfold rdot ll; ring
  have e2 : √(gramD X Y t) = Fd t X Y := by unfold Fd; rw [gramD_rot]
  have e3 : √(gramD Y t X) = Fd t X Y := by unfold Fd; rw [gramD_rot, gramD_rot]
  have := ((((d1.const_mul (KHH b c)).sub_const (0.325 * t)).const_add (base a b c)).add
    (((d4.const_mul (lamHM b a)).mul d2).add ((hasDerivAt_id X).const_mul 0.589))).add
    ((d3.const_mul (lamHM c a * (1 + Y) ^ (1 / 3 : ℝ))).add_const (0.589 * Y))
  refine this.congr_deriv ?_
  rw [e2, e3, show √(gramD t X Y) = Fd t X Y from rfl, hs]
  unfold R9 gg Vd
  generalize arctan (ll t X Y / Fd t X Y) = β
  unfold ll
  generalize Fd t X Y = F at *
  generalize (1 + X) ^ (1 / 3 : ℝ) = A
  generalize (1 + Y) ^ (1 / 3 : ℝ) = B
  field_simp
  ring

/-- "If `h > .63`, a small decrease in `X` at fixed `Y, t` is feasible. Thus (R9) implies the
assertion." The case `Y ≤ X`. -/
theorem section5_aux {a b c t X Y : ℝ} (hl : Lifts a b c) (hm : IsMin a b c t X Y)
    (ht : t = contact (1 + b) (1 + c)) (aX : Active b a X) (aY : Active c a Y) (hYX : Y ≤ X) :
    2 * 0.63 ^ 2 * ((1 - t) * (1 - X) * (1 - Y)) = (1 - 0.63 ^ 2) * gramD t X Y := by
  obtain ⟨hf, hmin⟩ := hm
  obtain ⟨ha, hb, hc, hs⟩ := id hl
  have t1 : t ≤ 0.63 := by rw [ht]; exact (contactSmall b c hb hc (by linarith)).2
  have t0 : 0.5 ≤ t := by
    rw [ht]; exact (contactBounds b c hb (by linarith) hc (by linarith)).2.2.2.2.1
  have X1 : X ≤ 0.63 := hf.hX.trans (contactSmall b a hb ha (by linarith)).2
  obtain ⟨x0, lt, lX, lY⟩ := larger_dot t1 (by linarith) hYX hf.height
  have X2 := active_le hb ha (by linarith) lX aX
  obtain ⟨hT, -, -, -, -, yl, -⟩ := height63 t X Y (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) hf.height
  have hD : Dom t X Y := ⟨t0, t1, by linarith, hYX, x0.le, X2⟩
  refine le_antisymm hf.height.2 (le_of_not_gt fun hlt => ?_)
  have hd := deriv_R9 (a := a) (b := b) (c := c) hT
  have hpos : 0 < R9 (lamHM b a) (lamHM c a) (KHH b c) t X Y / Fd t X Y :=
    div_pos (R9_pos hl hD) hT.sqrt_pos
  -- on the left of `X` the score is the smooth expression
  have hscore : ∀ x, -1 < x → x ≤ X → score a b c t x Y = mm a b c t Y x := by
    intro x h1 h2
    have f1 : FHH b c t = KHH b c := by rw [ht]; exact contact_bare hb hc (by linarith)
    have l1 : 0 ≤ lamHM b a := by unfold lamHM; positivity
    have f2 : FHM b a x = lamHM b a * (1 + x) ^ (1 / 3 : ℝ) :=
      min_eq_right ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith)
        (by norm_num)) l1).trans aX)
    have f3 : FHM c a Y = lamHM c a * (1 + Y) ^ (1 / 3 : ℝ) := min_eq_right aY
    unfold score mm; rw [f1, f2, f3]
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
  have hsl' : ∀ᶠ x in 𝓝[<] X, 0 < slope (mm a b c t Y) X x :=
    hsl.filter_mono (nhdsWithin_mono X (s := Iio X) (t := {X}ᶜ) fun x hx => ne_of_lt hx)
  have c1 : Continuous fun x => gramD t x Y := by unfold gramD; fun_prop
  have e1 : ∀ᶠ x in 𝓝[<] X, 0 < gramD t x Y :=
    (c1.continuousAt.eventually (lt_mem_nhds hf.height.1)).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ x in 𝓝[<] X, 2 * 0.63 ^ 2 * ((1 - t) * (1 - x) * (1 - Y))
      < (1 - 0.63 ^ 2) * gramD t x Y := by
    have := ((by fun_prop : Continuous fun x : ℝ => 2 * 0.63 ^ 2 * ((1 - t) * (1 - x) * (1 - Y))).continuousAt
      (x := X)).eventually_lt ((c1.const_mul (1 - 0.63 ^ 2)).continuousAt (x := X)) hlt
    exact this.filter_mono nhdsWithin_le_nhds
  have e3 : ∀ᶠ x in 𝓝[<] X, -1 < x :=
    (lt_mem_nhds lX).filter_mono nhdsWithin_le_nhds
  have e4 : ∀ᶠ x in 𝓝[<] X, x < X := self_mem_nhdsWithin
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := (hsl'.and (e1.and (e2.and (e3.and e4)))).exists
  have k := hmin t x Y ⟨hf.ht, h5.le.trans hf.hX, hf.hY, h2, h3.le⟩
  rw [hscore X lX le_rfl, hscore x h4 h5.le] at k
  rw [slope_def_field] at h1
  exact absurd h1 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 k) (by linarith)))

end S5

/-- **Section 5.** -/
theorem section5 : Section5 := by
  intro a b c t X Y hl hm ht _ _ aX aY
  rcases le_total Y X with h | h
  · exact S5.section5_aux hl hm ht aX aY h
  · have := S5.section5_aux hl.swap hm.swap (by rw [contact_comm]; exact ht) aY aX h
    rw [gramD_swap] at this
    rw [← this]; ring

end KeplerHand.HexHHM
