module

public import KeplerHand.HexHHM.S5a

/-! Chapter 8, Section 5: the sign of (R9) on the enlarged domain
`.5 ≤ t ≤ .63`, `-.207 ≤ Y ≤ X`, `-.106 ≤ X ≤ .37`. -/

@[expose] public section

open Real Set
namespace KeplerHand.HexHHM.S5

/-- `g = (e - d) / (2 (1 - X))` -/
noncomputable def gg (t X Y : ℝ) : ℝ := ((1 - t) - (X - Y)) / (2 * (1 - X))

/-- The middle expression of (R9), with `λ_x, λ_y, K` as arguments. -/
noncomputable def R9 (lx ly K t X Y : ℝ) : ℝ :=
  lx * (1 + X) ^ (1 / 3 : ℝ) * (1 - (ll t X Y / 2 - Vd t X Y / 3) / (1 + X))
    - ly * (1 + Y) ^ (1 / 3 : ℝ) * (1 - gg t X Y) - K * gg t X Y + 0.589 * Fd t X Y

/-- The enlarged domain. -/
structure Dom (t X Y : ℝ) : Prop where
  ht : 0.5 ≤ t
  ht' : t ≤ 0.63
  hY : -0.207 ≤ Y
  hYX : Y ≤ X
  hX : -0.106 ≤ X
  hX' : X ≤ 0.37

theorem Dom.F {t X Y : ℝ} (h : Dom t X Y) : 0.57 < Fd t X Y :=
  box_F h.ht h.ht' (by linarith [h.hX]) h.hX' h.hY (h.hYX.trans h.hX')

theorem arctan_ge_half {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1.89) : z / 2 ≤ arctan z := by
  have e : (0.945 : ℝ) ≤ arctan 1.89 := by num_bound
  have := arctan_concave.2 (mem_Ici.2 (le_refl (0:ℝ))) (mem_Ici.2 (by norm_num : (0:ℝ) ≤ 1.89))
    (show 0 ≤ 1 - z / 1.89 by rw [sub_nonneg, div_le_one (by norm_num)]; exact h1)
    (show 0 ≤ z / 1.89 from div_nonneg h0 (by norm_num)) (by ring)
  simp only [smul_eq_mul, arctan_zero, mul_zero, zero_add] at this
  rw [div_mul_cancel₀ _ (by norm_num)] at this
  refine le_trans ?_ this
  calc z / 2 = z / 1.89 * 0.945 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e (div_nonneg h0 (by norm_num))

/-- cube roots -/
theorem cube_rt {x : ℝ} (hx : 0 < x) : 0 < x ^ (1 / 3 : ℝ) ∧ (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  refine ⟨Real.rpow_pos_of_pos hx _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

theorem gg_bounds {t X Y : ℝ} (h : Dom t X Y) : -0.165 < gg t X Y ∧ 0 < 1 - gg t X Y := by
  have h1 : 0 < 2 * (1 - X) := by linarith [h.hX']
  unfold gg
  constructor
  · rw [lt_div_iff₀ h1]; linarith [h.ht', h.hY, h.hX']
  · rw [sub_pos, div_lt_one h1]; linarith [h.ht, h.hYX, h.hX, h.hX', h.hY]

/-- "The worst lifts for (R9) are `a = b = 0, c = .26`." -/
theorem worst_lifts {a b c t X Y : ℝ} (hl : Lifts a b c) (h : Dom t X Y) :
    R9 2.25 2.315 2.9876 t X Y ≤ R9 (lamHM b a) (lamHM c a) (KHH b c) t X Y := by
  obtain ⟨g1, g2⟩ := gg_bounds h
  have hF := h.F
  have x0 : 0 < 1 + X := by linarith [h.hX]
  have y0 : 0 < 1 + Y := by linarith [h.hY]
  obtain ⟨A0, A3⟩ := cube_rt x0
  obtain ⟨B0, B3⟩ := cube_rt y0
  have BA : (1 + Y) ^ (1 / 3 : ℝ) ≤ (1 + X) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow y0.le (by linarith [h.hYX]) (by norm_num)
  have A1 : 0.96 ≤ (1 + X) ^ (1 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) A0.le ?_
    rw [A3]; norm_num; linarith [h.hX]
  have B1 : 0.9 ≤ (1 + Y) ^ (1 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) B0.le ?_
    rw [B3]; norm_num; linarith [h.hY]
  have l0 : 0 < ll t X Y := by unfold ll; linarith [h.ht', h.hYX]
  have l1 : ll t X Y < 0.787 * (1 + X) := by unfold ll; linarith [h.ht, h.hY, h.hX']
  have l2 : ll t X Y / Fd t X Y ≤ 1.89 := by
    rw [div_le_iff₀ (by linarith)]; unfold ll; linarith [h.ht, h.hY, h.hX']
  have V1 : ll t X Y / 2 ≤ Vd t X Y := by
    have := arctan_ge_half (div_nonneg l0.le (by linarith)) l2
    unfold Vd
    have k := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ Fd t X Y)
    refine le_trans (le_of_eq ?_) k
    field_simp
  have P1 : 0.73 ≤ 1 - (ll t X Y / 2 - Vd t X Y / 3) / (1 + X) := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ x0]; linarith
  unfold R9 lamHM KHH
  generalize (1 + X) ^ (1 / 3 : ℝ) = A at *
  generalize (1 + Y) ^ (1 / 3 : ℝ) = B at *
  generalize gg t X Y = g at *
  generalize 1 - (ll t X Y / 2 - Vd t X Y / 3) / (1 + X) = p at *
  obtain ⟨ha, hb, hc, hs⟩ := hl
  -- `P = A p`, `Q = B (1 - g)`
  have P : 0.73 * A ≤ A * p := by nlinarith
  have Q0 : 0 < B * (1 - g) := mul_pos B0 g2
  have Q1 : B * (1 - g) ≤ 1.165 * A := by nlinarith
  -- the coefficient of `c` is negative
  have c1 : 0 ≤ 0.25 * (B * (1 - g)) + 0.26 * g := by
    rcases le_total 0 g with h | h
    · nlinarith
    · nlinarith
  -- it is smaller than that of `b` and than that of `a`
  have c2 : 0 ≤ 0.25 * (A * p) + 0.25 * (B * (1 - g)) := by nlinarith
  have c3 : 0 ≤ 0.45 * (A * p) - 0.20 * (B * (1 - g)) + 0.26 * g := by nlinarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ 0.26 - (a + b + c)) c1, mul_nonneg hb c2,
    mul_nonneg ha c3]

/-- (R9) at the worst lifts times `2 (1-X) D₁`, with the tangent in `Y` at `Y = X`. -/
noncomputable def Glow (t X Y : ℝ) : ℝ :=
  2.25 * (1 - X) * (2 + 2 * X - ll t X Y + 2 * Vd t X Y / 3)
    - 2.315 * (2 * (1 - X ^ 2) - (1 + X) * (1 - t)
        - (X - Y) * ((2 * (1 - X) - (1 - t)) / 3 - (1 + X)))
    + 1.178 * (1 - X) * Fd t X Y * D1 X - 2.9876 * ((1 - t) - (X - Y)) * D1 X

/-- "Replace this factor by its upper tangent at `Y = X`", and the multiplication by
`2 (1-X) D₁`. -/
theorem tangent_Y {t X Y : ℝ} (h : Dom t X Y) :
    Glow t X Y ≤ R9 2.25 2.315 2.9876 t X Y * (2 * (1 - X) * D1 X) := by
  have x0 : 0 < 1 + X := by linarith [h.hX]
  have y0 : 0 < 1 + Y := by linarith [h.hY]
  have x1 : 0 < 1 - X := by linarith [h.hX']
  obtain ⟨A0, A3⟩ := cube_rt x0
  obtain ⟨B0, B3⟩ := cube_rt y0
  have hD : D1 X = ((1 + X) ^ (1 / 3 : ℝ)) ^ 2 := by
    unfold D1; rw [← Real.rpow_natCast, ← Real.rpow_mul x0.le]; norm_num
  have g2 := (gg_bounds h).2
  have g3 : (1 - gg t X Y) * (2 * (1 - X)) = 1 + t - X - Y := by unfold gg; field_simp; ring
  have g4 : gg t X Y * (2 * (1 - X)) = (1 - t) - (X - Y) := by unfold gg; field_simp
  have hY := h.hY
  have hYX := h.hYX
  have ht := h.ht
  have hX' := h.hX'
  unfold Glow R9
  rw [hD]
  generalize gg t X Y = g at *
  generalize Vd t X Y = V at *
  generalize Fd t X Y = F at *
  generalize ll t X Y = l at *
  generalize (1 + X) ^ (1 / 3 : ℝ) = A at *
  generalize (1 + Y) ^ (1 / 3 : ℝ) = B at *
  -- the tangent of the cube root
  have T : 3 * A ^ 2 * B ≤ 3 * (1 + X) - (X - Y) := by
    have : 3 * A ^ 2 * B ≤ 2 * A ^ 3 + B ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (A - B)) (by linarith : 0 ≤ 2 * A + B)]
    rw [A3, B3] at this; linarith
  have e1 : A * (1 - (l / 2 - V / 3) / (1 + X)) * (2 * (1 - X) * A ^ 2)
      = (1 - X) * (2 + 2 * X - l + 2 * V / 3) := by
    have : A * (1 - (l / 2 - V / 3) / (1 + X)) * (2 * (1 - X) * A ^ 2)
      = A ^ 3 * (1 - (l / 2 - V / 3) / (1 + X)) * (2 * (1 - X)) := by ring
    rw [this, A3]; field_simp; ring
  have e2 : B * (1 - g) * (2 * (1 - X) * A ^ 2) = A ^ 2 * B * (1 + t - X - Y) := by
    rw [← g3]; ring
  have e3 : g * (2 * (1 - X) * A ^ 2) = ((1 - t) - (X - Y)) * A ^ 2 := by rw [← g4]; ring
  have k : A ^ 2 * B * (1 + t - X - Y) ≤ 2 * (1 - X ^ 2) - (1 + X) * (1 - t)
        - (X - Y) * ((2 * (1 - X) - (1 - t)) / 3 - (1 + X)) := by
    have := mul_le_mul_of_nonneg_right T (by linarith : 0 ≤ 1 + t - X - Y)
    nlinarith [sq_nonneg (X - Y)]
  have eq : (2.25 * A * (1 - (l / 2 - V / 3) / (1 + X)) - 2.315 * B * (1 - g) - 2.9876 * g
      + 0.589 * F) * (2 * (1 - X) * A ^ 2)
      = 2.25 * (A * (1 - (l / 2 - V / 3) / (1 + X)) * (2 * (1 - X) * A ^ 2))
        - 2.315 * (B * (1 - g) * (2 * (1 - X) * A ^ 2)) - 2.9876 * (g * (2 * (1 - X) * A ^ 2))
        + 1.178 * (1 - X) * F * A ^ 2 := by ring
  rw [eq, e1, e2, e3]
  linarith

theorem D1_pos {X : ℝ} (h : -1 < X) : 0 < D1 X := Real.rpow_pos_of_pos (by linarith) _

theorem Glow_concave_t {X Y : ℝ} (hY : -0.207 ≤ Y) (hYX : Y ≤ X) (hX : -0.106 ≤ X) (hX' : X ≤ 0.37) :
    ConcaveOn ℝ (Icc 0.5 0.63) fun t => Glow t X Y := by
  have hV := V_concave_t (X := X) (Y := Y) (by linarith) hX' hY hYX
  have hF := F_concave_t (X := X) (Y := Y) (by linarith) hX' hY (hYX.trans hX')
  have hD := D1_pos (X := X) (by linarith)
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have v := hV.2 hx hy ha hb hab
  have f := hF.2 hx hy ha hb hab
  simp only [smul_eq_mul] at *
  have v' := mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ 1.5 * (1 - X))
  have f' := mul_le_mul_of_nonneg_left f (mul_nonneg (by linarith : 0 ≤ 1.178 * (1 - X)) hD.le)
  unfold Glow ll
  have : b = 1 - a := by linarith
  subst this
  linarith

theorem Glow_concave_Y {t X : ℝ} (ht : 0.5 ≤ t) (ht' : t ≤ 0.63) (hX : -0.106 ≤ X) (hX' : X ≤ 0.37) :
    ConcaveOn ℝ (Icc (-0.207) X) fun Y => Glow t X Y := by
  have hV := V_concave_Y (t := t) (X := X) ht ht' (by linarith) hX'
  have hF := F_concave_Y (t := t) (X := X) ht ht' (by linarith) hX'
  have hD := D1_pos (X := X) (by linarith)
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have v := hV.2 hx hy ha hb hab
  have f := hF.2 hx hy ha hb hab
  simp only [smul_eq_mul] at *
  have v' := mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ 1.5 * (1 - X))
  have f' := mul_le_mul_of_nonneg_left f (mul_nonneg (by linarith : 0 ≤ 1.178 * (1 - X)) hD.le)
  unfold Glow ll
  have : b = 1 - a := by linarith
  subst this
  linarith

/-- "Insert the indicated chords and tangent": the final `.009` covers a negative `e - d`. -/
theorem cub_le {t X Y F V : ℝ} (h : Dom t X Y) (hF0 : 0 ≤ F) (hF : F ≤ Fd t X Y)
    (hV : V ≤ Vd t X Y) : cub t X Y F V (Dlow X) (Dup X) ≤ Glow t X Y := by
  have hX := h.hX
  have hX' := h.hX'
  have mem : X ∈ Icc (-0.106 : ℝ) 0.37 := ⟨h.hX, h.hX'⟩
  have d1 := Dlow_le mem
  have d2 := D1_le (X := X) (by linarith)
  have d3 := Dup_sub mem
  have d0 : 0 ≤ D1 X := (D1_pos (by linarith)).le
  have v' := mul_le_mul_of_nonneg_left hV (by linarith : 0 ≤ 1.5 * (1 - X))
  have f' : F * Dlow X ≤ Fd t X Y * D1 X :=
    (mul_le_mul_of_nonneg_left d1 hF0).trans (mul_le_mul_of_nonneg_right hF d0)
  have f'' := mul_le_mul_of_nonneg_left f' (by linarith : 0 ≤ 1.178 * (1 - X))
  have k : ((1 - t) - (X - Y)) * (D1 X - Dup X) ≤ 0.207 * 0.014 := by
    have := h.ht'; have := h.hY
    nlinarith
  unfold cub Glow
  linarith

theorem ch_nonneg {l r X : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hX : X ∈ Icc (-0.106 : ℝ) 0.37) :
    0 ≤ ch l r X := by
  obtain ⟨h1, h2⟩ := hX
  have a : 0 ≤ (X + 0.106) / 0.476 := div_nonneg (by linarith) (by norm_num)
  have b : (X + 0.106) / 0.476 ≤ 1 := (div_le_one (by norm_num)).2 (by linarith)
  unfold ch
  nlinarith [mul_nonneg hr a, mul_nonneg hl (sub_nonneg.2 b)]

theorem Glow_diag {t X : ℝ} (ht : t = 0.5 ∨ t = 0.63) (hX : X ∈ Icc (-0.106 : ℝ) 0.37) :
    0 < Glow t X X := by
  obtain ⟨h1, h2⟩ := id hX
  rcases ht with rfl | rfl
  · have T := table_50_diag
    refine lt_of_lt_of_le ?_ (cub_le (F := ch 0.8595 0.7830 X) (V := ch 0.4528 0.4449 X)
      ⟨by norm_num, by norm_num, by linarith, le_rfl, h1, h2⟩ (ch_nonneg (by norm_num) (by norm_num) hX)
      (chord (F_concave_diag (by norm_num) (by norm_num)) T.1 T.2.1 hX)
      (chord (V_concave_diag (by norm_num) (by norm_num)) T.2.2.1 T.2.2.2 hX))
    exact lt_of_lt_of_le (by norm_num) (cubic_50_diag hX)
  · have T := table_63_diag
    refine lt_of_lt_of_le ?_ (cub_le (F := ch 0.7712 0.7083 X) (V := ch 0.3449 0.3409 X)
      ⟨by norm_num, by norm_num, by linarith, le_rfl, h1, h2⟩ (ch_nonneg (by norm_num) (by norm_num) hX)
      (chord (F_concave_diag (by norm_num) (by norm_num)) T.1 T.2.1 hX)
      (chord (V_concave_diag (by norm_num) (by norm_num)) T.2.2.1 T.2.2.2 hX))
    exact lt_of_lt_of_le (by norm_num) (cubic_63_diag hX)

theorem Glow_low {t X : ℝ} (ht : t = 0.5 ∨ t = 0.63) (hX : X ∈ Icc (-0.106 : ℝ) 0.37) :
    0 < Glow t X (-0.207) := by
  obtain ⟨h1, h2⟩ := id hX
  rcases ht with rfl | rfl
  · have T := table_50_low
    refine lt_of_lt_of_le ?_ (cub_le (F := ch 0.8472 0.7026 X) (V := ch 0.5227 0.6975 X)
      ⟨by norm_num, by norm_num, le_rfl, by linarith, h1, h2⟩ (ch_nonneg (by norm_num) (by norm_num) hX)
      (chord (F_concave_low (by norm_num) (by norm_num)) T.1 T.2.1 hX)
      (chord (V_concave_low (by norm_num) (by norm_num)) T.2.2.1 T.2.2.2 hX))
    exact lt_of_lt_of_le (by norm_num) (cubic_50_low hX)
  · have T := table_63_low
    refine lt_of_lt_of_le ?_ (cub_le (F := ch 0.7593 0.5717 X) (V := ch 0.4215 0.5875 X)
      ⟨by norm_num, by norm_num, le_rfl, by linarith, h1, h2⟩ (ch_nonneg (by norm_num) (by norm_num) hX)
      (chord (F_concave_low (by norm_num) (by norm_num)) T.1 T.2.1 hX)
      (chord (V_concave_low (by norm_num) (by norm_num)) T.2.2.1 T.2.2.2 hX))
    exact lt_of_lt_of_le (by norm_num) (cubic_63_low hX)

theorem Glow_pos {t X Y : ℝ} (h : Dom t X Y) : 0 < Glow t X Y := by
  have mem : X ∈ Icc (-0.106 : ℝ) 0.37 := ⟨h.hX, h.hX'⟩
  have hx : -0.207 ≤ X := by linarith [h.hX]
  have key : ∀ t : ℝ, t = 0.5 ∨ t = 0.63 → 0 < Glow t X Y := by
    intro t ht
    have b1 : 0.5 ≤ t := by rcases ht with h | h <;> rw [h] <;> norm_num
    have b2 : t ≤ 0.63 := by rcases ht with h | h <;> rw [h] <;> norm_num
    exact (lt_min (Glow_low ht mem) (Glow_diag ht mem)).trans_le
      ((Glow_concave_Y b1 b2 h.hX h.hX').min_le_of_mem_Icc ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ ⟨h.hY, h.hYX⟩)
  exact (lt_min (key _ (Or.inl rfl)) (key _ (Or.inr rfl))).trans_le
    ((Glow_concave_t h.hY h.hYX h.hX h.hX').min_le_of_mem_Icc ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩ ⟨h.ht, h.ht'⟩)

/-- the sign in (R9) -/
theorem R9_pos {a b c t X Y : ℝ} (hl : Lifts a b c) (h : Dom t X Y) :
    0 < R9 (lamHM b a) (lamHM c a) (KHH b c) t X Y := by
  refine lt_of_lt_of_le ?_ (worst_lifts hl h)
  have h1 := (Glow_pos h).trans_le (tangent_Y h)
  have : 0 < 2 * (1 - X) * D1 X :=
    mul_pos (by linarith [h.hX']) (D1_pos (by linarith [h.hX]))
  exact (mul_pos_iff_of_pos_right this).1 h1

end KeplerHand.HexHHM.S5
