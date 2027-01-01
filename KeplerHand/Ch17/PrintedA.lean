module

public import KeplerHand.Ch17.ChordRayA

/-! Section 17.3 "The chord and the other ray": the printed steps that the main proof keeps inside
other proofs, uses in a slightly different form, or does not need. Here `l = λ`, `c = 16/27`,
`K = 11/27`, `Dom l X Y` is the square `[.5,.63]²` with `0 ≤ λ ≤ .6`, primes are `Y` derivatives. -/

@[expose] public section

namespace KeplerHand.Ch17PrintedA
open Real Set KeplerHand.Ch17 KeplerHand.Long

variable {l X Y : ℝ}

/-- "the two regions just considered": `Y ≤ X`, and the line `X = .5` -/
def Reg (X Y : ℝ) : Prop := Y ≤ X ∨ X = 1 / 2

/-! ### `H`, `D`, `Z` -/

/-- "`max{.63(K-.25), .1(.63²+.193)} < .1`" -/
theorem max_lt_tenth :
    max (63 / 100 * (11 / 27 - 25 / 100)) (1 / 10 * ((63 / 100) ^ 2 + 193 / 1000)) < (1 / 10 : ℝ) := by
  apply max_lt <;> norm_num

/-- `(1-X²)Y ≥ .30155` -/
theorem num_first (h : Dom l X Y) : 30155 / 100000 ≤ (1 - X ^ 2) * Y := by
  have : 6031 / 10000 ≤ 1 - X ^ 2 := by nlinarith [h.X0, h.X1]
  nlinarith [h.Y0]

/-- the second summand of the numerator is at least minus the printed maximum -/
theorem num_second (h : Dom l X Y) :
    -max (63 / 100 * (11 / 27 - 25 / 100)) (1 / 10 * ((63 / 100) ^ 2 + 193 / 1000)) ≤
      (l - X) * (tl l X Y - X * Y) := by
  have hXY : 1 / 4 ≤ X * Y := by nlinarith [h.X0, h.Y0]
  have hXY' : X * Y ≤ 3969 / 10000 := by nlinarith [h.X0, h.Y0, h.X1, h.Y1]
  have t1 := t_hi h; have t2 := t_lo h; have := h.l1; have := h.X1; have := h.X0; have := h.l0
  rcases le_total l X with hl | hl
  · refine (neg_le_neg (le_max_left _ _)).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hl) (by linarith : 0 ≤ 11 / 27 - 1 / 4 - (tl l X Y - X * Y))]
  · refine (neg_le_neg (le_max_right _ _)).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hl)
      (by linarith : 0 ≤ (tl l X Y - X * Y) + (3969 / 10000 + 193 / 1000))]

/-- "The numerator of `H` exceeds `.30155 - .1`" -/
theorem num_gt (h : Dom l X Y) : 30155 / 100000 - 1 / 10 < nH l X Y := by
  have := num_first h; have := num_second h; have := max_lt_tenth
  unfold nH; linarith

theorem Dd_antiY_strict {Y' : ℝ} (h : Dom l X Y) (h' : Dom l X Y') (hY : Y < Y') :
    Dd l X Y' < Dd l X Y := by
  have := anti_of (g := fun y => Dd l X y + 2 / 5 * y) (g' := fun y => -2 * nH l X y + 2 / 5)
    (a := Y) (b := Y')
    (fun y _ => ((Dd_dY l X y).add ((hasDerivAt_id y).const_mul (2 / 5))).congr_deriv (by ring))
    (fun y hy => by
      have := nH_gt (l := l) (X := X) (Y := y)
        ⟨h.l0, h.l1, h.X0, h.X1, h.Y0.trans hy.1, hy.2.trans h'.Y1⟩
      linarith) hY.le
  linarith
/-- "Hence `D` decreases in either variable" (strictly) -/
theorem Dd_strict {X' Y' : ℝ} (h : Dom l X Y) :
    (Dom l X Y' → Y < Y' → Dd l X Y' < Dd l X Y) ∧ (Dom l X' Y → X < X' → Dd l X' Y < Dd l X Y) := by
  refine ⟨fun h' hY => Dd_antiY_strict h h' hY, fun h' hX => ?_⟩
  rw [Dd_swap l Y X', Dd_swap l Y X]
  exact Dd_antiY_strict h.swap h'.swap hX

/-- "At `X = Y = .63`, `D = p(2-p-2(.63)²)`" -/
theorem corner_D_eq (l : ℝ) : Dd l (63 / 100) (63 / 100) = pp l (63 / 100) (63 / 100) *
    (2 - pp l (63 / 100) (63 / 100) - 2 * (63 / 100) ^ 2) := by unfold Dd gramD pp tl; ring

/-- a quadratic with nonpositive leading coefficient is concave -/
theorem quad_concave {g : ℝ → ℝ} (a b c : ℝ) (hc : c ≤ 0) (hg : ∀ x, g x = a + b * x + c * x ^ 2)
    (s : Set ℝ) (hs : Convex ℝ s) : ConcaveOn ℝ s g := by
  refine ⟨hs, fun x _ y _ u v hu hv huv => ?_⟩
  obtain rfl : v = 1 - u := by linarith
  simp only [smul_eq_mul, hg]
  nlinarith [mul_nonneg (mul_nonneg hu hv) (mul_nonneg (neg_nonneg.2 hc) (sq_nonneg (x - y)))]

/-- "`> .175` by checking `λ = 0, .6`": concavity in `λ` and the two endpoints -/
theorem corner_D_check :
    ConcaveOn ℝ (Icc (0 : ℝ) (3 / 5)) (fun l => Dd l (63 / 100) (63 / 100)) ∧
    175 / 1000 < Dd 0 (63 / 100) (63 / 100) ∧ 175 / 1000 < Dd (3 / 5) (63 / 100) (63 / 100) := by
  refine ⟨quad_concave (1 + 2 * (11 / 27) * (63 / 100) ^ 2 - (11 / 27) ^ 2 - 2 * (63 / 100) ^ 2)
    (-2 * (74 / 100) * (63 / 100) ^ 2 + 2 * (11 / 27) * (74 / 100)) (-(74 / 100) ^ 2) (by norm_num)
    (fun x => by unfold Dd gramD tl; ring) _ (convex_Icc _ _), ?_, ?_⟩ <;>
    (unfold Dd gramD tl; norm_num)

/-- "Thus `Z < 2.4` everywhere" (strict) -/
theorem Z_lt_strict (h : Dom l X Y) : Zf l X Y < 24 / 10 := by
  have z := Z_sq h; have d := Dd_gt h; have p := Zf_pos h
  by_contra hc
  have hc := not_lt.1 hc
  have : (24 / 10 : ℝ) ^ 2 ≤ Zf l X Y ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
  nlinarith

/-- `H` on the diagonal, from the factorization of `D` -/
theorem H_diag_eq (h : Dom l X X) : Dd l X X = pp l X X * (2 - pp l X X - 2 * X ^ 2) ∧
    Hf l X X = 1 / 2 * ((2 * X - l) / (2 - pp l X X - 2 * X ^ 2) + l / pp l X X) := by
  have hl := h.l0; have x0 := h.X0
  have p0 : 0 < pp l X X := pp_pos h
  have eD : Dd l X X = pp l X X * (2 - pp l X X - 2 * X ^ 2) := by unfold Dd gramD pp tl; ring
  have E0 : 0 < 2 - pp l X X - 2 * X ^ 2 := by
    have := Dd_pos h; rw [eD] at this; exact (pos_iff_pos_of_mul_pos this).1 p0
  refine ⟨eD, ?_⟩
  unfold Hf; rw [eD, div_eq_iff (by positivity)]
  have : nH l X X = 1 / 2 * ((2 * X - l) * pp l X X + l * (2 - pp l X X - 2 * X ^ 2)) := by
    unfold nH pp tl; ring
  rw [this]; field_simp

/-- "On the diagonal `H` increases by the factorization of `D` above" -/
theorem H_diag_mono {X' : ℝ} (h : Dom l X X) (h' : Dom l X' X') (hX : X ≤ X') :
    Hf l X X ≤ Hf l X' X' := by
  have hl := h.l0; have x0 := h.X0; have x1 := h'.X1; have l1 := h.l1
  rw [(H_diag_eq h).2, (H_diag_eq h').2]
  have p0 := pp_pos h; have p0' := pp_pos h'
  have E0 : 0 < 2 - pp l X' X' - 2 * X' ^ 2 := by
    have := Dd_pos h'; rw [(H_diag_eq h').1] at this; exact (pos_iff_pos_of_mul_pos this).1 p0'
  have a : (2 * X - l) / (2 - pp l X X - 2 * X ^ 2) ≤ (2 * X' - l) / (2 - pp l X' X' - 2 * X' ^ 2) := by
    apply div_le_div₀ (by linarith) (by linarith) E0
    unfold pp; nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : 0 ≤ X' + X - l)]
  have b : l / pp l X X ≤ l / pp l X' X' := by
    apply div_le_div_of_nonneg_left hl p0'
    unfold pp; nlinarith [mul_nonneg hl (sub_nonneg.2 hX)]
  linarith

/-- "At the last corner its value is `½((1.26-λ)/(2-p-2(.63)²) + λ/p)`", which is `Hc` -/
theorem H_corner_eq (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) : Hf l (63 / 100) (63 / 100) =
    1 / 2 * ((126 / 100 - l) / (2 - pp l (63 / 100) (63 / 100) - 2 * (63 / 100) ^ 2)
      + l / pp l (63 / 100) (63 / 100)) ∧ Hf l (63 / 100) (63 / 100) = Hc l := by
  have d : Dom l (63 / 100) (63 / 100) := ⟨hl, hl', by norm_num, le_rfl, by norm_num, le_rfl⟩
  have e := (H_diag_eq d).2
  rw [show 2 * (63 / 100 : ℝ) = 126 / 100 by norm_num] at e
  refine ⟨e, ?_⟩
  rw [e]; unfold Hc
  rw [show pp l (63 / 100) (63 / 100) = 16 / 27 + 74 / 100 * l by unfold pp; ring]

/-- "To check these last bounds at `Y = .63` use concavity in `λ` of `D` and `h_* D + D'/2` for
`h_* = 1.65, 1.16`" (here `D'/2 = -nH`, `Dd_dY`) -/
theorem line_concave :
    ConcaveOn ℝ univ (fun l => Dd l (1 / 2) (63 / 100)) ∧
    ConcaveOn ℝ univ (fun l => 165 / 100 * Dd l (1 / 2) (63 / 100) + -2 * nH l (1 / 2) (63 / 100) / 2) ∧
    ConcaveOn ℝ univ (fun l => 116 / 100 * Dd l (1 / 2) (63 / 100) + -2 * nH l (1 / 2) (63 / 100) / 2) := by
  have a := fun l : ℝ => show Dd l (1 / 2) (63 / 100) =
      (1 + 11 / 27 * (63 / 100) - (11 / 27) ^ 2 - 1 / 4 - (63 / 100) ^ 2) +
        (-(87 / 100) * (63 / 100) + 2 * (11 / 27) * (87 / 100)) * l + (-(87 / 100) ^ 2) * l ^ 2 by
    unfold Dd gramD tl; ring
  have b := fun l : ℝ => show -2 * nH l (1 / 2) (63 / 100) / 2 =
      (-(3 / 4 * (63 / 100)) + 1 / 2 * (11 / 27 - 63 / 200)) +
        (-(11 / 27 - 63 / 200) - 87 / 200) * l + 87 / 100 * l ^ 2 by unfold nH tl; ring
  refine ⟨quad_concave _ _ _ (by norm_num) a _ convex_univ,
    quad_concave (165 / 100 * (1 + 11 / 27 * (63 / 100) - (11 / 27) ^ 2 - 1 / 4 - (63 / 100) ^ 2)
        + (-(3 / 4 * (63 / 100)) + 1 / 2 * (11 / 27 - 63 / 200)))
      (165 / 100 * (-(87 / 100) * (63 / 100) + 2 * (11 / 27) * (87 / 100))
        + (-(11 / 27 - 63 / 200) - 87 / 200))
      (165 / 100 * (-(87 / 100) ^ 2) + 87 / 100) (by norm_num) (fun x => by rw [a, b]; ring) _ convex_univ,
    quad_concave (116 / 100 * (1 + 11 / 27 * (63 / 100) - (11 / 27) ^ 2 - 1 / 4 - (63 / 100) ^ 2)
        + (-(3 / 4 * (63 / 100)) + 1 / 2 * (11 / 27 - 63 / 200)))
      (116 / 100 * (-(87 / 100) * (63 / 100) + 2 * (11 / 27) * (87 / 100))
        + (-(11 / 27 - 63 / 200) - 87 / 200))
      (116 / 100 * (-(87 / 100) ^ 2) + 87 / 100) (by norm_num) (fun x => by rw [a, b]; ring) _ convex_univ⟩
/-- the endpoint checks of the same sentence -/
theorem line_ends :
    (267 / 1000 < Dd 0 (1 / 2) (63 / 100) ∧ 267 / 1000 < Dd (3 / 5) (1 / 2) (63 / 100)) ∧
    (436 / 1000 < Dd 0 (1 / 2) (63 / 100) ∧ 436 / 1000 < Dd (1 / 4) (1 / 2) (63 / 100)) ∧
    (0 < 165 / 100 * Dd 0 (1 / 2) (63 / 100) + -2 * nH 0 (1 / 2) (63 / 100) / 2 ∧
      0 < 165 / 100 * Dd (3 / 5) (1 / 2) (63 / 100) + -2 * nH (3 / 5) (1 / 2) (63 / 100) / 2) ∧
    (0 < 116 / 100 * Dd 0 (1 / 2) (63 / 100) + -2 * nH 0 (1 / 2) (63 / 100) / 2 ∧
      0 < 116 / 100 * Dd (1 / 4) (1 / 2) (63 / 100) + -2 * nH (1 / 4) (1 / 2) (63 / 100) / 2) := by
  unfold Dd nH gramD tl; norm_num

/-! ### `C - J`, the reciprocals, and the signs -/

/-- "Indeed `C - J = λ(Y-Xt)/(1-t²) ≥ 0`" -/
theorem CJ_eq (h : Dom l X Y) :
    Cf l X Y - Jf l X Y = l * (Y - X * tl l X Y) / (1 - tl l X Y ^ 2) ∧ 0 ≤ Cf l X Y - Jf l X Y := by
  refine ⟨?_, sub_nonneg.2 (CJ_nonneg h)⟩
  have p := (pp_pos h).ne'; have q := (t1_pos h).ne'
  rw [show 1 - tl l X Y ^ 2 = pp l X Y * (1 + tl l X Y) by rw [pp_eq]; ring]
  unfold Cf Jf; rw [pp_eq] at *; field_simp; unfold tl; ring

/-- "giving `(Z(C+J))' > 0`" -/
theorem ZCJ_deriv_pos (h : Dom l X Y) :
    ∃ d, HasDerivAt (fun Y => Zf l X Y * (Cf l X Y + Jf l X Y)) d Y ∧ 0 < d :=
  ⟨_, ZU1 h (CJ_dY h), mul_pos (Zf_pos h) (al3_2 h)⟩

/-- "For either reciprocal `U = C, J`, with `u = U'/U`, `(ZU)'' = ZU(2u²+2Hu+3H²+β) > 0`": `U = C` -/
theorem ZC_second (h : Dom l X Y) : ∃ C1 : ℝ → ℝ, ∃ g : ℝ → ℝ,
    HasDerivAt (fun Y => Cf l X Y) (C1 Y) Y ∧ HasDerivAt (fun Y => Zf l X Y * Cf l X Y) (g Y) Y ∧
    HasDerivAt g (Zf l X Y * Cf l X Y * (2 * (C1 Y / Cf l X Y) ^ 2 + 2 * Hf l X Y * (C1 Y / Cf l X Y)
      + 3 * Hf l X Y ^ 2 + be l X Y)) Y ∧
    0 < Zf l X Y * Cf l X Y * (2 * (C1 Y / Cf l X Y) ^ 2 + 2 * Hf l X Y * (C1 Y / Cf l X Y)
      + 3 * Hf l X Y ^ 2 + be l X Y) := by
  have c := Cf_pos h; have p := (pp_pos h).ne'
  refine ⟨fun Y => l * Cf l X Y / pp l X Y,
    fun Y => Zf l X Y * (l * Cf l X Y / pp l X Y + Hf l X Y * Cf l X Y), Cf_dY h, ZU1 h (Cf_dY h),
    (ZU2 (U := fun Y => Cf l X Y) h (Cf_dY h) (ovC_dY h)).congr_deriv ?_,
    mul_pos (mul_pos (Zf_pos h) c) (recip_pos h _)⟩
  have c' := c.ne'
  field_simp
  ring
/-- the same for `U = J` -/
theorem ZJ_second (h : Dom l X Y) : ∃ J1 : ℝ → ℝ, ∃ g : ℝ → ℝ,
    HasDerivAt (fun Y => Jf l X Y) (J1 Y) Y ∧ HasDerivAt (fun Y => Zf l X Y * Jf l X Y) (g Y) Y ∧
    HasDerivAt g (Zf l X Y * Jf l X Y * (2 * (J1 Y / Jf l X Y) ^ 2 + 2 * Hf l X Y * (J1 Y / Jf l X Y)
      + 3 * Hf l X Y ^ 2 + be l X Y)) Y ∧
    0 < Zf l X Y * Jf l X Y * (2 * (J1 Y / Jf l X Y) ^ 2 + 2 * Hf l X Y * (J1 Y / Jf l X Y)
      + 3 * Hf l X Y ^ 2 + be l X Y) := by
  have c := Jf_pos h; have p := (t1_pos h).ne'
  refine ⟨fun Y => -(l * Jf l X Y / (1 + tl l X Y)),
    fun Y => Zf l X Y * (-(l * Jf l X Y / (1 + tl l X Y)) + Hf l X Y * Jf l X Y), Jf_dY h, ZU1 h (Jf_dY h),
    (ZU2 (U := fun Y => Jf l X Y) (U1 := fun Y => -(l * Jf l X Y / (1 + tl l X Y))) h (Jf_dY h)
      (ovJ_dY h).neg).congr_deriv ?_,
    mul_pos (mul_pos (Zf_pos h) c) (recip_pos h _)⟩
  have c' := c.ne'
  beta_reduce
  field_simp
  ring

/-- "The signs needed are `α₂'', α₃'' < 0` on the two regions just considered" -/
theorem second_signs (h : Dom l X Y) (hr : Reg X Y) :
    (∃ a1 : ℝ → ℝ, ∃ a2, (∀ y, Dom l X y → HasDerivAt (fun Y => ang X Y (tl l X Y)) (a1 y) y) ∧
      HasDerivAt a1 a2 Y ∧ a2 < 0) ∧
    (∃ a1 : ℝ → ℝ, ∃ a2, (∀ y, Dom l X y → HasDerivAt (fun Y => ang Y (tl l X Y) X) (a1 y) y) ∧
      HasDerivAt a1 a2 Y ∧ a2 < 0) := by
  refine ⟨⟨fun Y => Zf l X Y * Nf l X Y, _, fun y hy => al2_dY hy, ZU1 h (Nf_dY h),
      mul_neg_of_pos_of_neg (Zf_pos h) (al2_2 h hr)⟩,
    ⟨fun Y => Zf l X Y * -(Cf l X Y + Jf l X Y), _, fun y hy => al3_dY hy, ZU1 h (CJ_dY h).neg, ?_⟩⟩
  refine mul_neg_of_pos_of_neg (Zf_pos h) ?_
  linarith [al3_2 h]

/-- "and `α₂''', α₃''' < 0` on `X = .5`" -/
theorem third_signs (h : Dom l (1 / 2) Y) :
    (∃ a1 a2 : ℝ → ℝ, ∃ a3, (∀ y, Dom l (1 / 2) y →
        HasDerivAt (fun Y => ang (1 / 2) Y (tl l (1 / 2) Y)) (a1 y) y ∧ HasDerivAt a1 (a2 y) y) ∧
      HasDerivAt a2 a3 Y ∧ a3 < 0) ∧
    (∃ a1 a2 : ℝ → ℝ, ∃ a3, (∀ y, Dom l (1 / 2) y →
        HasDerivAt (fun Y => ang Y (tl l (1 / 2) Y) (1 / 2)) (a1 y) y ∧ HasDerivAt a1 (a2 y) y) ∧
      HasDerivAt a2 a3 Y ∧ a3 < 0) := by
  refine ⟨⟨fun Y => Zf l (1 / 2) Y * Nf l (1 / 2) Y,
      fun Y => Zf l (1 / 2) Y * (N1 l (1 / 2) Y + Hf l (1 / 2) Y * Nf l (1 / 2) Y), _,
      fun y hy => ⟨al2_dY hy, ZU1 hy (Nf_dY hy)⟩, ZU2 h (Nf_dY h) (N1_dY h),
      mul_neg_of_pos_of_neg (Zf_pos h) (line_al2_3 h)⟩,
    ⟨fun Y => Zf l (1 / 2) Y * mCJ l Y,
      fun Y => Zf l (1 / 2) Y * (mCJ1 l Y + Hf l (1 / 2) Y * mCJ l Y), _,
      fun y hy => ⟨al3_dY hy, ZU1 hy (CJ_dY hy).neg⟩,
      ZU2 (U := mCJ l) (U1 := mCJ1 l) h (CJ_dY h).neg (CJ1_dY h).neg, ?_⟩⟩
  refine mul_neg_of_pos_of_neg (Zf_pos h) ?_
  have := al3_3 h
  simp only [mCJ, mCJ1]; linarith

/-! ### `N`, `N'`, `N_X` -/

/-- "On `X = .5` use `C ≤ (c+λ)/(2(c+.87λ)) < .54`" -/
theorem line_C_chain (h : Dom l (1 / 2) Y) :
    Cf l (1 / 2) Y ≤ (16 / 27 + l) / (2 * (16 / 27 + 87 / 100 * l)) ∧
    (16 / 27 + l) / (2 * (16 / 27 + 87 / 100 * l)) < 54 / 100 := by
  have l0 := h.l0
  constructor
  · unfold Cf; apply div_le_div₀ (by linarith) (by linarith) (by linarith)
    unfold pp; nlinarith [mul_nonneg l0 (sub_nonneg.2 h.Y1)]
  · rw [div_lt_iff₀ (by linarith)]; linarith [h.l1]

theorem C_reg (h : Dom l X Y) (hr : Reg X Y) : Cf l X Y ≤ 54 / 100 := by
  rcases hr with hr | rfl
  · linarith [C_le_half h hr]
  · exact line_C h

/-- "Thus `N' = -A/(1-Y) - B/(1+Y) + λC/p + λJ/(1+t) ≤ -.355 - .088λ + .54λ/(.592+.74λ) < 0`" -/
theorem N1_chain (h : Dom l X Y) (hr : Reg X Y) :
    HasDerivAt (fun Y => Nf l X Y) (-Af l X Y / (1 - Y) - Bf l X Y / (1 + Y) + l * Cf l X Y / pp l X Y
      + l * Jf l X Y / (1 + tl l X Y)) Y ∧
    -Af l X Y / (1 - Y) - Bf l X Y / (1 + Y) + l * Cf l X Y / pp l X Y + l * Jf l X Y / (1 + tl l X Y) ≤
      -(355 / 1000) - 88 / 1000 * l + 54 / 100 * l / (592 / 1000 + 74 / 100 * l) ∧
    -(355 / 1000) - 88 / 1000 * l + 54 / 100 * l / (592 / 1000 + 74 / 100 * l) < 0 := by
  refine ⟨Nf_dY h, N1_le h (C_reg h hr), ?_⟩
  have l0 := h.l0
  have : 54 / 100 * l / (592 / 1000 + 74 / 100 * l) < 355 / 1000 + 88 / 1000 * l := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [mul_nonneg l0 (sub_nonneg.2 h.l1), h.l1]
  linarith

/-- "with negative parenthesis since `-.46/1.193 + .356 < 0`" -/
theorem paren_neg (h : Dom l X Y) (hr : Reg X Y) :
    (Cf l X Y - 1) / pp l X Y + Jf l X Y / (1 + tl l X Y) ≤ -(46 / 100) / (1193 / 1000) + 356 / 1000 ∧
    -(46 / 100) / (1193 / 1000) + 356 / 1000 < (0 : ℝ) := by
  refine ⟨?_, by norm_num⟩
  have c := C_reg h hr; have j := J_ratio h; have p := p_hi h; have l1 := h.l1
  have : (Cf l X Y - 1) / pp l X Y ≤ -(46 / 100) / (1193 / 1000) := by
    rw [div_le_div_iff₀ (pp_pos h) (by norm_num)]; linarith
  refine add_le_add this (j.trans (by norm_num))

/-- "Thus `N_X ≤ 0` for `λ ≤ .5` and `N_X ≤ .134` otherwise" -/
theorem N_X_bounds (h : Dom l X Y) (hr : Reg X Y) : ∃ d, HasDerivAt (fun X => Nf l X Y) d X ∧
    d = (l - Y) / (1 - Y ^ 2) + l * ((Cf l X Y - 1) / pp l X Y + Jf l X Y / (1 + tl l X Y)) ∧
    (l ≤ 1 / 2 → d ≤ 0) ∧ d ≤ 134 / 1000 := by
  refine ⟨_, N_dX h, rfl, fun hl => ?_, ?_⟩
  all_goals
    have a := mul_nonpos_of_nonneg_of_nonpos h.l0 ((paren_neg h hr).1.trans (paren_neg h hr).2.le)
    have q : 0 < 1 - Y ^ 2 := by nlinarith [h.Y0, h.Y1]
  · have := div_nonpos_of_nonpos_of_nonneg (by linarith [h.Y0] : l - Y ≤ 0) q.le
    linarith
  · have : (l - Y) / (1 - Y ^ 2) ≤ 134 / 1000 := by
      rw [div_le_iff₀ q]; nlinarith [h.Y0, h.Y1, h.l1]
    linarith

/-- "positive `N` requires `λ < .25` and gives `N ≤ .21 - .90λ`" -/
theorem N_pos_facts (h : Dom l X Y) (hr : Reg X Y) (hN : 0 < Nf l X Y) :
    l < 25 / 100 ∧ Nf l X Y ≤ 21 / 100 - 90 / 100 * l := by
  have a := (N_facts h hr).1 hN
  exact ⟨by linarith, by linarith [(N_facts h hr).2.2 a.le]⟩

/-- "With `N' ≤ -.355 + .83λ` and `H < 1.35` this proves `N' + HN < 0`" -/
theorem N1_HN (h : Dom l X Y) (hr : Reg X Y) : N1 l X Y ≤ -(355 / 1000) + 83 / 100 * l ∧
    (l ≤ 1 / 4 → Hf l X Y < 135 / 100) ∧ N1 l X Y + Hf l X Y * Nf l X Y < 0 := by
  refine ⟨(N1_le' h (C_reg h hr)).2, fun hl => ?_, al2_2 h hr⟩
  rcases hr with hr | rfl
  · exact H_lt' h hr hl
  · linarith [line_H' h hl]

/-- "The sum is increasing in `Y` by differentiation" (the sum `A/(1-Y) + B/(1+Y)` on `X = .5`) -/
theorem sum_mono {Y' : ℝ} (h : Dom l (1 / 2) Y) (h' : Dom l (1 / 2) Y') (hl : l ≤ 1 / 4) (hY : Y ≤ Y') :
    Af l (1 / 2) Y / (1 - Y) + Bf l (1 / 2) Y / (1 + Y) ≤
      Af l (1 / 2) Y' / (1 - Y') + Bf l (1 / 2) Y' / (1 + Y') := by
  have d : ∀ y ∈ Icc Y Y', Dom l (1 / 2) y := fun y hy =>
    ⟨h.l0, h.l1, h.X0, h.X1, h.Y0.trans hy.1, hy.2.trans h'.Y1⟩
  refine mono_of (g := fun Y => Af l (1 / 2) Y / (1 - Y) + Bf l (1 / 2) Y / (1 + Y))
    (fun y hy => (ovA_dY (d y hy)).add (ovB_dY (d y hy))) (fun y hy => ?_) hY
  have hd := d y hy
  have y0 := hd.Y0; have y1 := hd.Y1; have l0 := hd.l0
  have a : 8 * (1 / 2 - 11 / 27 + l / 2) ≤ 2 * Af l (1 / 2) y / (1 - y) ^ 2 := by
    have := A_lo hd
    rw [le_div_iff₀ (by nlinarith)]
    have : (1 - y) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - 11 / 27 + l / 2) (sub_nonneg.2 this)]
  have b : 2 * Bf l (1 / 2) y / (1 + y) ^ 2 ≤ (1 / 2 + 11 / 27) / (3 / 2) ^ 3 := by
    have q : 0 < 1 + y := by linarith
    have e : 2 * Bf l (1 / 2) y / (1 + y) ^ 2 = (1 / 2 + 11 / 27 - 5 / 2 * l) / (1 + y) ^ 3 := by
      unfold Bf; field_simp; ring
    rw [e]
    exact div_le_div₀ (by norm_num) (by linarith) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
  norm_num at a b ⊢; linarith

/-- "For positive `N`, `3HN + 2N' ≤ 3(1.16)(.21) - .772 < -.041`" -/
theorem line_3HN (h : Dom l (1 / 2) Y) (hN : 0 < Nf l (1 / 2) Y) :
    3 * Hf l (1 / 2) Y * Nf l (1 / 2) Y + 2 * N1 l (1 / 2) Y ≤ 3 * (116 / 100) * (21 / 100) - 772 / 1000 ∧
    (3 * (116 / 100) * (21 / 100) - 772 / 1000 : ℝ) < -(41 / 1000) := by
  refine ⟨?_, by norm_num⟩
  obtain ⟨hl, k⟩ := N_pos_facts h (Or.inr rfl) hN
  have H1 := line_H' h (by linarith); have m := line_N1 h (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right H1.le hN.le, h.l0]

/-- "Consequently `N'' + H(3HN+2N') + βN < 0`, using `-.47 - .35(.041) + .21/.436 < 0`" -/
theorem line_N_last (h : Dom l (1 / 2) Y) :
    N2' l (1 / 2) Y + Hf l (1 / 2) Y * (3 * Hf l (1 / 2) Y * Nf l (1 / 2) Y + 2 * N1 l (1 / 2) Y)
      + be l (1 / 2) Y * Nf l (1 / 2) Y < 0 ∧
    (0 < Nf l (1 / 2) Y → be l (1 / 2) Y * Nf l (1 / 2) Y ≤ 21 / 100 / (436 / 1000)) ∧
    (-(47 / 100) - 35 / 100 * (41 / 1000) + 21 / 100 / (436 / 1000) : ℝ) < 0 := by
  refine ⟨(le_of_eq (by ring)).trans_lt (line_al2_3 h), fun hN => ?_, by norm_num⟩
  obtain ⟨hl, k⟩ := N_pos_facts h (Or.inr rfl) hN
  have hb : be l (1 / 2) Y ≤ 1 / (436 / 1000) := by
    unfold be
    exact div_le_div₀ (by norm_num) (by nlinarith [h.l0]) (by norm_num) (line_D' h (by linarith)).le
  calc _ ≤ 1 / (436 / 1000) * (21 / 100) :=
        mul_le_mul hb (by linarith [h.l0]) hN.le (by norm_num)
    _ = _ := by norm_num

/-! ### The chord -/

/-- "`S` increases in `X`" -/
theorem S_mono_X {X' : ℝ} (h : Dom l X Y) (hX : X ≤ X') : Sf l X Y ≤ Sf l X' Y := by
  have q : 0 < 1 - Y := by linarith [h.Y1]
  have r : 0 < 1 + Y := by linarith [h.Y0]
  have e : Sf l X' Y - Sf l X Y = (X' - X) / 2 * ((1 - l) / (1 - Y) + (1 + l) / (1 + Y)) := by
    unfold Sf Af Bf; field_simp; ring
  have := mul_nonneg (by linarith : 0 ≤ (X' - X) / 2)
    (add_nonneg (div_nonneg (by linarith [h.l1]) q.le) (div_nonneg (by linarith [h.l0]) r.le) :
      0 ≤ (1 - l) / (1 - Y) + (1 + l) / (1 + Y))
  linarith
/-- "`S'` increases in `X` by `(1-λ)/(1-Y)² > (1+λ)/(1+Y)²`" -/
theorem S1_mono_X {X' : ℝ} (h : Dom l X Y) (hX : X ≤ X') :
    (1 + l) / (1 + Y) ^ 2 < (1 - l) / (1 - Y) ^ 2 ∧ S1 l X Y ≤ S1 l X' Y := by
  have y0 := h.Y0; have y1 := h.Y1; have l0 := h.l0; have l1 := h.l1
  have q : 0 < 1 - Y := by linarith
  have r : 0 < 1 + Y := by linarith
  have k : (1 + l) / (1 + Y) ^ 2 < (1 - l) / (1 - Y) ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have a : (1 - Y) ^ 2 ≤ 1 / 4 := by nlinarith
    have b : 9 / 4 ≤ (1 + Y) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + l) (sub_nonneg.2 a),
      mul_nonneg (by linarith : 0 ≤ 1 - l) (sub_nonneg.2 b)]
  have e : S1 l X' Y - S1 l X Y =
      (X' - X) / 2 * ((1 - l) / (1 - Y) ^ 2 - (1 + l) / (1 + Y) ^ 2) := by
    unfold S1 Af Bf; field_simp; ring
  have := mul_nonneg (by linarith : 0 ≤ (X' - X) / 2) (sub_nonneg.2 k.le)
  exact ⟨k, by linarith⟩

/-- "At that corner check `S² ≤ 1.2² D` and `S' + 2.24S < 2.8` at `λ = 0, .6`, using concavity of
the differences" -/
theorem corner_S_check :
    ConcaveOn ℝ univ (fun l => (12 / 10) ^ 2 * Dd l (63 / 100) (63 / 100) - Sf l (63 / 100) (63 / 100) ^ 2) ∧
    ConcaveOn ℝ univ (fun l => 28 / 10 - (S1 l (63 / 100) (63 / 100) + 224 / 100 * Sf l (63 / 100) (63 / 100))) ∧
    (Sf 0 (63 / 100) (63 / 100) ^ 2 ≤ (12 / 10) ^ 2 * Dd 0 (63 / 100) (63 / 100) ∧
      Sf (3 / 5) (63 / 100) (63 / 100) ^ 2 ≤ (12 / 10) ^ 2 * Dd (3 / 5) (63 / 100) (63 / 100)) ∧
    (S1 0 (63 / 100) (63 / 100) + 224 / 100 * Sf 0 (63 / 100) (63 / 100) < 28 / 10 ∧
      S1 (3 / 5) (63 / 100) (63 / 100) + 224 / 100 * Sf (3 / 5) (63 / 100) (63 / 100) < 28 / 10) := by
  have a := fun l : ℝ => show Dd l (63 / 100) (63 / 100) =
      (1 + 2 * (11 / 27) * (63 / 100) ^ 2 - (11 / 27) ^ 2 - 2 * (63 / 100) ^ 2) +
        (-2 * (74 / 100) * (63 / 100) ^ 2 + 2 * (11 / 27) * (74 / 100)) * l + (-(74 / 100) ^ 2) * l ^ 2 by
    unfold Dd gramD tl; ring
  set u : ℝ := (63 / 100 - 11 / 27) / (74 / 100) + (63 / 100 + 11 / 27) / (326 / 100) with hu
  set v : ℝ := 1 / 2 - 237 / 326 with hv
  have s := fun l : ℝ => show Sf l (63 / 100) (63 / 100) = u + v * l by
    rw [hu, hv]; unfold Sf Af Bf; ring
  set u' : ℝ := (63 / 100 - 11 / 27) / (74 / 100) / (37 / 100) - (63 / 100 + 11 / 27) / (326 / 100) / (163 / 100) with hu'
  set v' : ℝ := 1 / 2 / (37 / 100) + 237 / 326 / (163 / 100) with hv'
  have s1 := fun l : ℝ => show S1 l (63 / 100) (63 / 100) = u' + v' * l by
    rw [hu', hv']; unfold S1 Af Bf; ring
  refine ⟨quad_concave ((12 / 10) ^ 2 * (1 + 2 * (11 / 27) * (63 / 100) ^ 2 - (11 / 27) ^ 2 - 2 * (63 / 100) ^ 2) - u ^ 2)
      ((12 / 10) ^ 2 * (-2 * (74 / 100) * (63 / 100) ^ 2 + 2 * (11 / 27) * (74 / 100)) - 2 * u * v)
      ((12 / 10) ^ 2 * (-(74 / 100) ^ 2) - v ^ 2) (by nlinarith [sq_nonneg v])
      (fun x => by rw [a, s]; ring) _ convex_univ,
    quad_concave (28 / 10 - u' - 224 / 100 * u) (-v' - 224 / 100 * v) 0 le_rfl
      (fun x => by rw [s, s1]; ring) _ convex_univ, ?_, ?_⟩
  · unfold Sf Af Bf Dd gramD tl; norm_num
  · unfold S1 Sf Af Bf; norm_num

/-- "Thus `α₁' ≤ 1.2` and `.13² α₁''/2 ≤ .06`", for `Y ≤ X` -/
theorem chord_al1 (h : Dom l X Y) (hY : Y ≤ X) :
    HasDerivAt (fun Y => ang (tl l X Y) X Y) (Zf l X Y * Sf l X Y) Y ∧ Zf l X Y * Sf l X Y ≤ 12 / 10 ∧
    ∃ a2, HasDerivAt (fun Y => Zf l X Y * Sf l X Y) a2 Y ∧ (13 / 100) ^ 2 * a2 / 2 ≤ 6 / 100 := by
  refine ⟨al1_dY h, al1_1_le h, _, ZU1 h (Sf_dY h), ?_⟩
  linarith [al1_2_le h hY]

/-- "Also `α₂' ≤ 2.4(.21) < .51`" -/
theorem chord_al2 (h : Dom l X Y) (hY : Y ≤ X) :
    HasDerivAt (fun Y => ang X Y (tl l X Y)) (Zf l X Y * Nf l X Y) Y ∧
    Zf l X Y * Nf l X Y ≤ 24 / 10 * (21 / 100) ∧ (24 / 10 * (21 / 100) : ℝ) < 51 / 100 := by
  have z := Zf_pos h
  exact ⟨al2_dY h, by nlinarith [Z_lt h, mul_le_mul_of_nonneg_left (N_le h (Or.inl hY)) z.le], by norm_num⟩

/-- "The corner test `1.75² D - n² > 0`" (strict) -/
theorem corner_n_ends : 0 < (175 / 100) ^ 2 * Dd 0 (63 / 100) (63 / 100) - nn 0 ^ 2 ∧
    0 < (175 / 100) ^ 2 * Dd (3 / 5) (63 / 100) (63 / 100) - nn (3 / 5) ^ 2 := by
  unfold Dd gramD tl nn; norm_num

/-- `n'` in `λ` -/
noncomputable def nn1 (l : ℝ) : ℝ := -(38 / 27) / (2 * (38 / 27 - l) ^ 2)
theorem nn_d {x : ℝ} (hx : x ≤ 3 / 5) : HasDerivAt nn (nn1 x) x := by
  have m : 38 / 27 - x ≠ 0 := by intro h; linarith
  refine HasDerivAt.congr_deriv (f := nn)
    (((hasDerivAt_id x).div (((hasDerivAt_id x).const_sub (38 / 27)).const_mul 2)
      (mul_ne_zero two_ne_zero m)).const_sub 1) ?_
  unfold nn1; simp only [id]; field_simp; ring
theorem nn1_d {x : ℝ} (hx : x ≤ 3 / 5) : HasDerivAt nn1 (2 * nn1 x / (38 / 27 - x)) x := by
  have m : 38 / 27 - x ≠ 0 := by intro h; linarith
  have d := (hasDerivAt_const x (-(38 / 27) : ℝ)).div
    ((((hasDerivAt_id x).const_sub (38 / 27 : ℝ)).pow 2).const_mul (2 : ℝ))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 m))
  refine HasDerivAt.congr_deriv (f := nn1) d ?_
  unfold nn1
  obtain ⟨m', rfl⟩ : ∃ m', x = 38 / 27 - m' := ⟨38 / 27 - x, by ring⟩
  simp only [Pi.pow_apply, id_eq, sub_sub_cancel] at m ⊢
  push_cast; field_simp; ring
/-- "Indeed in `λ`, `(n²)'' = 2(n'+n/m)² - 2(n/m)² ≥ -2(.8)²` by `n/m ≤ 9/(8(1+K))`" -/
theorem nn_sq_second (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) :
    HasDerivAt (fun x => nn x ^ 2) (2 * nn l * nn1 l) l ∧
    HasDerivAt (fun x => 2 * nn x * nn1 x)
      (2 * (nn1 l + nn l / (38 / 27 - l)) ^ 2 - 2 * (nn l / (38 / 27 - l)) ^ 2) l ∧
    -2 * (8 / 10) ^ 2 ≤ 2 * (nn1 l + nn l / (38 / 27 - l)) ^ 2 - 2 * (nn l / (38 / 27 - l)) ^ 2 := by
  have m : 0 < 38 / 27 - l := by linarith
  refine ⟨((nn_d hl').pow 2).congr_deriv (by simp),
    (((nn_d hl').const_mul 2).mul (nn1_d hl')).congr_deriv (by ring), ?_⟩
  have k0 : 0 ≤ nn l / (38 / 27 - l) := by
    refine div_nonneg ?_ m.le
    unfold nn; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have := pow_le_pow_left₀ k0 ((nm_le hl').trans (by norm_num : _ ≤ (8 / 10 : ℝ))) 2
  nlinarith [sq_nonneg (nn1 l + nn l / (38 / 27 - l))]

/-- concavity in `λ` of `1.75² D - n²` at the corner -/
theorem corner_n_concave : ConcaveOn ℝ (Icc (0 : ℝ) (3 / 5))
    (fun x => (175 / 100) ^ 2 * Dd x (63 / 100) (63 / 100) - nn x ^ 2) := by
  have dD : ∀ x : ℝ, HasDerivAt (fun x => Dd x (63 / 100) (63 / 100))
      ((-2 * (74 / 100) * (63 / 100) ^ 2 + 2 * (11 / 27) * (74 / 100)) + 2 * (-(74 / 100) ^ 2) * x) x := by
    intro x
    have e : (fun x => Dd x (63 / 100) (63 / 100)) = fun l : ℝ =>
      (1 + 2 * (11 / 27) * (63 / 100) ^ 2 - (11 / 27) ^ 2 - 2 * (63 / 100) ^ 2) +
        ((-2 * (74 / 100) * (63 / 100) ^ 2 + 2 * (11 / 27) * (74 / 100)) * l + (-(74 / 100) ^ 2) * l ^ 2) := by
      funext l; unfold Dd gramD tl; ring
    rw [e]
    exact ((((hasDerivAt_id x).const_mul _).add ((hasDerivAt_pow 2 x).const_mul _)).const_add _).congr_deriv
      (by simp; ring)
  have dD' : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (-2 * (74 / 100) * (63 / 100) ^ 2 + 2 * (11 / 27) * (74 / 100))
      + 2 * (-(74 / 100) ^ 2) * x) (2 * (-(74 / 100) ^ 2)) x := fun x =>
    (((hasDerivAt_id x).const_mul _).const_add _).congr_deriv (by simp)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun x => (175 / 100) ^ 2 * ((-2 * (74 / 100) * (63 / 100) ^ 2 + 2 * (11 / 27) * (74 / 100))
      + 2 * (-(74 / 100) ^ 2) * x) - 2 * nn x * nn1 x)
    (f'' := fun x => (175 / 100) ^ 2 * (2 * (-(74 / 100) ^ 2))
      - (2 * (nn1 x + nn x / (38 / 27 - x)) ^ 2 - 2 * (nn x / (38 / 27 - x)) ^ 2)) ?_ ?_ ?_ ?_
  · exact fun x hx => (((dD x).const_mul _).sub (nn_sq_second hx.1 hx.2).1).continuousAt.continuousWithinAt
  · intro x hx
    have hx := interior_subset hx
    exact (((dD x).const_mul _).sub (nn_sq_second hx.1 hx.2).1).hasDerivWithinAt
  · intro x hx
    have hx := interior_subset hx
    exact (((dD' x).const_mul _).sub (nn_sq_second hx.1 hx.2).2.1).hasDerivWithinAt
  · intro x hx
    have hx := interior_subset hx
    have := (nn_sq_second hx.1 hx.2).2.2
    norm_num at this ⊢; linarith

/-- the corner test, strict, on the whole range of `λ` -/
theorem corner_n_strict (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) :
    0 < (175 / 100) ^ 2 * Dd l (63 / 100) (63 / 100) - nn l ^ 2 := by
  have hm : l ∈ segment ℝ (0 : ℝ) (3 / 5) := by rw [segment_eq_Icc (by norm_num)]; exact ⟨hl, hl'⟩
  exact (lt_min corner_n_ends.1 corner_n_ends.2).trans_le
    (corner_n_concave.min_le_of_mem_segment (by constructor <;> norm_num) (by constructor <;> norm_num) hm)

/-- the printed products: "For choice 0 use `.26(.13)(.51) < .02`, and for choice 1 use
`.26(.06) = .0156`. For choice 2 use `.0156 + .26(.13)(1.2) < .06` and `.26(.13)(1.75) < .06`" -/
theorem choice_numbers : (26 / 100 * (13 / 100) * (51 / 100) : ℝ) < 2 / 100 ∧
    (26 / 100 * (6 / 100) : ℝ) = 156 / 10000 ∧
    (156 / 10000 + 26 / 100 * (13 / 100) * (12 / 10) : ℝ) < 6 / 100 ∧
    (26 / 100 * (13 / 100) * (175 / 100) : ℝ) < 6 / 100 := by norm_num

/-- "Using `∂_b = .13 ∂_Y` in the angular part at fixed `a + b`, these bounds give `M` by the product
rule": the bound `∂_b² F(s-b, b) ≤ 2M`, for the three lift choices `n` -/
theorem chord_second {w s : Fin 3 → ℝ} (n : Fin 3) {S f : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (h0 : 0 < S) (h1 : S ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    ∃ F1 F2 : ℝ → ℝ, ∀ b ∈ Icc (0 : ℝ) S,
      HasDerivAt (fun b => ∑ i, (w i + s i * 0.26 * lf n i (S - b) b) * dev i (S - b) b f) (F1 b) b ∧
      HasDerivAt F1 (F2 b) b ∧ F2 b ≤ 2 * errM w s n := by
  obtain ⟨a1, a2, b1, b2, c1, c2, H⟩ := chord_facts h0 h1 (l := 3 / 5 * f) (by linarith) (by linarith)
  set α := fun y => ang (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) (1 / 2 + 13 / 100 * S) (pX y) with hα
  set β := fun y => ang (1 / 2 + 13 / 100 * S) (pX y) (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) with hβ
  set γ := fun y => ang (pX y) (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) (1 / 2 + 13 / 100 * S) with hγ
  have e : ∀ y, dev 0 (S - y) y f = α y - Astar ∧ dev 1 (S - y) y f = β y - Astar ∧
      dev 2 (S - y) y f = γ y - Astar := by
    intro y
    simp only [hα, hβ, hγ]
    rw [← lt_c f (S - y) y S (by ring), ← lX_c (S - y) y S (by ring), ← lY_c]
    exact ⟨rfl, rfl, rfl⟩
  have w0 := hw 0; have w1 := hw 1; have w2 := hw 2
  have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
  -- the product rule for affine weights
  have rule : ∀ A0 B0 A1 B1 A2 B2 : ℝ,
      (∀ y, ∑ i, (w i + s i * 0.26 * lf n i (S - y) y) * dev i (S - y) y f =
        (A0 + B0 * y) * (α y - Astar) + (A1 + B1 * y) * (β y - Astar) + (A2 + B2 * y) * (γ y - Astar)) →
      (∀ y ∈ Icc (0 : ℝ) S, 2 * B0 * a1 y + (A0 + B0 * y) * a2 y + (2 * B1 * b1 y + (A1 + B1 * y) * b2 y) +
          (2 * B2 * c1 y + (A2 + B2 * y) * c2 y) ≤ 2 * errM w s n) → _ := fun A0 B0 A1 B1 A2 B2 hF hM =>
    show ∃ F1 F2 : ℝ → ℝ, ∀ b ∈ Icc (0 : ℝ) S,
      HasDerivAt (fun b => ∑ i, (w i + s i * 0.26 * lf n i (S - b) b) * dev i (S - b) b f) (F1 b) b ∧
      HasDerivAt F1 (F2 b) b ∧ F2 b ≤ 2 * errM w s n from
    ⟨fun y => (B0 * (α y - Astar) + (A0 + B0 * y) * a1 y) + (B1 * (β y - Astar) + (A1 + B1 * y) * b1 y) +
        (B2 * (γ y - Astar) + (A2 + B2 * y) * c1 y),
      fun y => (2 * B0 * a1 y + (A0 + B0 * y) * a2 y) + (2 * B1 * b1 y + (A1 + B1 * y) * b2 y) +
        (2 * B2 * c1 y + (A2 + B2 * y) * c2 y), fun y hy => by
      obtain ⟨⟨u1, v1, -⟩, ⟨u2, v2, -⟩, ⟨u3, v3, -⟩⟩ := H y hy
      refine ⟨?_, ((aff_d1 A0 B0 (u1.sub_const Astar) v1).add (aff_d1 A1 B1 (u2.sub_const Astar) v2)).add
        (aff_d1 A2 B2 (u3.sub_const Astar) v3), hM y hy⟩
      simp only [hF]
      exact ((aff_d A0 B0 (u1.sub_const Astar)).add (aff_d A1 B1 (u2.sub_const Astar))).add
        (aff_d A2 B2 (u3.sub_const Astar))⟩
  obtain rfl | rfl | rfl := n3 n
  · refine rule (w 0) 0 (w 1) (13 / 50 * s 1) (w 2 + 13 / 50 * s 2 * S) 0 (fun y => ?_) (fun y hy => ?_)
    · simp only [Fin.sum_univ_three, (e y).1, (e y).2.1, (e y).2.2, lf00, lf01, lf02]; ring
    · obtain ⟨⟨-, -, p1, p2⟩, ⟨-, -, q1, q2⟩, ⟨-, -, r1, r2⟩⟩ := H y hy
      have y0 := hy.1
      have k1 := mul_le_mul_of_nonneg_left p2 w0
      have k2 := mul_le_mul_of_nonneg_left q1 s1
      have k3 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ w 1 + 13 / 50 * s 1 * y) q2
      have k4 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ w 2 + 13 / 50 * s 2 * S) r2
      simp only [errM0]; norm_num; linarith
  · refine rule (w 0 + 13 / 50 * s 0 * S) 0 (w 1) 0 (w 2) 0 (fun y => ?_) (fun y hy => ?_)
    · simp only [Fin.sum_univ_three, (e y).1, (e y).2.1, (e y).2.2, lf10, lf11, lf12]; ring
    · obtain ⟨⟨-, -, p1, p2⟩, ⟨-, -, q1, q2⟩, ⟨-, -, r1, r2⟩⟩ := H y hy
      have k1 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ w 0 + 13 / 50 * s 0 * S)
      have k2 := mul_le_mul_of_nonneg_left h1 s0
      have k3 := mul_nonpos_of_nonneg_of_nonpos w1 q2
      have k4 := mul_nonpos_of_nonneg_of_nonpos w2 r2
      simp only [errM1]; norm_num; linarith
  · refine rule (w 0) (13 / 50 * s 0) (w 1) 0 (w 2 + 13 / 50 * s 2 * S) (-(13 / 50 * s 2))
      (fun y => ?_) (fun y hy => ?_)
    · simp only [Fin.sum_univ_three, (e y).1, (e y).2.1, (e y).2.2, lf20, lf21, lf22]; ring
    · obtain ⟨⟨-, -, p1, p2⟩, ⟨-, -, q1, q2⟩, ⟨-, -, r1, r2⟩⟩ := H y hy
      have y0 := hy.1; have y1 := hy.2
      have k1 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ w 0 + 13 / 50 * s 0 * y)
      have k2 := mul_le_mul_of_nonneg_left (y1.trans h1) s0
      have k5 := mul_le_mul_of_nonneg_left p1 s0
      have k6 := mul_le_mul_of_nonneg_left r1 s2
      have k3 := mul_nonpos_of_nonneg_of_nonpos w1 q2
      have k7 := mul_nonneg s2 (sub_nonneg.2 y1)
      have k4 := mul_nonpos_of_nonneg_of_nonpos
        (by nlinarith : 0 ≤ w 2 + 13 / 50 * s 2 * S + -(13 / 50 * s 2) * y) r2
      simp only [errM2]; norm_num; linarith

/-! ### Ray `A` -/

/-- "For the first use convexity in `Y` and affinity in `λ`" -/
theorem line_S_shape (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) :
    ConvexOn ℝ (Icc (1 / 2 : ℝ) (63 / 100)) (fun Y => Sf l (1 / 2) Y) ∧
    ∀ Y, ∃ a b : ℝ, ∀ l, Sf l (1 / 2) Y = a + b * l := by
  have d : ∀ y ∈ Icc (1 / 2 : ℝ) (63 / 100), Dom l (1 / 2) y := fun y hy =>
    ⟨hl, hl', le_rfl, by norm_num, hy.1, hy.2⟩
  refine ⟨convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun y hy => (Sf_dY (d y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (Sf_dY (d y (interior_subset hy))).hasDerivWithinAt)
      (fun y hy => (S1_dY (d y (interior_subset hy))).hasDerivWithinAt)
      (fun y hy => (S2_pos (d y (interior_subset hy))).le), fun Y =>
    ⟨(1 / 2 - 11 / 27) / (2 * (1 - Y)) + (1 / 2 + 11 / 27) / (2 * (1 + Y)),
      1 / 2 / (2 * (1 - Y)) - 5 / 2 / (2 * (1 + Y)), fun l => ?_⟩⟩
  unfold Sf Af Bf; ring

/-- "`α₁'' = Z(S'+HS) < 4.4`, `α₁''' = Z(S''+2HS'+(3H²+β)S) < 36`", as derivatives of the angle -/
theorem line_al1_derivs (h : Dom l (1 / 2) Y) :
    HasDerivAt (fun Y => ang (tl l (1 / 2) Y) (1 / 2) Y) (Zf l (1 / 2) Y * Sf l (1 / 2) Y) Y ∧
    HasDerivAt (fun Y => Zf l (1 / 2) Y * Sf l (1 / 2) Y)
      (Zf l (1 / 2) Y * (S1 l (1 / 2) Y + Hf l (1 / 2) Y * Sf l (1 / 2) Y)) Y ∧
    HasDerivAt (fun Y => Zf l (1 / 2) Y * (S1 l (1 / 2) Y + Hf l (1 / 2) Y * Sf l (1 / 2) Y))
      (Zf l (1 / 2) Y * (S2 l (1 / 2) Y + 2 * Hf l (1 / 2) Y * S1 l (1 / 2) Y
        + (3 * Hf l (1 / 2) Y ^ 2 + be l (1 / 2) Y) * Sf l (1 / 2) Y)) Y ∧
    Zf l (1 / 2) Y * (S1 l (1 / 2) Y + Hf l (1 / 2) Y * Sf l (1 / 2) Y) < 44 / 10 ∧
    Zf l (1 / 2) Y * (S2 l (1 / 2) Y + 2 * Hf l (1 / 2) Y * S1 l (1 / 2) Y
      + (3 * Hf l (1 / 2) Y ^ 2 + be l (1 / 2) Y) * Sf l (1 / 2) Y) < 36 :=
  ⟨al1_dY h, ZU1 h (Sf_dY h), ZU2 h (Sf_dY h) (S1_dY h), line_al1 h⟩

/-- "`.13³(36)/6 < .015` and `.26(.13³(36)+3(.13)²(4.4))/6 < .015`" -/
theorem EA_numbers : ((13 / 100) ^ 3 * 36 / 6 : ℝ) < 15 / 1000 ∧
    (26 / 100 * ((13 / 100) ^ 3 * 36 + 3 * (13 / 100) ^ 2 * (44 / 10)) / 6 : ℝ) < 15 / 1000 := by norm_num

/-- the other printed numbers of the section, as inequalities between constants:
"`-.355 - .088λ`" comes from `2(.5-K) + .17 ≥ .355` and `1 - .556 - 1/(2(1+K)) ≥ .088`;
"`-.386`" from `2(.5-K) + (.5+K)/4.5 ≥ .386` -/
theorem N1_constants : (355 / 1000 : ℝ) ≤ 2 * (1 / 2 - 11 / 27) + 17 / 100 ∧
    (88 / 1000 : ℝ) ≤ 1 - 556 / 1000 - 1 / (2 * (38 / 27)) ∧
    (386 / 1000 : ℝ) ≤ 2 * (1 / 2 - 11 / 27) + (1 / 2 + 11 / 27) / (9 / 2) := by norm_num

end KeplerHand.Ch17PrintedA
