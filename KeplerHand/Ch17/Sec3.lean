module

public import KeplerHand.Ch17.Calc

/-! Chapter 17, Section 3 of `PureLift.tex`: the functions `H, S, N, A, B, C, J` on the square
`[.5,.63]²` at fixed `X`, their derivatives in `Y`, and the estimates of the text in its order.
Here `l = λ`, `16/27 = c`, `11/27 = K`, and `t = tl l X Y`. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set

/-- the range of the parameters -/
structure Dom (l X Y : ℝ) : Prop where
  l0 : 0 ≤ l
  l1 : l ≤ 3 / 5
  X0 : 1 / 2 ≤ X
  X1 : X ≤ 63 / 100
  Y0 : 1 / 2 ≤ Y
  Y1 : Y ≤ 63 / 100

theorem Dom.swap {l X Y : ℝ} (h : Dom l X Y) : Dom l Y X := ⟨h.l0, h.l1, h.Y0, h.Y1, h.X0, h.X1⟩

noncomputable def Dd (l X Y : ℝ) : ℝ := gramD (tl l X Y) X Y
noncomputable def pp (l X Y : ℝ) : ℝ := 16 / 27 + l * (2 - X - Y)
/-- numerator of `H` -/
noncomputable def nH (l X Y : ℝ) : ℝ := (1 - X ^ 2) * Y + (l - X) * (tl l X Y - X * Y)
noncomputable def Hf (l X Y : ℝ) : ℝ := nH l X Y / Dd l X Y
noncomputable def be (l X Y : ℝ) : ℝ := (1 - 2 * l * X + l ^ 2) / Dd l X Y
noncomputable def Af (l X Y : ℝ) : ℝ := (X - 11 / 27 + l * (1 - X)) / (2 * (1 - Y))
noncomputable def Bf (l X Y : ℝ) : ℝ := (X + 11 / 27 - l * (3 - X)) / (2 * (1 + Y))
noncomputable def Cf (l X Y : ℝ) : ℝ := (16 / 27 + 2 * l * (1 - X)) / (2 * pp l X Y)
noncomputable def Jf (l X Y : ℝ) : ℝ := (38 / 27 - 2 * l) / (2 * (1 + tl l X Y))
noncomputable def Sf (l X Y : ℝ) : ℝ := Af l X Y + Bf l X Y
noncomputable def Nf (l X Y : ℝ) : ℝ := -Af l X Y + Bf l X Y + Cf l X Y - Jf l X Y
/-- derivatives in `Y` -/
noncomputable def S1 (l X Y : ℝ) : ℝ := Af l X Y / (1 - Y) - Bf l X Y / (1 + Y)
noncomputable def S2 (l X Y : ℝ) : ℝ := 2 * Af l X Y / (1 - Y) ^ 2 + 2 * Bf l X Y / (1 + Y) ^ 2
noncomputable def CJ1 (l X Y : ℝ) : ℝ := l * Cf l X Y / pp l X Y - l * Jf l X Y / (1 + tl l X Y)
noncomputable def CJ2 (l X Y : ℝ) : ℝ :=
  2 * l ^ 2 * Cf l X Y / pp l X Y ^ 2 + 2 * l ^ 2 * Jf l X Y / (1 + tl l X Y) ^ 2
noncomputable def N1 (l X Y : ℝ) : ℝ :=
  -Af l X Y / (1 - Y) - Bf l X Y / (1 + Y) + l * Cf l X Y / pp l X Y + l * Jf l X Y / (1 + tl l X Y)
noncomputable def N2' (l X Y : ℝ) : ℝ :=
  -(2 * Af l X Y / (1 - Y) ^ 2) + 2 * Bf l X Y / (1 + Y) ^ 2 + 2 * l ^ 2 * Cf l X Y / pp l X Y ^ 2
    - 2 * l ^ 2 * Jf l X Y / (1 + tl l X Y) ^ 2

theorem Dd_swap (l X Y : ℝ) : Dd l Y X = Dd l X Y := by unfold Dd gramD tl; ring
theorem pp_eq (l X Y : ℝ) : pp l X Y = 1 - tl l X Y := by unfold pp tl; ring

section basic
variable {l X Y : ℝ}

theorem t_lo (h : Dom l X Y) : 38 / 27 - l ≤ 1 + tl l X Y := by
  unfold tl; nlinarith [h.l0, h.X0, h.Y0]
theorem t_hi (h : Dom l X Y) : tl l X Y ≤ 11 / 27 := by
  unfold tl; nlinarith [mul_nonneg h.l0 (by linarith [h.X1, h.Y1] : 0 ≤ 2 - X - Y)]
theorem p_lo (h : Dom l X Y) : 592 / 1000 + 74 / 100 * l ≤ pp l X Y := by
  unfold pp; nlinarith [mul_nonneg h.l0 (by linarith [h.X1, h.Y1] : 0 ≤ 126 / 100 - X - Y)]
theorem p_hi (h : Dom l X Y) : pp l X Y ≤ 16 / 27 + l := by
  have := t_lo h; rw [pp_eq]; linarith

/-- the numerator of `H` exceeds `.30155 - .1` -/
theorem nH_gt (h : Dom l X Y) : 20155 / 100000 < nH l X Y := by
  have h1 : 30155 / 100000 ≤ (1 - X ^ 2) * Y := by
    have : 6031 / 10000 ≤ 1 - X ^ 2 := by nlinarith [h.X0, h.X1]
    nlinarith [h.Y0]
  have hXY : 1 / 4 ≤ X * Y := by nlinarith [h.X0, h.Y0]
  have hXY' : X * Y ≤ 3969 / 10000 := by nlinarith [h.X0, h.Y0, h.X1, h.Y1]
  have t1 := t_hi h; have t2 := t_lo h; have := h.l1; have := h.X1; have := h.X0; have := h.l0
  have h2 : -(1 / 10) < (l - X) * (tl l X Y - X * Y) := by
    rcases le_total l X with hl | hl
    · nlinarith [mul_nonneg (sub_nonneg.2 hl) (by linarith : 0 ≤ 11 / 27 - 1 / 4 - (tl l X Y - X * Y))]
    · nlinarith [mul_nonneg (sub_nonneg.2 hl) (by linarith : 0 ≤ (tl l X Y - X * Y) + (3969 / 10000 + 193 / 1000))]
  unfold nH; linarith

theorem tl_dY (l X Y : ℝ) : HasDerivAt (fun Y => tl l X Y) l Y := by
  refine HasDerivAt.congr_deriv (f := fun Y => tl l X Y)
    ((((hasDerivAt_id Y).const_sub (2 - X)).const_mul l).const_sub (11 / 27)) ?_
  ring
theorem pp_dY (l X Y : ℝ) : HasDerivAt (fun Y => pp l X Y) (-l) Y := by
  refine HasDerivAt.congr_deriv (f := fun Y => pp l X Y)
    ((((hasDerivAt_id Y).const_sub (2 - X)).const_mul l).const_add (16 / 27)) ?_
  ring
theorem Dd_dY (l X Y : ℝ) : HasDerivAt (fun Y => Dd l X Y) (-2 * nH l X Y) Y := by
  have t := tl_dY l X Y
  have y := hasDerivAt_id Y
  refine HasDerivAt.congr_deriv (f := fun Y => Dd l X Y)
    ((((((t.const_mul 2).mul_const X).mul y).const_add 1).sub (t.pow 2)).sub_const (X ^ 2) |>.sub
      (y.pow 2)) ?_
  simp [nH]; ring

theorem anti_of {g g' : ℝ → ℝ} {a b : ℝ} (h : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y)
    (h' : ∀ y ∈ Icc a b, g' y ≤ 0) (hab : a ≤ b) : g b ≤ g a :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h' x (interior_subset hx)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
theorem mono_of {g g' : ℝ → ℝ} {a b : ℝ} (h : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y)
    (h' : ∀ y ∈ Icc a b, 0 ≤ g' y) (hab : a ≤ b) : g a ≤ g b := by
  have := anti_of (g := fun y => -g y) (g' := fun y => -g' y) (fun y hy => (h y hy).neg)
    (fun y hy => by linarith [h' y hy]) hab
  linarith

/-- `D` decreases in either variable -/
theorem Dd_antiY {Y' : ℝ} (h : Dom l X Y) (h' : Dom l X Y') (hY : Y ≤ Y') : Dd l X Y' ≤ Dd l X Y :=
  anti_of (fun y _ => Dd_dY l X y) (fun y hy => by
    have := nH_gt (l := l) (X := X) (Y := y)
      ⟨h.l0, h.l1, h.X0, h.X1, h.Y0.trans hy.1, hy.2.trans h'.Y1⟩
    linarith) hY
theorem Dd_antiX {X' : ℝ} (h : Dom l X Y) (h' : Dom l X' Y) (hX : X ≤ X') : Dd l X' Y ≤ Dd l X Y := by
  rw [Dd_swap l Y X', Dd_swap l Y X]
  exact Dd_antiY h.swap h'.swap hX

theorem Dd_le (h : Dom l X Y) : Dd l X Y ≤ (3 / 4) ^ 2 := by
  have d1 : Dom l X (1 / 2) := ⟨h.l0, h.l1, h.X0, h.X1, by norm_num, by norm_num⟩
  have d2 : Dom l (1 / 2) (1 / 2) := ⟨h.l0, h.l1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ((Dd_antiY d1 h h.Y0).trans (Dd_antiX d2 d1 h.X0)).trans ?_
  unfold Dd gramD tl; nlinarith [sq_nonneg (11 / 27 - l - 1 / 4)]

/-- at `X = Y = .63`: `D = p (2 - p - 2 (.63)²)`, checked at `λ = 0, .6` by concavity -/
theorem Dd_corner (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) : 175 / 1000 < Dd l (63 / 100) (63 / 100) := by
  have e : Dd l (63 / 100) (63 / 100) = pp l (63 / 100) (63 / 100) *
      (2 - pp l (63 / 100) (63 / 100) - 2 * (63 / 100) ^ 2) := by unfold Dd gramD pp tl; ring
  rw [e]; unfold pp; nlinarith [mul_nonneg hl (sub_nonneg.2 hl')]

theorem Dd_gt (h : Dom l X Y) : 175 / 1000 < Dd l X Y := by
  have d1 : Dom l X (63 / 100) := ⟨h.l0, h.l1, h.X0, h.X1, by norm_num, le_rfl⟩
  have d2 : Dom l (63 / 100) (63 / 100) := ⟨h.l0, h.l1, by norm_num, le_rfl, by norm_num, le_rfl⟩
  exact (Dd_corner h.l0 h.l1).trans_le ((Dd_antiX d1 d2 h.X1).trans (Dd_antiY h d1 h.Y1))
theorem Dd_pos (h : Dom l X Y) : 0 < Dd l X Y := by linarith [Dd_gt h]

theorem H_gt (h : Dom l X Y) : 35 / 100 < Hf l X Y := by
  unfold Hf; rw [lt_div_iff₀ (Dd_pos h)]; linarith [nH_gt h, Dd_le h]
theorem be_pos (h : Dom l X Y) : 0 < be l X Y := by
  refine div_pos ?_ (Dd_pos h)
  nlinarith [sq_nonneg (l - X), h.X0, h.X1]

/-- `H' = 2 H² + β` -/
theorem Hf_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => Hf l X Y) (2 * Hf l X Y ^ 2 + be l X Y) Y := by
  have hD := (Dd_pos h).ne'
  have n : HasDerivAt (fun Y => nH l X Y) (1 - 2 * l * X + l ^ 2) Y := by
    refine HasDerivAt.congr_deriv (f := fun Y => nH l X Y)
      (((hasDerivAt_id Y).const_mul (1 - X ^ 2)).add
        (((tl_dY l X Y).sub ((hasDerivAt_id Y).const_mul X)).const_mul (l - X))) ?_
    ring
  refine HasDerivAt.congr_deriv (f := fun Y => Hf l X Y) (n.div (Dd_dY l X Y) hD) ?_
  unfold Hf be; field_simp; ring

theorem H_mono {Y' : ℝ} (h : Dom l X Y) (h' : Dom l X Y') (hY : Y ≤ Y') : Hf l X Y ≤ Hf l X Y' :=
  mono_of (fun y hy => Hf_dY ⟨h.l0, h.l1, h.X0, h.X1, h.Y0.trans hy.1, hy.2.trans h'.Y1⟩)
    (fun y hy => by
      have := be_pos (l := l) (X := X) (Y := y)
        ⟨h.l0, h.l1, h.X0, h.X1, h.Y0.trans hy.1, hy.2.trans h'.Y1⟩
      positivity) hY

/-- `H` at the last corner; it increases in `λ` -/
noncomputable def Hc (l : ℝ) : ℝ := 1 / 2 * ((126 / 100 - l) / (2 - (16 / 27 + 74 / 100 * l) - 2 * (63 / 100) ^ 2)
  + l / (16 / 27 + 74 / 100 * l))

theorem Hc_mono {l' : ℝ} (hl : 0 ≤ l) (h : l ≤ l') (hl' : l' ≤ 3 / 5) : Hc l ≤ Hc l' := by
  unfold Hc
  have a : (126 / 100 - l) / (2 - (16 / 27 + 74 / 100 * l) - 2 * (63 / 100) ^ 2) ≤
      (126 / 100 - l') / (2 - (16 / 27 + 74 / 100 * l') - 2 * (63 / 100) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num; linarith) (by norm_num; linarith)]; nlinarith
  have b : l / (16 / 27 + 74 / 100 * l) ≤ l' / (16 / 27 + 74 / 100 * l') := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  linarith

/-- on the diagonal `H = ½ ((2X-λ)/(2-p-2X²) + λ/p)`, increasing to the last corner -/
theorem H_le_corner (h : Dom l X Y) (hY : Y ≤ X) : Hf l X Y ≤ Hc l := by
  have dX : Dom l X X := ⟨h.l0, h.l1, h.X0, h.X1, h.X0, h.X1⟩
  refine (H_mono h dX hY).trans ?_
  have hl := h.l0; have hl1 := h.l1; have x0 := h.X0; have x1 := h.X1
  have p0 : 0 < pp l X X := by have := p_lo dX; linarith
  have E0 : 0 < 2 - pp l X X - 2 * X ^ 2 := by
    unfold pp; nlinarith [mul_nonneg hl (by linarith : 0 ≤ X - 1 / 2)]
  have eD : Dd l X X = pp l X X * (2 - pp l X X - 2 * X ^ 2) := by unfold Dd gramD pp tl; ring
  have e : Hf l X X = 1 / 2 * ((2 * X - l) / (2 - pp l X X - 2 * X ^ 2) + l / pp l X X) := by
    unfold Hf; rw [eD, div_eq_iff (by positivity)]
    have : nH l X X = 1 / 2 * ((2 * X - l) * pp l X X + l * (2 - pp l X X - 2 * X ^ 2)) := by
      unfold nH pp tl; ring
    rw [this]; field_simp
  rw [e]; unfold Hc
  have a : (2 * X - l) / (2 - pp l X X - 2 * X ^ 2) ≤
      (126 / 100 - l) / (2 - (16 / 27 + 74 / 100 * l) - 2 * (63 / 100) ^ 2) := by
    apply div_le_div₀ (by linarith) (by linarith) (by norm_num; linarith)
    unfold pp; nlinarith [mul_nonneg (sub_nonneg.2 x1) (by linarith : 0 ≤ 63 / 100 + X - l)]
  have b : l / pp l X X ≤ l / (16 / 27 + 74 / 100 * l) := by
    apply div_le_div_of_nonneg_left hl (by linarith)
    unfold pp; nlinarith [mul_nonneg hl (sub_nonneg.2 x1)]
  linarith

theorem H_lt (h : Dom l X Y) (hY : Y ≤ X) : Hf l X Y < 224 / 100 :=
  ((H_le_corner h hY).trans (Hc_mono h.l0 h.l1 le_rfl)).trans_lt (by unfold Hc; norm_num)
theorem H_lt' (h : Dom l X Y) (hY : Y ≤ X) (hl : l ≤ 1 / 4) : Hf l X Y < 135 / 100 :=
  ((H_le_corner h hY).trans (Hc_mono h.l0 hl (by norm_num))).trans_lt (by unfold Hc; norm_num)

/-! The line `X = .5`; checks at `Y = .63` by concavity in `λ`. -/
theorem line_D (h : Dom l (1 / 2) Y) : 267 / 1000 < Dd l (1 / 2) Y := by
  have d : Dom l (1 / 2) (63 / 100) := ⟨h.l0, h.l1, h.X0, h.X1, by norm_num, le_rfl⟩
  refine lt_of_lt_of_le ?_ (Dd_antiY h d h.Y1)
  unfold Dd gramD tl; nlinarith [mul_nonneg h.l0 (sub_nonneg.2 h.l1)]
theorem line_D' (h : Dom l (1 / 2) Y) (hl : l ≤ 1 / 4) : 436 / 1000 < Dd l (1 / 2) Y := by
  have d : Dom l (1 / 2) (63 / 100) := ⟨h.l0, h.l1, h.X0, h.X1, by norm_num, le_rfl⟩
  refine lt_of_lt_of_le ?_ (Dd_antiY h d h.Y1)
  unfold Dd gramD tl; nlinarith [mul_nonneg h.l0 (sub_nonneg.2 hl)]
theorem line_H (h : Dom l (1 / 2) Y) : Hf l (1 / 2) Y < 165 / 100 := by
  have d : Dom l (1 / 2) (63 / 100) := ⟨h.l0, h.l1, h.X0, h.X1, by norm_num, le_rfl⟩
  refine lt_of_le_of_lt (H_mono h d h.Y1) ?_
  unfold Hf; rw [div_lt_iff₀ (Dd_pos d)]
  unfold nH Dd gramD tl; nlinarith [mul_nonneg h.l0 (sub_nonneg.2 h.l1)]
theorem line_H' (h : Dom l (1 / 2) Y) (hl : l ≤ 1 / 4) : Hf l (1 / 2) Y < 116 / 100 := by
  have d : Dom l (1 / 2) (63 / 100) := ⟨h.l0, h.l1, h.X0, h.X1, by norm_num, le_rfl⟩
  refine lt_of_le_of_lt (H_mono h d h.Y1) ?_
  unfold Hf; rw [div_lt_iff₀ (Dd_pos d)]
  unfold nH Dd gramD tl; nlinarith [mul_nonneg h.l0 (sub_nonneg.2 hl)]
end basic

/-! ### The derivatives of `A, B, C, J` and of `Z U` -/
section deriv
variable {l X Y : ℝ}

theorem Af_dY (h : Dom l X Y) : HasDerivAt (fun Y => Af l X Y) (Af l X Y / (1 - Y)) Y := by
  have : (1 - Y) ≠ 0 := by linarith [h.Y1]
  refine HasDerivAt.congr_deriv (f := fun Y => Af l X Y)
    ((hasDerivAt_const Y (X - 11 / 27 + l * (1 - X))).div
      (((hasDerivAt_id Y).const_sub 1).const_mul 2) (by simpa using this)) ?_
  unfold Af; simp; field_simp
theorem Bf_dY (h : Dom l X Y) : HasDerivAt (fun Y => Bf l X Y) (-(Bf l X Y / (1 + Y))) Y := by
  have : (1 + Y) ≠ 0 := by linarith [h.Y0]
  refine HasDerivAt.congr_deriv (f := fun Y => Bf l X Y)
    ((hasDerivAt_const Y (X + 11 / 27 - l * (3 - X))).div
      (((hasDerivAt_id Y).const_add 1).const_mul 2) (by simpa using this)) ?_
  unfold Bf; simp; field_simp
theorem pp_pos (h : Dom l X Y) : 0 < pp l X Y := by linarith [p_lo h, h.l0]
theorem t1_pos (h : Dom l X Y) : 0 < 1 + tl l X Y := by linarith [t_lo h, h.l1]
theorem Cf_dY (h : Dom l X Y) : HasDerivAt (fun Y => Cf l X Y) (l * Cf l X Y / pp l X Y) Y := by
  have := (pp_pos h).ne'
  refine HasDerivAt.congr_deriv (f := fun Y => Cf l X Y)
    ((hasDerivAt_const Y (16 / 27 + 2 * l * (1 - X))).div ((pp_dY l X Y).const_mul 2)
      (mul_ne_zero two_ne_zero this)) ?_
  unfold Cf; field_simp; ring
theorem Jf_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => Jf l X Y) (-(l * Jf l X Y / (1 + tl l X Y))) Y := by
  have := (t1_pos h).ne'
  refine HasDerivAt.congr_deriv (f := fun Y => Jf l X Y)
    ((hasDerivAt_const Y (38 / 27 - 2 * l)).div (((tl_dY l X Y).const_add 1).const_mul 2)
      (mul_ne_zero two_ne_zero this)) ?_
  unfold Jf; field_simp; ring

theorem ovA_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => Af l X Y / (1 - Y)) (2 * Af l X Y / (1 - Y) ^ 2) Y := by
  have : (1 - Y) ≠ 0 := by linarith [h.Y1]
  refine HasDerivAt.congr_deriv (f := fun Y => Af l X Y / (1 - Y))
    ((Af_dY h).div ((hasDerivAt_id Y).const_sub 1) (by simpa using this)) ?_
  simp; field_simp; ring
theorem ovB_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => Bf l X Y / (1 + Y)) (-(2 * Bf l X Y / (1 + Y) ^ 2)) Y := by
  have : (1 + Y) ≠ 0 := by linarith [h.Y0]
  refine HasDerivAt.congr_deriv (f := fun Y => Bf l X Y / (1 + Y))
    ((Bf_dY h).div ((hasDerivAt_id Y).const_add 1) (by simpa using this)) ?_
  simp; field_simp; ring
theorem ovC_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => l * Cf l X Y / pp l X Y) (2 * l ^ 2 * Cf l X Y / pp l X Y ^ 2) Y := by
  have := (pp_pos h).ne'
  refine HasDerivAt.congr_deriv (f := fun Y => l * Cf l X Y / pp l X Y)
    (((Cf_dY h).const_mul l).div (pp_dY l X Y) this) ?_
  field_simp; ring
theorem ovJ_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => l * Jf l X Y / (1 + tl l X Y))
      (-(2 * l ^ 2 * Jf l X Y / (1 + tl l X Y) ^ 2)) Y := by
  have := (t1_pos h).ne'
  refine HasDerivAt.congr_deriv (f := fun Y => l * Jf l X Y / (1 + tl l X Y))
    (((Jf_dY h).const_mul l).div ((tl_dY l X Y).const_add 1) this) ?_
  field_simp; ring

theorem Sf_dY (h : Dom l X Y) : HasDerivAt (fun Y => Sf l X Y) (S1 l X Y) Y :=
  ((Af_dY h).add (Bf_dY h)).congr_deriv (by unfold S1; ring)
theorem S1_dY (h : Dom l X Y) : HasDerivAt (fun Y => S1 l X Y) (S2 l X Y) Y :=
  ((ovA_dY h).sub (ovB_dY h)).congr_deriv (by unfold S2; ring)
theorem Nf_dY (h : Dom l X Y) : HasDerivAt (fun Y => Nf l X Y) (N1 l X Y) Y :=
  ((((Af_dY h).neg.add (Bf_dY h)).add (Cf_dY h)).sub (Jf_dY h)).congr_deriv (by unfold N1; ring)
theorem N1_dY (h : Dom l X Y) : HasDerivAt (fun Y => N1 l X Y) (N2' l X Y) Y := by
  refine HasDerivAt.congr_deriv (f := fun Y => N1 l X Y) (f' := _)
    ((((ovA_dY h).neg.sub (ovB_dY h)).add (ovC_dY h)).add (ovJ_dY h) |>.congr_of_eventuallyEq ?_) ?_
  · exact Filter.Eventually.of_forall fun y => by simp [N1]; ring
  · unfold N2'; ring
theorem CJ_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => Cf l X Y + Jf l X Y) (CJ1 l X Y) Y :=
  ((Cf_dY h).add (Jf_dY h)).congr_deriv (by unfold CJ1; ring)
theorem CJ1_dY (h : Dom l X Y) : HasDerivAt (fun Y => CJ1 l X Y) (CJ2 l X Y) Y :=
  ((ovC_dY h).sub (ovJ_dY h)).congr_deriv (by unfold CJ2; ring)

/-- `Z = D^{-1/2}`, `Z' = H Z` -/
noncomputable def Zf (l X Y : ℝ) : ℝ := (√(Dd l X Y))⁻¹
theorem Zf_pos (h : Dom l X Y) : 0 < Zf l X Y := inv_pos.2 (sqrt_pos.2 (Dd_pos h))
theorem Zf_dY (h : Dom l X Y) : HasDerivAt (fun Y => Zf l X Y) (Hf l X Y * Zf l X Y) Y := by
  have hD := Dd_pos h
  have hs := sqrt_pos.2 hD
  refine HasDerivAt.congr_deriv (f := fun Y => Zf l X Y)
    (((Dd_dY l X Y).sqrt hD.ne').inv hs.ne') ?_
  have e := sq_sqrt hD.le
  unfold Zf Hf
  generalize √(Dd l X Y) = S at *
  rw [← e]; field_simp

theorem ZU1 {U : ℝ → ℝ} {U1 : ℝ} (h : Dom l X Y) (hU : HasDerivAt U U1 Y) :
    HasDerivAt (fun Y => Zf l X Y * U Y) (Zf l X Y * (U1 + Hf l X Y * U Y)) Y :=
  ((Zf_dY h).mul hU).congr_deriv (by ring)
theorem ZU2 {U U1 : ℝ → ℝ} {U2 : ℝ} (h : Dom l X Y) (hU : HasDerivAt U (U1 Y) Y)
    (hU1 : HasDerivAt U1 U2 Y) :
    HasDerivAt (fun Y => Zf l X Y * (U1 Y + Hf l X Y * U Y))
      (Zf l X Y * (U2 + 2 * Hf l X Y * U1 Y + (3 * Hf l X Y ^ 2 + be l X Y) * U Y)) Y :=
  ((Zf_dY h).mul (hU1.add ((Hf_dY h).mul hU))).congr_deriv (by
    simp only [Pi.add_apply, Pi.mul_apply]; ring)

theorem Dom.tri (h : Dom l X Y) : TriDots (tl l X Y) X Y :=
  ⟨by linarith [t1_pos h], by linarith [t_hi h], by linarith [h.X0], by linarith [h.X1],
    by linarith [h.Y0], by linarith [h.Y1], Dd_pos h⟩

/-- the differentiated cosine rule: `Z⁻¹ (α₁', α₂', α₃') = (S, N, -C-J)` -/
theorem al1_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => ang (tl l X Y) X Y) (Zf l X Y * Sf l X Y) Y := by
  have a : 1 - Y ≠ 0 := by linarith [h.Y1]
  have b : 1 + Y ≠ 0 := by linarith [h.Y0]
  have c : 1 - Y ^ 2 ≠ 0 := by have := mul_ne_zero a b; intro h; apply this; linarith
  refine (hasDerivAt_ang (tl_dY l X Y) (hasDerivAt_const Y X) (hasDerivAt_id Y) h.tri).congr_deriv ?_
  rw [div_eq_inv_mul]; unfold Zf Dd; congr 1
  have : Sf l X Y = (X - tl l X Y * Y) / (1 - Y ^ 2) - l := by
    rw [eq_sub_iff_add_eq, eq_div_iff c]
    unfold Sf Af Bf tl; field_simp; ring
  rw [this]; simp; ring
theorem al2_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => ang X Y (tl l X Y)) (Zf l X Y * Nf l X Y) Y := by
  have a : 1 - Y ≠ 0 := by linarith [h.Y1]
  have b : 1 + Y ≠ 0 := by linarith [h.Y0]
  have c : 1 - Y ^ 2 ≠ 0 := by have := mul_ne_zero a b; intro h; apply this; linarith
  have p := (pp_pos h).ne'
  have q := (t1_pos h).ne'
  have r : 1 - tl l X Y ^ 2 ≠ 0 := by
    have := mul_ne_zero p q; rw [pp_eq] at this; intro h; apply this; linarith
  refine (hasDerivAt_ang (hasDerivAt_const Y X) (hasDerivAt_id Y) (tl_dY l X Y) h.tri.rot).congr_deriv ?_
  rw [gramD_rot, div_eq_inv_mul]; unfold Zf Dd; congr 1
  have e1 : -Af l X Y + Bf l X Y = (tl l X Y - X * Y) / (1 - Y ^ 2) := by
    rw [eq_div_iff c]; unfold Af Bf tl; field_simp; ring
  have e2 : Cf l X Y - Jf l X Y = (Y - X * tl l X Y) / (1 - tl l X Y ^ 2) * l := by
    rw [div_mul_eq_mul_div, eq_div_iff r]; unfold Cf Jf; rw [pp_eq] at *; field_simp
    unfold tl; ring
  have : Nf l X Y = (-Af l X Y + Bf l X Y) + (Cf l X Y - Jf l X Y) := by unfold Nf; ring
  rw [this, e1, e2]; simp
theorem al3_dY (h : Dom l X Y) :
    HasDerivAt (fun Y => ang Y (tl l X Y) X) (Zf l X Y * (-(Cf l X Y + Jf l X Y))) Y := by
  have p := (pp_pos h).ne'
  have q := (t1_pos h).ne'
  have r : 1 - tl l X Y ^ 2 ≠ 0 := by
    have := mul_ne_zero p q; rw [pp_eq] at this; intro h; apply this; linarith
  refine (hasDerivAt_ang (hasDerivAt_id Y) (tl_dY l X Y) (hasDerivAt_const Y X) h.tri.rot.rot).congr_deriv ?_
  rw [gramD_rot, gramD_rot, div_eq_inv_mul]; unfold Zf Dd; congr 1
  have e2 : -(Cf l X Y + Jf l X Y) = -1 + (X - Y * tl l X Y) / (1 - tl l X Y ^ 2) * l := by
    rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff r]; unfold Cf Jf; rw [pp_eq] at *
    field_simp; unfold tl; ring
  rw [e2]; simp
end deriv

end KeplerHand.Ch17
