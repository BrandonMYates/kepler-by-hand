module

public import KeplerHand.Ch9Long.Core
public import KeplerHand.Ch9Long.Close

/-! Chapter 9, section 9 (Uniform13.tex, with interpolate, chord, transfer, verification, prices): formula (3) on the
long interval, for every order of every face, and the stronger test of Section 8 at `t = K`.

Where the steps of the text are:
* (C) and its two lines: `chord_C`, `C_lines`, `above_cubic` (Ch9Long/Bern.lean)
* the table of functionals: `thetaZ` (Data.lean), its entries proved in TableA, TableB, TableC.lean
* condition (W), the bound (B), the table of twelve calculations, `CAB`: `condW`, `BB_ge`, `tableW`, `chord_of_W`,
  `tableCAB`, `chord_CAB` (Chord.lean)
* `Γ_I, T_I, d_I, C_{IJ}, Z_{Ii}, P_*`, the entries `O … V`, `H`: Paper.lean; that they bound every lift choice and both
  penalties: `least_le_pre`, `pre_le`, `pre_leK` (Final.lean)
* (7) = (8): `seven_eq_eight` (Close.lean); the bound of the score by (8): `total_nonneg` (Poly.lean), `core` (Core.lean)
* (S): `transfer_S` (Final.lean)
* the groups and the prices table: `groups`, `prices_hard`, `prices_easy`, `prices_sharp` (Paper.lean), `prices_E`,
  `window_BB` (Close.lean)
* all eight terms are nonnegative: `cols_nonneg`, `cols_nonnegK` (Close.lean)
* formula (3): `longScore`, `longScoreAtK` below; with Chapters 17 to 20 inserted, Ch9Long/Full.lean

The two-ray bound (Ch17), the extra lift and the edge correction (Ch18, Ch19) and the fourth derivative (Ch20) are
hypotheses here. -/

@[expose] public section

namespace KeplerHand.Ch9
open KeplerHand.Long LongCheck

theorem long_G_gt : 0.128388220475 < Ggap := by num_bound
theorem long_G_lt : Ggap < 0.128388220476 := by num_bound

theorem longGap (a b : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b ≤ 1) : 0.74 ≤ 1 - 0.13 * (a + 2 * b) := by linarith

/-- the score on the long interval, written out -/
theorem score_expand (S : Face) (γ : ℝ) (u : Fin 3 → ℝ) {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) (h0 : 0 ≤ f) : scoreWith S ![γ, 0, 0] (longDots a b f) u =
    S.c + (S.w 0 + S.s 0 * u 0) * dev 0 a b f + (S.w 1 + S.s 1 * u 1) * dev 1 a b f
    + (S.w 2 + S.s 2 * u 2) * dev 2 a b f - (S.g 0 - S.m 0 * u 0) * γ
    + (S.P 0 * u 0 + S.P 1 * u 1 + S.P 2 * u 2) + S.A 0 * edgeU a b f
    + S.D 0 * (5 / 54 + 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)))
    + S.E 0 * (3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)))
    + S.H 0 * (3 / 5 * f * (1 - 13 / 100 * (a + 2 * b))) ^ 2
    + S.L 0 * (u 1 + u 2) * (5 / 54 + 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)))
    - S.D 1 * (13 / 100 * (a + b)) - S.D 2 * (13 / 100 * b)
    - (S.N₁ 1 * u 2 + S.N₂ 1 * u 0) * (13 / 100 * (a + b))
    - (S.N₁ 2 * u 0 + S.N₂ 2 * u 1) * (13 / 100 * b) := by
  have hy : 0 ≤ 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)) := by
    have := longGap a b ha hb hab
    exact mul_nonneg (by linarith) (by linarith)
  have p1 : pos (0.5 - lt a b f - 5 / 54) = 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)) := by
    unfold pos lt; rw [max_eq_left] <;> linarith
  have p2 : pos (0.5 - lt a b f) = 5 / 54 + 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)) := by
    unfold pos lt; rw [max_eq_left] <;> linarith
  have p3 : pos (lt a b f - 0.5) = 0 := by unfold pos lt; rw [max_eq_right]; linarith
  have q1 : pos (0.5 - lX a b - 5 / 54) = 0 := by unfold pos lX; rw [max_eq_right]; linarith
  have q2 : pos (0.5 - lX a b) = 0 := by unfold pos lX; rw [max_eq_right]; linarith
  have q3 : pos (lX a b - 0.5) = 13 / 100 * (a + b) := by unfold pos lX; rw [max_eq_left] <;> linarith
  have r1 : pos (0.5 - lY b - 5 / 54) = 0 := by unfold pos lY; rw [max_eq_right]; linarith
  have r2 : pos (0.5 - lY b) = 0 := by unfold pos lY; rw [max_eq_right]; linarith
  have r3 : pos (lY b - 0.5) = 13 / 100 * b := by unfold pos lY; rw [max_eq_left] <;> linarith
  have d0 : del (longDots a b f) 0 = dev 0 a b f := rfl
  have d1 : del (longDots a b f) 1 = dev 1 a b f := rfl
  have d2 : del (longDots a b f) 2 = dev 2 a b f := rfl
  have t0 : longDots a b f 0 = lt a b f := rfl
  have t1 : longDots a b f 1 = lX a b := rfl
  have t2 : longDots a b f 2 = lY b := rfl
  have i1 : (0 : Fin 3) + 1 = 1 := rfl
  have i2 : (0 : Fin 3) + 2 = 2 := rfl
  have i3 : (1 : Fin 3) + 1 = 2 := rfl
  have i4 : (1 : Fin 3) + 2 = 0 := rfl
  have i5 : (2 : Fin 3) + 1 = 0 := rfl
  have i6 : (2 : Fin 3) + 2 = 1 := rfl
  have e0 : edgeT (longDots a b f) 0 = edgeU a b f := by
    unfold edgeT edgeU
    rw [i1, i2, t0, t1, t2, p1]
    rw [show 2 * ((1 - lt a b f) * (1 - lX a b) * (1 - lY b)) =
      2 * (1 - lt a b f) * (1 - lX a b) * (1 - lY b) by ring]
    rw [show 11 / 27 - lt a b f = 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)) by unfold lt; ring]
    ring
  have e1 : edgeT (longDots a b f) 1 = 0 := by unfold edgeT; rw [t1, q1]; simp
  have e2 : edgeT (longDots a b f) 2 = 0 := by unfold edgeT; rw [t2, r1]; simp
  unfold scoreWith trans
  rw [Fin.sum_univ_three, i1, i2, i3, i4, i5, i6, t0, t1, t2, d0, d1, d2, e0, e1, e2, p1, p2, p3,
    q1, q2, q3, r1, r2, r3, show (0.5 : ℝ) - lt a b f = 5 / 54 + 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)) by
      unfold lt; ring, show (0.5 : ℝ) - lX a b = -(13 / 100 * (a + b)) by unfold lX; ring,
    show (0.5 : ℝ) - lY b = -(13 / 100 * b) by unfold lY; ring]
  simp only [Matrix.cons_val, Fin.isValue]
  ring

/-- how the real face and the checked data are related; `ρ, σ` change the first weight and slope -/
structure Rel (S : Face) (D : Dat ℝ) (ρ σ : ℝ) : Prop where
  c : S.c = D.c
  w0 : S.w 0 - ρ = D.w 0 + D.eta
  w1 : S.w 1 = D.w 1
  w2 : S.w 2 = D.w 2
  s0 : S.s 0 + σ = D.s 0
  s1 : S.s 1 = D.s 1
  s2 : S.s 2 = D.s 2
  g : S.g 0 - ρ = D.g
  m : S.m 0 - σ = D.m
  P0 : S.P 0 = D.P 0
  P1 : S.P 1 = D.P 1
  P2 : S.P 2 = D.P 2
  A : S.A 0 = D.A
  D0 : S.D 0 = D.D 0
  D1 : S.D 1 = D.D 1
  D2 : S.D 2 = D.D 2
  E : S.E 0 = D.E
  H : S.H 0 = D.H
  L : S.L 0 = D.L
  N23 : S.N₁ 1 = D.N23
  N21 : S.N₂ 1 = D.N21
  N31 : S.N₁ 2 = D.N31
  N32 : S.N₂ 2 = D.N32
  eta0 : 0 ≤ D.eta
  gm : 13 / 50 * D.m ≤ D.g
  mm : 0 ≤ D.m
  e1 : D.e1 ≤ -(13 / 100) * D.N23
  e1' : D.e1 ≤ 0
  e2 : D.e2 ≤ 111 / 250 * D.L
  e2' : D.e2 ≤ 3 / 5 * D.L
  Gl : D.Gl ≤ Ggap
  Gu : Ggap ≤ D.Gu
  s2n : 0 ≤ D.s 2
  eM : ∀ n, errM D.w D.s n ≤ D.M n
  eA : errA D.w D.s ≤ D.EA
  eB : errB D.w D.s ≤ D.EB

theorem rel_dat (x y z : Lab) (h : IsFace x y z) : Rel (face x y z) (toR (dat x y z)) 0 0 := by
  obtain ⟨-, -, -, hs, -, -, -, hgm, hm⟩ := all_cond x y z h
  have q0 : ∀ x : ℚ, 0 ≤ x → (0 : ℝ) ≤ x := fun x hx => by exact_mod_cast hx
  have heta : (0 : ℝ) ≤ ((dat x y z).eta : ℚ) := q0 _ (le_max_left _ _)
  have e3 : ((dat x y z).w 0 : ℚ) + (dat x y z).eta = vertQ x 0 / 10000 := by
    simp [dat]
  constructor
  case gm => have := (Rat.cast_le (K := ℝ)).2 hgm; push_cast at this; exact this
  case mm => exact q0 _ hm
  case eta0 => exact heta
  case s2n => exact q0 _ (hs 2)
  case w0 =>
    have := congrArg (fun q : ℚ => (q : ℝ)) e3
    push_cast at this
    simp only [face, toR, vert_cast, Matrix.cons_val, Fin.isValue]; linarith
  case e1 =>
    have : (dat x y z).e1 ≤ -(13 / 100) * (dat x y z).N23 := min_le_left _ _
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
  case e1' =>
    have : (dat x y z).e1 ≤ 0 := min_le_right _ _
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
  case e2 =>
    have : (dat x y z).e2 ≤ 111 / 250 * (dat x y z).L := min_le_left _ _
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
  case e2' =>
    have : (dat x y z).e2 ≤ 3 / 5 * (dat x y z).L := min_le_right _ _
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
  case Gl =>
    simp only [toR, dat]; push_cast; linarith [long_G_gt]
  case Gu =>
    simp only [toR, dat]; push_cast; linarith [long_G_lt]
  case eM =>
    have e4 := congrArg (fun q : ℚ => (q : ℝ)) e3
    push_cast at e4
    intro n
    fin_cases n <;> simp only [errM, toR, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;>
      [have e5 : (dat x y z).M 0 = 3 / 50 * (vertQ x 0 / 10000) + 1 / 50 * (dat x y z).s 1 := rfl;
       have e5 : (dat x y z).M 1 = 3 / 50 * (vertQ x 0 / 10000) + 39 / 2500 * (dat x y z).s 0 := rfl;
       have e5 : (dat x y z).M 2 = 3 / 50 * (vertQ x 0 / 10000)
          + 3 / 50 * ((dat x y z).s 0 + (dat x y z).s 2) := rfl] <;>
    · rw [e5]; push_cast; linarith
  case eA =>
    have e4 := congrArg (fun q : ℚ => (q : ℝ)) e3
    push_cast at e4
    have e5 : (dat x y z).EA = 3 / 200 * (vertQ x 0 / 10000 + (dat x y z).s 0) := rfl
    simp only [errA, toR]; rw [e5]; push_cast; linarith
  case eB =>
    have e4 := congrArg (fun q : ℚ => (q : ℝ)) e3
    push_cast at e4
    have e5 : (dat x y z).EB = 21 / 500 * max (vertQ x 0 / 10000 + 57 / 50 * (dat x y z).s 0
      - ((dat x y z).w 1 + (dat x y z).w 2) / 2) 0 := rfl
    simp only [errB, toR]; rw [e5]; push_cast
    rw [show (0.042 : ℝ) = 21 / 500 by norm_num]
    refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (by norm_num)
    linarith
  all_goals
    simp only [face, toR, dat, cT_cast, vert_cast, price_cast, edge_cast, Matrix.cons_val, Fin.isValue]
    push_cast
    ring

theorem rel_datK (x y z : Lab) (h : IsFace x y z) : Rel (face x y z) (toR (datK x y z))
    ((face x y z).g 0) ((face x y z).m 0) := by
  have R := rel_dat x y z h
  obtain ⟨-, -, -, -, -, -, hs, -, -⟩ := all_cond x y z h
  have q0 : ∀ x : ℚ, 0 ≤ x → (0 : ℝ) ≤ x := fun x hx => by exact_mod_cast hx
  have e3 : ((datK x y z).w 0 : ℚ) + (datK x y z).eta = vertQ x 0 / 10000 - vertQ x 2 / 10000 := by
    simp [datK, dat]
  have e4 := congrArg (fun q : ℚ => (q : ℝ)) e3
  push_cast at e4
  have heta : (0 : ℝ) ≤ ((datK x y z).eta : ℚ) := R.eta0
  constructor
  case gm => simp [toR, datK]
  case mm => simp [toR, datK]
  case eta0 => exact R.eta0
  case s2n => exact q0 _ (hs 2)
  case w0 =>
    simp only [face, toR, vert_cast, Matrix.cons_val, Fin.isValue]; linarith
  case s0 =>
    simp only [face, toR, datK, vert_cast, Matrix.cons_val, Fin.isValue]; push_cast; ring
  case g => simp [toR, datK]
  case m => simp [toR, datK]
  case eM =>
    intro n
    fin_cases n <;> simp only [errM, toR, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;>
      [have e5 : (datK x y z).M 0 = 3 / 50 * (vertQ x 0 / 10000 - vertQ x 2 / 10000)
          + 1 / 50 * (datK x y z).s 1 := rfl;
       have e5 : (datK x y z).M 1 = 3 / 50 * (vertQ x 0 / 10000 - vertQ x 2 / 10000)
          + 39 / 2500 * (datK x y z).s 0 := rfl;
       have e5 : (datK x y z).M 2 = 3 / 50 * (vertQ x 0 / 10000 - vertQ x 2 / 10000)
          + 3 / 50 * ((datK x y z).s 0 + (datK x y z).s 2) := rfl] <;>
    · rw [e5]; push_cast; linarith
  case eA =>
    have e5 : (datK x y z).EA = 3 / 200 * (vertQ x 0 / 10000 - vertQ x 2 / 10000
      + (datK x y z).s 0) := rfl
    simp only [errA, toR]; rw [e5]; push_cast; linarith
  case eB =>
    have e5 : (datK x y z).EB = 21 / 500 * max (vertQ x 0 / 10000 - vertQ x 2 / 10000
      + 57 / 50 * (datK x y z).s 0 - ((datK x y z).w 1 + (datK x y z).w 2) / 2) 0 := rfl
    simp only [errB, toR]; rw [e5]; push_cast
    rw [show (0.042 : ℝ) = 21 / 500 by norm_num]
    refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (by norm_num)
    linarith
  exacts [R.c, R.w1, R.w2, R.s1, R.s2, R.P0, R.P1, R.P2, R.A, R.D0, R.D1, R.D2, R.E, R.H, R.L,
    R.N23, R.N21, R.N31, R.N32, R.e1, R.e1', R.e2, R.e2', R.Gl, R.Gu]

/-- comparison of the score with the bound of `LongCheck.core` -/
theorem score_ge (T18 : LiftAngle) {S : Face} {D : Dat ℝ} {ρ σ γ : ℝ} (R : Rel S D ρ σ) (n : Fin 3)
    {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (hγ : (ρ - σ * longLift n a b 0) * γ = (ρ - σ * longLift n a b 0) * dev 0 a b f)
    (hγ' : (D.g - D.m * longLift n a b 0) * γ ≤ (D.g - D.m * longLift n a b 0) * Ggap)
    (hc : 0 ≤ (D.w 0 + D.s 0 * (13 / 50 * lf n 0 a b)) * dev 0 a b f
      + (D.w 1 + D.s 1 * (13 / 50 * lf n 1 a b)) * dev 1 a b f
      + (D.w 2 + D.s 2 * (13 / 50 * lf n 2 a b)) * dev 2 a b f
      + D.A * edgeU a b f + rest D n a b f
      + ![0, 0, 129 / 50 * (13 / 50) ^ 2 * (a * b)] n *
        (D.P 2 - (11 / 50 + 9 / 20 * f) * D.s 2 + D.e1 + 5 / 54 * D.L + f * D.e2)) :
    0 ≤ scoreWith S ![γ, 0, 0] (longDots a b f) (longLift n a b) := by
  rw [score_expand S γ _ ha hb hab h0]
  obtain ⟨sg, -, -⟩ := dev_signs ha hb hab h0 h1
  have hu0 : longLift n a b 0 = 13 / 50 * lf n 0 a b := by
    fin_cases n <;> simp only [longLift, lf, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  have hu1 : longLift n a b 1 = 13 / 50 * lf n 1 a b := by
    fin_cases n <;> simp only [longLift, lf, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  obtain ⟨x, hx⟩ : ∃ x, x = (![0, 0, 129 / 50 * (13 / 50) ^ 2 * (a * b)] : Fin 3 → ℝ) n := ⟨_, rfl⟩
  have hu2 : longLift n a b 2 = 13 / 50 * lf n 2 a b + x := by
    rw [hx]; fin_cases n <;> simp only [longLift, lf, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  have hx0 : 0 ≤ x := by
    rw [hx]; fin_cases n
    · exact le_rfl
    · exact le_rfl
    · show 0 ≤ 129 / 50 * (13 / 50) ^ 2 * (a * b); positivity
  have hl0 : 0 ≤ lf n 0 a b ∧ lf n 0 a b ≤ 1 := by
    fin_cases n <;> simp only [lf, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      constructor <;> linarith
  rw [← hx] at hc
  rw [hu0] at hγ hγ'
  rw [hu0, hu1, hu2]
  -- the credit term
  have c1 : 0 ≤ D.g - D.m * (13 / 50 * lf n 0 a b) := by
    have := mul_le_mul_of_nonneg_left hl0.2 R.mm
    linarith [R.gm]
  have c2 := mul_le_mul_of_nonneg_left R.Gu c1
  -- the reduced weight
  have c3 : D.eta * D.Gl ≤ D.eta * dev 0 a b f := mul_le_mul_of_nonneg_left (R.Gl.trans sg) R.eta0
  -- the extra payment
  have c4 : D.P 2 - (11 / 50 + 9 / 20 * f) * D.s 2 + D.e1 + 5 / 54 * D.L + f * D.e2 ≤
      D.P 2 + D.s 2 * dev 2 a b f - D.N23 * (13 / 100 * (a + b))
        + D.L * (5 / 54 + 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b))) := by
    have k1 := mul_le_mul_of_nonneg_left (T18 a b f ha hb hab h0 h1) R.s2n
    have k2 : D.e1 ≤ -(D.N23 * (13 / 100 * (a + b))) := by
      have i1 := mul_le_mul_of_nonneg_left R.e1 (by linarith : 0 ≤ a + b)
      have i2 := mul_nonneg_of_nonpos_of_nonpos R.e1' (by linarith : a + b - 1 ≤ 0)
      linarith
    have k3 : D.e2 ≤ D.L * (3 / 5 * (1 - 13 / 100 * (a + 2 * b))) := by
      have j1 := longGap a b ha hb hab
      rcases le_total 0 D.L with hL | hL
      · have := mul_le_mul_of_nonneg_left (by linarith : 111 / 250 ≤ 3 / 5 * (1 - 13 / 100 * (a + 2 * b))) hL
        linarith [R.e2]
      · have := mul_le_mul_of_nonpos_left (by linarith : 3 / 5 * (1 - 13 / 100 * (a + 2 * b)) ≤ 3 / 5) hL
        linarith [R.e2']
    have k4 := mul_le_mul_of_nonneg_left k3 h0
    linarith
  have c5 := mul_le_mul_of_nonneg_left c4 hx0
  have w0 : S.w 0 = D.w 0 + D.eta + ρ := by linarith [R.w0]
  have s0 : S.s 0 = D.s 0 - σ := by linarith [R.s0]
  have g0 : S.g 0 = D.g + ρ := by linarith [R.g]
  have m0 : S.m 0 = D.m + σ := by linarith [R.m]
  rw [w0, s0, g0, m0, R.c, R.w1, R.w2, R.s1, R.s2, R.P0, R.P1, R.P2, R.A, R.D0, R.D1, R.D2, R.E, R.H,
    R.L, R.N23, R.N21, R.N31, R.N32]
  unfold rest at hc
  simp only [lift_eq] at hc
  linarith only [hc, c2, c3, c5, hγ, hγ']

/-- Formula (3) on the long interval. -/
theorem longScore (T17 : TwoRay) (T18 : LiftAngle) (T19 : EdgeRay) (T20 : FourthNonpos) : LongScore := by
  intro x y z n a b f hF ha hb hab h0 h1
  obtain ⟨s0, s1, s2⟩ := dev_signs ha hb hab h0 h1
  obtain ⟨d1, d2, hw, hs, hA, -, -, -, -⟩ := all_cond x y z hF
  have q0 : ∀ x : ℚ, 0 ≤ x → (0 : ℝ) ≤ x := fun x hx => by exact_mod_cast hx
  have R := rel_dat x y z hF
  have hw' : ∀ i, 0 ≤ (toR (dat x y z)).w i := fun i => q0 _ (hw i)
  have hs' : ∀ i, 0 ≤ (toR (dat x y z)).s i := fun i => q0 _ (hs i)
  have hA' : 0 ≤ (toR (dat x y z)).A := q0 _ hA
  have e1 : (toR (dat x y z)).w 0 + 0.26 * (toR (dat x y z)).s 0 ≤
      0.8 * ((toR (dat x y z)).w 1 + (toR (dat x y z)).w 2) := by
    have := (Rat.cast_le (K := ℝ)).2 d1; push_cast at this; simp only [toR]; linarith
  have e2 : (toR (dat x y z)).w 2 + 0.26 * (toR (dat x y z)).s 2 ≤
      0.95 * (toR (dat x y z)).w 0 + (toR (dat x y z)).w 1 + (toR (dat x y z)).A / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 d2; push_cast at this; simp only [toR]; linarith
  have G0 : 0 ≤ Ggap := by num_bound
  have hγ : score (face x y z) (longDots a b f) (longLift n a b) =
      scoreWith (face x y z) ![Ggap, 0, 0] (longDots a b f) (longLift n a b) := by
    unfold score
    congr 1
    funext i
    fin_cases i
    · show min Ggap (max (dev 0 a b f) 0) = Ggap
      exact min_eq_left (s0.trans (le_max_left _ _))
    · show min Ggap (max (dev 1 a b f) 0) = 0
      rw [max_eq_right s1, min_eq_right G0]
    · show min Ggap (max (dev 2 a b f) 0) = 0
      rw [max_eq_right s2, min_eq_right G0]
  rw [hγ]
  refine score_ge T18 R n ha hb hab h0 h1 (by ring) le_rfl ?_
  refine core T17 T19 _ n ha hb hab h0 h1 hw' hs' hA' (fun I => ?_) (fun k => ?_) (R.eM n) R.eA R.eB
  · exact above_cubic (T20 _ _ _ n I hw' hs' hA' e1 e2) (low_entry _ n I hw' hs' hA') h0 h1
  · have := cols_nonneg x y z hF n k h0 h1
    simpa only [col_cast] using this

/-- The stronger test at `t = K`. -/
theorem longScoreAtK (T17 : TwoRay) (T18 : LiftAngle) (T19 : EdgeRay) : LongScoreAtK := by
  intro x y z n a b hF ha hb hab
  obtain ⟨-, -, -, -, hA, hw, hs, -, -⟩ := all_cond x y z hF
  have q0 : ∀ x : ℚ, 0 ≤ x → (0 : ℝ) ≤ x := fun x hx => by exact_mod_cast hx
  have R := rel_datK x y z hF
  have hw' : ∀ i, 0 ≤ (toR (datK x y z)).w i := fun i => q0 _ (hw i)
  have hs' : ∀ i, 0 ≤ (toR (datK x y z)).s i := fun i => q0 _ (hs i)
  have hA' : 0 ≤ (toR (datK x y z)).A := q0 _ hA
  have g0 : (toR (datK x y z)).g = 0 := by simp [toR, datK]
  have m0 : (toR (datK x y z)).m = 0 := by simp [toR, datK]
  have b0 : ∀ c : Fin 4 → ℝ, bern c 0 = c 0 := fun c => by unfold bern; ring
  refine score_ge T18 R n ha hb hab le_rfl zero_le_one rfl (by rw [g0, m0]; simp) ?_
  refine core T17 T19 _ n ha hb hab le_rfl zero_le_one hw' hs' hA' (fun I => ?_) (fun k => ?_)
    (R.eM n) R.eA R.eB
  · obtain ⟨d, -, h, -⟩ := low_entry (toR (datK x y z)) n I hw' hs' hA'
    rw [b0]; exact h
  · rw [b0, ← col_cast]; exact q0 _ (cols_nonnegK x y z hF n k)

end KeplerHand.Ch9
