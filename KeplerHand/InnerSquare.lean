module

public import KeplerHand.InnerSquare.Angles
public import KeplerHand.Contracts.Square

/-! Chapter 11 (`SmallSquare.tex`), "Moving to an axis": `InnerSquareMotion`.
`innerBound` is the right side of the display there, `inner_table` is column `I` of the table in
Chapter 9, section 7 ("Arithmetic for the two squares"), in units of `10⁻⁵`. -/

@[expose] public section

namespace KeplerHand.Ch9
open Real KeplerHand.InnerSquare

/-- `∑ min(.64 Cᵢ, .95 Cᵢ) + D₁ + D₂ + .26 min(0, L₁, L₂)`, `Cᵢ = wᵢ - gᵢ - w₃/2` -/
noncomputable def innerBound (F : Face) : ℝ :=
  min (0.64 * (F.w 0 - F.g 0 - F.w 2 / 2)) (0.95 * (F.w 0 - F.g 0 - F.w 2 / 2))
    + min (0.64 * (F.w 1 - F.g 1 - F.w 2 / 2)) (0.95 * (F.w 1 - F.g 1 - F.w 2 / 2))
    + F.D 0 + F.D 1 + 0.26 * min 0 (min (F.L 0) (F.L 1))

/-- the printed column `I` -/
def innerCol (x y z : Lab) : ℝ :=
  if x = .X ∨ y = .X ∨ z = .X then 7382
  else if x = .A ∨ y = .A ∨ z = .A then
    (if x = .C ∨ y = .C ∨ z = .C then 81 else 5402)
  else if x = .C ∨ y = .C ∨ z = .C then 2145
  else if x = .E ∨ y = .E ∨ z = .E then
    (if x = .B ∨ y = .B ∨ z = .B then 21553 else 10747)
  else 10368

structure InnerOK (F : Face) : Prop where
  w2 : 0 ≤ F.w 2
  s0 : 0 ≤ F.s 0
  m0 : 0 ≤ F.m 0
  g0 : 0.26 * F.m 0 ≤ F.g 0
  g1 : 0 ≤ F.g 1

set_option maxHeartbeats 4000000 in
/-- column `I` of the table: the minimum over the orders of the face, rounded down -/
theorem inner_table (x y z : Lab) (h : IsFace x y z) :
    innerCol x y z / 100000 ≤ innerBound (face x y z) := by
  revert h
  cases x <;> cases y <;> cases z <;> intro h <;>
  first
  | (exfalso; revert h; decide)
  | (clear h; norm_num [innerCol, innerBound, face, vert, edge, edge₀, min_def])

set_option maxHeartbeats 4000000 in
theorem innerOK (x y z : Lab) : InnerOK (face x y z) := by
  constructor
  all_goals cases x <;> cases y <;> cases z <;> norm_num [face, vert]

theorem innerCol_pos (x y z : Lab) : 0 < innerCol x y z := by
  unfold innerCol; split_ifs <;> norm_num

theorem min_mul_le {C e a : ℝ} (h1 : 0.64 * e ≤ a) (h2 : a ≤ 0.95 * e) :
    min (0.64 * C) (0.95 * C) * e ≤ C * a := by
  have he : 0 ≤ e := by linarith
  rcases le_total 0 C with h | h
  · have := mul_le_mul_of_nonneg_right (min_le_left (0.64 * C) (0.95 * C)) he
    nlinarith [mul_le_mul_of_nonneg_left h1 h]
  · have := mul_le_mul_of_nonneg_right (min_le_right (0.64 * C) (0.95 * C)) he
    nlinarith [mul_le_mul_of_nonpos_left h2 h]

theorem cap_mono {G p q : ℝ} (h : p ≤ q) :
    0 ≤ min G (pos q) - min G (pos p) ∧ min G (pos q) - min G (pos p) ≤ q - p := by
  unfold pos
  have h1 : max p 0 ≤ max q 0 := max_le_max h le_rfl
  have h2 : max q 0 ≤ max p 0 + (q - p) :=
    max_le (by linarith [le_max_left p 0]) (by linarith [le_max_right p 0])
  refine ⟨sub_nonneg.2 (min_le_min le_rfl h1), ?_⟩
  have : min G (max q 0) - (q - p) ≤ min G (max p 0) :=
    le_min (by linarith [min_le_left G (max q 0)]) (by linarith [min_le_right G (max q 0)])
  linarith

/-- the score in the inner square, written out -/
theorem score_inner (F : Face) {x y u : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 5 / 54) (hy : 0 ≤ y)
    (hy' : y ≤ 5 / 54) (hu : 0 ≤ u) (h3 : ang ((1 + u) / 2) (0.5 - x) (0.5 - y) ≤ Astar) :
    score F (sqDots x y u) (sqLift u) =
      F.c + F.P 0 * u + F.D 2 * (-u / 2) - F.N₁ 2 * u * (u / 2) - F.g 2 * min Ggap 0
      + (F.w 0 + F.s 0 * u) * (ang (0.5 - x) (0.5 - y) ((1 + u) / 2) - Astar)
      - (F.g 0 - F.m 0 * u) * min Ggap (pos (ang (0.5 - x) (0.5 - y) ((1 + u) / 2) - Astar))
      + F.w 1 * (ang (0.5 - y) ((1 + u) / 2) (0.5 - x) - Astar)
      - F.g 1 * min Ggap (pos (ang (0.5 - y) ((1 + u) / 2) (0.5 - x) - Astar))
      + F.w 2 * (ang ((1 + u) / 2) (0.5 - x) (0.5 - y) - Astar)
      + F.D 0 * x + F.D 1 * y + F.L 1 * u * y := by
  have p1 : pos (ang ((1 + u) / 2) (0.5 - x) (0.5 - y) - Astar) = 0 := max_eq_right (by linarith)
  have p2 : pos (0.5 - (0.5 - x) - 5 / 54) = 0 := max_eq_right (by linarith)
  have p3 : pos (0.5 - (0.5 - y) - 5 / 54) = 0 := max_eq_right (by linarith)
  have p4 : pos (0.5 - (1 + u) / 2 - 5 / 54) = 0 := max_eq_right (by linarith)
  have p5 : pos (0.5 - (0.5 - y)) = y := by
    rw [show (0.5 : ℝ) - (0.5 - y) = y by ring]; exact max_eq_left hy
  have p6 : pos ((1 + u) / 2 - 0.5) = u / 2 := by
    rw [show (1 + u) / 2 - 0.5 = u / 2 by ring]; exact max_eq_left (by linarith)
  have p7 : pos (0.5 - y - 0.5) = 0 := max_eq_right (by linarith)
  have p8 : pos (0.5 - (1 + u) / 2) = 0 := max_eq_right (by linarith)
  simp only [score, scoreWith, Fin.sum_univ_three, del, edgeT, trans, sqDots, sqLift, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, p1, p2, p3, p4, p5, p6, p7, p8]
  ring

theorem innerSquareMotion (hAD : AngDeriv) : InnerSquareMotion := by
  intro a b c x y u e hf hu hu' hx hy he hex hey
  have K := innerOK a b c
  have tab : 0 ≤ innerBound (face a b c) :=
    le_trans (div_nonneg (innerCol_pos a b c).le (by norm_num)) (inner_table a b c hf)
  generalize face a b c = F at K tab
  have T0 : 1 / 2 ≤ (1 + u) / 2 := by linarith
  have T1 : (1 + u) / 2 ≤ 63 / 100 := by linarith
  have q1 := third_le (t := 0.5 - x) (v := 0.5 - y) (by linarith) (by linarith) (by linarith)
    (by linarith) T0
  have q2 := third_le (t := 0.5 - (x - e)) (v := 0.5 - (y - e)) (by linarith) (by linarith)
    (by linarith) (by linarith) T0
  rw [score_inner F (by linarith) hx (by linarith) hy hu q1,
    score_inner F (by linarith) (by linarith) (by linarith) (by linarith) hu q2]
  obtain ⟨⟨i1, i2⟩, ⟨i3, i4⟩, i5⟩ := increments hAD (t := 0.5 - x) (v := 0.5 - y) he (by linarith)
    (by linarith) (by linarith) (by linarith) T0 T1
  rw [show 0.5 - x + e = 0.5 - (x - e) by ring, show 0.5 - y + e = 0.5 - (y - e) by ring] at *
  generalize ang (0.5 - x) (0.5 - y) ((1 + u) / 2) = α₁ at *
  generalize ang (0.5 - (x - e)) (0.5 - (y - e)) ((1 + u) / 2) = β₁ at *
  generalize ang (0.5 - y) ((1 + u) / 2) (0.5 - x) = α₂ at *
  generalize ang (0.5 - (y - e)) ((1 + u) / 2) (0.5 - (x - e)) = β₂ at *
  generalize ang ((1 + u) / 2) (0.5 - x) (0.5 - y) = α₃ at *
  generalize ang ((1 + u) / 2) (0.5 - (x - e)) (0.5 - (y - e)) = β₃ at *
  have e1 : 0 ≤ α₁ - β₁ := le_trans (by positivity) i1
  have e2 : 0 ≤ α₂ - β₂ := le_trans (by positivity) i3
  obtain ⟨c1, c2⟩ := cap_mono (G := Ggap) (p := β₁ - Astar) (q := α₁ - Astar) (by linarith)
  obtain ⟨c3, c4⟩ := cap_mono (G := Ggap) (p := β₂ - Astar) (q := α₂ - Astar) (by linarith)
  generalize min Ggap (pos (α₁ - Astar)) = γ₁ at *
  generalize min Ggap (pos (β₁ - Astar)) = η₁ at *
  generalize min Ggap (pos (α₂ - Astar)) = γ₂ at *
  generalize min Ggap (pos (β₂ - Astar)) = η₂ at *
  have cmp' : 0 ≤ (F.w 0 - F.g 0 - F.w 2 / 2) * (α₁ - β₁) + (F.w 1 - F.g 1 - F.w 2 / 2) * (α₂ - β₂)
      + (F.D 0 + F.D 1 + F.L 1 * u) * e := by
    have t1 := min_mul_le (C := F.w 0 - F.g 0 - F.w 2 / 2) i1 i2
    have t2 := min_mul_le (C := F.w 1 - F.g 1 - F.w 2 / 2) i3 i4
    have t3 : 0.26 * min 0 (min (F.L 0) (F.L 1)) ≤ F.L 1 * u := by
      have a1 := min_le_left 0 (min (F.L 0) (F.L 1))
      have a2 := (min_le_right 0 (min (F.L 0) (F.L 1))).trans (min_le_right _ _)
      nlinarith [mul_le_mul_of_nonneg_right a2 hu, mul_le_mul_of_nonpos_left hu' a1]
    have t4 := mul_nonneg tab he
    have t5 := mul_le_mul_of_nonneg_right t3 he
    unfold innerBound at t4
    linarith
  have g' : 0 ≤ F.g 0 - F.m 0 * u := by nlinarith [K.g0, K.m0]
  have f1 := mul_le_mul_of_nonneg_left c2 g'
  have f2 := mul_le_mul_of_nonneg_left c4 K.g1
  have f3 := mul_nonneg K.w2 i5
  have f4 := mul_nonneg (mul_nonneg K.s0 hu) e1
  have f5 := mul_nonneg (mul_nonneg K.m0 hu) e1
  linarith

end KeplerHand.Ch9
