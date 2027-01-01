module

public import Mathlib

/-! Chapter 2, Section 4, "The sum of the angles": the end of the proof of (7).

At fixed `S` the function `2 arctan(√L/M)` is concave in `P` (`phi_concave`): its derivative
`(L_P M - 2 L M_P)/((M²+L)√L)` has decreasing positive numerator (`num_pos`) and increasing
denominator. Hence only the endpoints `P = max(0, .26(S-.26))` and `P = S²/3` matter. There
`2(5+r)²L-(2-5r)²M²` is a polynomial in `z`, and `row_one`, `row_two`, `row_three` are the three
rows of the printed table: lower bounds, in thousandths, for its coefficients. In each row the
first positive nonconstant coefficient covers all later losses (`row_*_nonneg`). -/

@[expose] public section

open Real Set
namespace KeplerHand.Ch2A

noncomputable section

/-- `B₀` -/
def B7 (s : ℝ) : ℝ := 2 + 2 * s - 3 * s ^ 2 - 4 * s ^ 3 - s ^ 4
/-- `L` -/
def L7 (s P : ℝ) : ℝ := 2 + 2 * s - 3 * s ^ 2 - 4 * s ^ 3 - s ^ 4 +
  (10 + 12 * s + 10 / 3 * s ^ 2) * P - P ^ 2
/-- `M` -/
def M7 (s P : ℝ) : ℝ := 5 + 7 * s + 2 * s ^ 2 + (2 + s) * P
/-- `r` -/
def r7 (s P : ℝ) : ℝ := s / 3 + 0.0565 * s ^ 2 - 0.552 * P
/-- the polynomial of the table -/
def F7 (s P : ℝ) : ℝ := 2 * (5 + r7 s P) ^ 2 * L7 s P - (2 - 5 * r7 s P) ^ 2 * M7 s P ^ 2

/-! ### The printed table -/

theorem row_one {z : ℝ} (z0 : 0 ≤ z) : ((1048) * z ^ 2 + (-142) * z ^ 3 + (-419) * z ^ 4 + (-122) * z ^ 5 + (-13) * z ^ 6 + (-1) * z ^ 7 + (-1) * z ^ 8) / 1000 ≤
    F7 (0.26 * z) (0) := by
  rw [← sub_nonneg]
  have : F7 (0.26 * z) (0) - ((1048) * z ^ 2 + (-142) * z ^ 3 + (-419) * z ^ 4 + (-122) * z ^ 5 + (-13) * z ^ 6 + (-1) * z ^ 7 + (-1) * z ^ 8) / 1000 =
      119 / 250000 * z ^ 2 + 105893 / 125000000 * z ^ 3 + 64432301033 / 75000000000000 * z ^ 4 + 802827011777 / 1875000000000000 * z ^ 5 + 112689566415647 / 187500000000000000 * z ^ 6 + 398351458683579 / 781250000000000000 * z ^ 7 + 77593780655601101 / 78125000000000000000 * z ^ 8 := by
    unfold F7 r7 L7 M7; ring
  rw [this]; positivity

theorem row_one_nonneg {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) : 0 ≤ F7 (0.26 * z) (0) := by
  refine le_trans ?_ (row_one z0)
  have h3 : z ^ 3 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h4 : z ^ 4 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h5 : z ^ 5 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h6 : z ^ 6 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h7 : z ^ 7 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h8 : z ^ 8 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have p2 : 0 ≤ z ^ 2 := pow_nonneg z0 _
  have p3 : 0 ≤ z ^ 3 := pow_nonneg z0 _
  have p4 : 0 ≤ z ^ 4 := pow_nonneg z0 _
  have p5 : 0 ≤ z ^ 5 := pow_nonneg z0 _
  have p6 : 0 ≤ z ^ 6 := pow_nonneg z0 _
  have p7 : 0 ≤ z ^ 7 := pow_nonneg z0 _
  have p8 : 0 ≤ z ^ 8 := pow_nonneg z0 _
  linarith

theorem row_two {z : ℝ} (z0 : 0 ≤ z) : ((354) * z ^ 0 + (11340) * z ^ 1 + (-176) * z ^ 2 + (-516) * z ^ 3 + (-306) * z ^ 4 + (-96) * z ^ 5 + (-12) * z ^ 6 + (-1) * z ^ 7 + (-1) * z ^ 8) / 1000 ≤
    F7 (0.26 * (1 + z)) (0.26 ^ 2 * z) := by
  rw [← sub_nonneg]
  have : F7 (0.26 * (1 + z)) (0.26 ^ 2 * z) - ((354) * z ^ 0 + (11340) * z ^ 1 + (-176) * z ^ 2 + (-516) * z ^ 3 + (-306) * z ^ 4 + (-96) * z ^ 5 + (-12) * z ^ 6 + (-1) * z ^ 7 + (-1) * z ^ 8) / 1000 =
      55821643263895251 / 78125000000000000000 * z ^ 0 + 48677868673795693 / 52734375000000000000 * z ^ 1 + 115646648053569675413 / 421875000000000000000000 * z ^ 2 + 3164611518078548503 / 4687500000000000000000 * z ^ 3 + 71692574767906262239 / 84375000000000000000000 * z ^ 4 + 56303835441113294669 / 105468750000000000000000 * z ^ 5 + 26994698544924753493 / 28125000000000000000000 * z ^ 6 + 2296367019418148663 / 4687500000000000000000 * z ^ 7 + 15489914045539032919 / 15625000000000000000000 * z ^ 8 := by
    unfold F7 r7 L7 M7; ring
  rw [this]; positivity

theorem row_two_nonneg {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) : 0 ≤ F7 (0.26 * (1 + z)) (0.26 ^ 2 * z) := by
  refine le_trans ?_ (row_two z0)
  have h2 : z ^ 2 ≤ z ^ 1 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h3 : z ^ 3 ≤ z ^ 1 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h4 : z ^ 4 ≤ z ^ 1 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h5 : z ^ 5 ≤ z ^ 1 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h6 : z ^ 6 ≤ z ^ 1 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h7 : z ^ 7 ≤ z ^ 1 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h8 : z ^ 8 ≤ z ^ 1 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have p1 : 0 ≤ z ^ 1 := pow_nonneg z0 _
  have p2 : 0 ≤ z ^ 2 := pow_nonneg z0 _
  have p3 : 0 ≤ z ^ 3 := pow_nonneg z0 _
  have p4 : 0 ≤ z ^ 4 := pow_nonneg z0 _
  have p5 : 0 ≤ z ^ 5 := pow_nonneg z0 _
  have p6 : 0 ≤ z ^ 6 := pow_nonneg z0 _
  have p7 : 0 ≤ z ^ 7 := pow_nonneg z0 _
  have p8 : 0 ≤ z ^ 8 := pow_nonneg z0 _
  linarith

theorem row_three {z : ℝ} (z0 : 0 ≤ z) : ((15182) * z ^ 2 + (2697) * z ^ 3 + (-3042) * z ^ 4 + (-491) * z ^ 5 + (85) * z ^ 6 + (-3) * z ^ 7 + (-9) * z ^ 8 + (-2) * z ^ 9 + (-1) * z ^ 10) / 1000 ≤
    F7 (0.52 * z) ((0.52 * z) ^ 2 / 3) := by
  rw [← sub_nonneg]
  have : F7 (0.52 * z) ((0.52 * z) ^ 2 / 3) - ((15182) * z ^ 2 + (2697) * z ^ 3 + (-3042) * z ^ 4 + (-491) * z ^ 5 + (85) * z ^ 6 + (-3) * z ^ 7 + (-9) * z ^ 8 + (-2) * z ^ 9 + (-1) * z ^ 10) / 1000 =
      3 / 3125 * z ^ 2 + 441 / 781250 * z ^ 3 + 361399571 / 562500000000 * z ^ 4 + 2713581899 / 7031250000000 * z ^ 5 + 2177654369261 / 3164062500000000 * z ^ 6 + 1000823015821 / 1582031250000000 * z ^ 7 + 17496487684843 / 39550781250000000 * z ^ 8 + 8897341910377 / 13732910156250000 * z ^ 9 + 570510458355639 / 610351562500000000 * z ^ 10 := by
    unfold F7 r7 L7 M7; ring
  rw [this]; positivity

theorem row_three_nonneg {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) : 0 ≤ F7 (0.52 * z) ((0.52 * z) ^ 2 / 3) := by
  refine le_trans ?_ (row_three z0)
  have h3 : z ^ 3 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h4 : z ^ 4 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h5 : z ^ 5 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h6 : z ^ 6 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h7 : z ^ 7 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h8 : z ^ 8 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h9 : z ^ 9 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have h10 : z ^ 10 ≤ z ^ 2 := pow_le_pow_of_le_one z0 z1 (by norm_num)
  have p2 : 0 ≤ z ^ 2 := pow_nonneg z0 _
  have p3 : 0 ≤ z ^ 3 := pow_nonneg z0 _
  have p4 : 0 ≤ z ^ 4 := pow_nonneg z0 _
  have p5 : 0 ≤ z ^ 5 := pow_nonneg z0 _
  have p6 : 0 ≤ z ^ 6 := pow_nonneg z0 _
  have p7 : 0 ≤ z ^ 7 := pow_nonneg z0 _
  have p8 : 0 ≤ z ^ 8 := pow_nonneg z0 _
  have p9 : 0 ≤ z ^ 9 := pow_nonneg z0 _
  have p10 : 0 ≤ z ^ 10 := pow_nonneg z0 _
  linarith

/-- the three rows at the endpoints of `P` -/
theorem F7_lower {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.52) : 0 ≤ F7 s (max 0 (0.26 * (s - 0.26))) := by
  rcases le_total s 0.26 with h | h
  · rw [max_eq_left (by linarith)]
    have := row_one_nonneg (z := s / 0.26) (by positivity) ((div_le_one (by norm_num)).2 h)
    rwa [mul_div_cancel₀ _ (by norm_num : (0.26:ℝ) ≠ 0)] at this
  · rw [max_eq_right (by linarith)]
    have := row_two_nonneg (z := s / 0.26 - 1) (by rw [sub_nonneg, one_le_div (by norm_num)]; exact h)
      (by rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; linarith)
    have e1 : 0.26 * (1 + (s / 0.26 - 1)) = s := by ring
    have e2 : 0.26 ^ 2 * (s / 0.26 - 1) = 0.26 * (s - 0.26) := by ring
    rwa [e1, e2] at this

theorem F7_upper {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.52) : 0 ≤ F7 s (s ^ 2 / 3) := by
  have := row_three_nonneg (z := s / 0.52) (by positivity) ((div_le_one (by norm_num)).2 s1)
  rwa [mul_div_cancel₀ _ (by norm_num : (0.52:ℝ) ≠ 0)] at this

/-! ### Concavity in `P` -/

variable {s P : ℝ}

/-- `B₀` is positive on `[0,.52]` -/
theorem B7_pos (s0 : 0 ≤ s) (s1 : s ≤ 0.52) : 1 ≤ B7 s ∧ B7 s ≤ 2 + 2 * s := by
  unfold B7
  have h2 : s ^ 2 ≤ 0.52 * s := by nlinarith
  have h3 : s ^ 3 ≤ 0.52 ^ 2 * s := by nlinarith
  have h4 : s ^ 4 ≤ 0.52 ^ 3 * s := by nlinarith [mul_le_mul_of_nonneg_left h3 s0]
  constructor
  · norm_num at *; linarith
  · have : 0 ≤ s ^ 2 := by positivity
    have : 0 ≤ s ^ 3 := by positivity
    have : 0 ≤ s ^ 4 := by positivity
    linarith

theorem L7_pos (s0 : 0 ≤ s) (s1 : s ≤ 0.52) (P0 : 0 ≤ P) (P1 : P ≤ 0.1) : 1 ≤ L7 s P := by
  have := (B7_pos s0 s1).1
  have h : L7 s P = B7 s + (10 + 12 * s + 10 / 3 * s ^ 2 - P) * P := by unfold L7 B7; ring
  have : 0 ≤ (10 + 12 * s + 10 / 3 * s ^ 2 - P) * P :=
    mul_nonneg (by nlinarith [sq_nonneg s]) P0
  linarith

theorem M7_pos (s0 : 0 ≤ s) (P0 : 0 ≤ P) : 5 ≤ M7 s P := by
  have : 0 ≤ 7 * s + 2 * s ^ 2 + (2 + s) * P := by positivity
  unfold M7; linarith

/-- `L_P` -/
def LP (s P : ℝ) : ℝ := 10 + 12 * s + 10 / 3 * s ^ 2 - 2 * P

/-- the numerator `L_P M - 2 L M_P` is affine in `P`, and decreasing -/
theorem num_eq : LP s P * M7 s P - 2 * L7 s P * (2 + s) =
    (10 + 12 * s + 10 / 3 * s ^ 2) * (5 + 7 * s + 2 * s ^ 2) - 2 * B7 s * (2 + s) -
      ((10 + 12 * s + 10 / 3 * s ^ 2) * (2 + s) + 2 * (5 + 7 * s + 2 * s ^ 2)) * P := by
  unfold LP M7 L7 B7; ring

theorem num_pos (s0 : 0 ≤ s) (s1 : s ≤ 0.52) (P0 : 0 ≤ P) (P1 : P ≤ 0.1) :
    0 ≤ LP s P * M7 s P - 2 * L7 s P * (2 + s) := by
  rw [num_eq]
  have b := (B7_pos s0 s1).2
  have k : 0 ≤ (10 + 12 * s + 10 / 3 * s ^ 2) * (2 + s) + 2 * (5 + 7 * s + 2 * s ^ 2) := by
    positivity
  have h1 := mul_le_mul_of_nonneg_left P1 k
  have h2 := mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ 2 + s)
  have : 0 ≤ s ^ 2 := by positivity
  have : 0 ≤ s ^ 3 := by positivity
  have : 0 ≤ s ^ 4 := by positivity
  nlinarith

theorem phi_deriv (L : 0 < L7 s P) (M : 0 < M7 s P) :
    HasDerivAt (fun P => arctan (√(L7 s P) / M7 s P))
      ((LP s P * M7 s P - 2 * L7 s P * (2 + s)) /
        (2 * ((M7 s P ^ 2 + L7 s P) * √(L7 s P)))) P := by
  have h := hasDerivAt_id P
  have dL : HasDerivAt (fun P => L7 s P) (LP s P) P := by
    refine (((h.const_mul (10 + 12 * s + 10 / 3 * s ^ 2)).const_add
      (2 + 2 * s - 3 * s ^ 2 - 4 * s ^ 3 - s ^ 4)).sub (h.pow 2)).congr_deriv ?_
    simp [LP]
  have dM : HasDerivAt (fun P => M7 s P) (2 + s) P := by
    refine ((h.const_mul (2 + s)).const_add (5 + 7 * s + 2 * s ^ 2)).congr_deriv ?_
    simp
  refine ((dL.sqrt L.ne').div dM M.ne').arctan.congr_deriv ?_
  have R := Real.sqrt_pos.2 L
  have R2 := Real.sq_sqrt L.le
  simp only [Pi.div_apply]
  rw [div_pow, R2]
  generalize √(L7 s P) = R at *
  rw [← R2]
  field_simp

/-- `arctan(√L/M)` is concave in `P` -/
theorem phi_concave (s0 : 0 ≤ s) (s1 : s ≤ 0.52) :
    ConcaveOn ℝ (Icc 0 0.1) fun P => arctan (√(L7 s P) / M7 s P) := by
  have D : ∀ P ∈ Icc (0:ℝ) 0.1, _ := fun P hP =>
    phi_deriv (s := s) (P := P) (by linarith [L7_pos s0 s1 hP.1 hP.2]) (by linarith [M7_pos s0 hP.1])
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun P hP => (D P hP).continuousAt.continuousWithinAt)
    (fun P hP => (D P (interior_subset hP)).differentiableAt.differentiableWithinAt) ?_
  intro P hP Q hQ PQ
  have hP := interior_subset hP
  have hQ := interior_subset hQ
  rw [(D P hP).deriv, (D Q hQ).deriv]
  have LP1 := L7_pos s0 s1 hP.1 hP.2
  have MP1 := M7_pos s0 hP.1
  have L01 : L7 s P ≤ L7 s Q := by
    have : L7 s Q - L7 s P = (10 + 12 * s + 10 / 3 * s ^ 2 - P - Q) * (Q - P) := by unfold L7; ring
    have : 0 ≤ (10 + 12 * s + 10 / 3 * s ^ 2 - P - Q) * (Q - P) :=
      mul_nonneg (by nlinarith [sq_nonneg s, hP.2, hQ.2]) (by linarith)
    linarith
  have M01 : M7 s P ≤ M7 s Q := by unfold M7; nlinarith
  have RP := Real.sqrt_pos.2 (by linarith : 0 < L7 s P)
  have R01 := Real.sqrt_le_sqrt L01
  have : 0 ≤ M7 s Q ^ 2 + L7 s Q := by nlinarith
  refine div_le_div₀ (num_pos s0 s1 hP.1 hP.2) ?_ (by positivity) (by gcongr)
  rw [num_eq, num_eq]
  have : 0 ≤ (10 + 12 * s + 10 / 3 * s ^ 2) * (2 + s) + 2 * (5 + 7 * s + 2 * s ^ 2) := by positivity
  nlinarith

/-! ### Subtracting arctangents at an endpoint -/

theorem arctan_shift {A q w : ℝ} (A0 : 0 ≤ A) (q0 : 0 ≤ q) (w0 : 0 ≤ w)
    (h : A - w ≤ q * (1 + A * w)) : arctan A ≤ w + arctan q := by
  have aw : arctan w ≤ w := by
    have := le_tan (arctan_nonneg.2 w0) (arctan_lt_pi_div_two w)
    rwa [tan_arctan] at this
  have : arctan A - arctan w ≤ arctan q := by
    have e : arctan A - arctan w = arctan ((A - w) / (1 + A * w)) := by
      have k : A * (-w) < 1 := by nlinarith [mul_nonneg A0 w0]
      have := arctan_add k
      rw [arctan_neg] at this
      rw [sub_eq_add_neg, this]; congr 1; ring
    rw [e]
    refine arctan_strictMono.monotone ?_
    rw [div_le_iff₀ (by positivity)]; exact h
  linarith

/-- the endpoint inequality, from the sign of the polynomial of the table -/
theorem endpoint7 (s0 : 0 ≤ s) (s1 : s ≤ 0.52) (P0 : 0 ≤ P) (P1 : P ≤ s ^ 2 / 3)
    (F : 0 ≤ F7 s P) :
    arctan (√2 / 5) ≤ √2 / 2 * r7 s P + arctan (√(L7 s P) / M7 s P) := by
  have P2 : P ≤ 0.1 := by nlinarith
  have r0 : 0 ≤ r7 s P := by unfold r7; nlinarith
  have L0 := L7_pos s0 s1 P0 P2
  have M0 := M7_pos s0 P0
  have F' : (2 - 5 * r7 s P) ^ 2 * M7 s P ^ 2 ≤ 2 * (5 + r7 s P) ^ 2 * L7 s P := by
    unfold F7 at F; linarith
  have q2 : (0:ℝ) < √2 := by positivity
  have sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sB2 := Real.sq_sqrt (by linarith : 0 ≤ L7 s P)
  have lin : √2 * ((2 - 5 * r7 s P) * M7 s P) ≤ 2 * (5 + r7 s P) * √(L7 s P) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow (2 * (5 + r7 s P)), sq2, sB2, mul_pow]; linarith
  have M' : 0 < M7 s P := by linarith
  refine arctan_shift (A := √2 / 5) (q := √(L7 s P) / M7 s P) (w := √2 / 2 * r7 s P)
    (by positivity) (by positivity) (by positivity) ?_
  have : 1 + √2 / 5 * (√2 / 2 * r7 s P) = 1 + r7 s P / 5 := by
    linear_combination r7 s P / 10 * sq2
  rw [this, div_mul_eq_mul_div (√(L7 s P)), le_div_iff₀ M']
  linarith

/-- (7) for `L`, `M` in place of `B`, `N` -/
theorem core7L (s0 : 0 ≤ s) (s1 : s ≤ 0.52) (P0 : 0 ≤ P) (P1 : P ≤ s ^ 2 / 3)
    (P2 : 0.26 * (s - 0.26) ≤ P) :
    arctan (√2 / 5) ≤ √2 / 2 * r7 s P + arctan (√(L7 s P) / M7 s P) := by
  have lo : max 0 (0.26 * (s - 0.26)) ≤ P := max_le P0 P2
  have h3 : s ^ 2 / 3 ≤ 0.1 := by nlinarith
  have E1 := endpoint7 s0 s1 (le_max_left _ _) (lo.trans P1) (F7_lower s0 s1)
  have E2 := endpoint7 s0 s1 (by positivity) le_rfl (F7_upper s0 s1)
  -- the target is affine in `P`
  have aff : ConcaveOn ℝ (Icc 0 0.1) fun P => √2 / 2 * r7 s P := by
    refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    have : b = 1 - a := by linarith
    subst this
    simp only [smul_eq_mul, r7]; ring
  have C := aff.add (phi_concave s0 s1)
  have seg : P ∈ segment ℝ (max 0 (0.26 * (s - 0.26))) (s ^ 2 / 3) := by
    rw [segment_eq_Icc (lo.trans P1)]; exact ⟨lo, P1⟩
  have := C.ge_on_segment (x := max 0 (0.26 * (s - 0.26))) (y := s ^ 2 / 3)
    ⟨le_max_left _ _, (lo.trans P1).trans h3⟩ ⟨by positivity, h3⟩ seg
  exact (le_min E1 E2).trans this

end

end KeplerHand.Ch2A
