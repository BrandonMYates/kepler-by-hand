module

public import KeplerHand.Ch9Long.Full
public import KeplerHand.Ch9Long.Close
public import KeplerHand.Contracts.LongDefs

/-! Chapter 9, section 9: further statements of the text as printed. Nothing depends on this file.

`lam j` is `l_j`, `lam2 j` is `q'_j`, `TT, dd, CC, bb, tt, ZZ, Pstar, Gam` are the printed letters (Ch9Long/Paper.lean). -/

@[expose] public section

namespace KeplerHand.Ch9.LongPrinted
open Real KeplerHand KeplerHand.Ch9 KeplerHand.Long KeplerHand.Ch9.LongCheck
set_option linter.all false

/-- `t, X, Y, g` in the variables `a, b`: `v = .13(a+2b)`, `g = 1-v = 2-X-Y`, `X - Y = .13a = d`, `K - t = .6fg` -/
theorem long_vars (a b f : ℝ) : lX a b - lY b = 0.13 * a ∧ 2 - lX a b - lY b = 1 - 0.13 * (a + 2 * b) ∧
    11/27 - lt a b f = 0.6 * f * (1 - 0.13 * (a + 2 * b)) := by
  unfold lX lY lt; exact ⟨by ring, by ring, by ring⟩
/-- `U_* = λ²g²(p-g)/M`, `p = 1-t`, `λ = .6f` -/
theorem U_star (a b f : ℝ) : edgeU a b f =
    (0.6 * f) ^ 2 * (1 - 0.13 * (a + 2 * b)) ^ 2 * ((1 - lt a b f) - (1 - 0.13 * (a + 2 * b))) /
      √(2 * (1 - lt a b f) * (1 - lX a b) * (1 - lY b)) := by
  unfold edgeU
  congr 1
  rw [(long_vars a b f).2.2, show 1 - 0.13 * (a + 2 * b) = 2 - lX a b - lY b from ((long_vars a b f).2.1).symm]
  ring
/-- the printed lift choices `ℓ₀ = e(0,b,s)`, `ℓ₁ = e(s,0,0)`, `ℓ₂ = e(b,0,a)`, in units of `e = .26` -/
theorem lifts (a b : ℝ) : (lf 0 = fun i a b => ![0, b, a + b] i) ∧ (lf 1 = fun i a b => ![a + b, 0, 0] i) ∧
    (lf 2 = fun i a b => ![b, 0, a] i) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i a b <;> fin_cases i <;> rfl
/-- `f = 0` or `f = 1`: the interval is `K - .6g ≤ t ≤ K` -/
theorem f_range (a b : ℝ) : lt a b 0 = 11/27 ∧ lt a b 1 = 11/27 - 0.6 * (1 - 0.13 * (a + 2 * b)) := by
  unfold lt; constructor <;> ring

/-- `η` is nonzero only for `ACX` with `A` first -/
theorem eta_only : ∀ x y z : Lab, IsFace x y z → ((dat x y z).eta ≠ 0 ↔
    (x = .A ∧ ((y = .C ∧ z = .X) ∨ (y = .X ∧ z = .C)))) := by decide +kernel
/-- `F₂ = F₃ = 0` on the long side is `D₂,D₃` only: `min(w₂,w₃) ≥ .14 S₀` in all orders -/
theorem min_share : ∀ x y z : Lab, IsFace x y z →
    7/50 * ((dat x y z).w 1 + (dat x y z).w 2) ≤ min ((dat x y z).w 1) ((dat x y z).w 2) := by decide +kernel
/-- the two inequalities on the weights "in every order" -/
theorem weights : ∀ x y z : Lab, IsFace x y z →
    (dat x y z).w 0 + 13 / 50 * (dat x y z).s 0 ≤ 4 / 5 * ((dat x y z).w 1 + (dat x y z).w 2) ∧
    (dat x y z).w 2 + 13 / 50 * (dat x y z).s 2 ≤
      19 / 20 * (dat x y z).w 0 + (dat x y z).w 1 + (dat x y z).A / 2 :=
  fun x y z h => ⟨(all_cond x y z h).1, (all_cond x y z h).2.1⟩

/-- `P = 4(M-N-L) = 3I-2L-R`, `Q = 4(M+N-R) = 3J-L-2R`; `I, J` are defined by the first equalities -/
theorem P_Q {L I J R M N : ℝ} (hI : 3 * I = 4 * (M - N) - 2 * L + R) (hJ : 3 * J = 4 * (M + N) - 2 * R + L) :
    4 * (M - N - L) = 3 * I - 2 * L - R ∧ 4 * (M + N - R) = 3 * J - L - 2 * R := by
  constructor <;> linarith
/-- (C) is exact for polynomials of degree at most three -/
theorem C_exact (c0 c1 c2 c3 f : ℝ) :
    let F := fun z : ℝ => c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3
    let L := F (-1); let R := F 1; let M := F 0; let N := c1
    F (2 * f - 1) = (1 - f) * L + f * R + f * (1 - f) * ((1 - f) * (4 * (M - N - L)) + f * (4 * (M + N - R))) := by
  intro F L R M N; simp only [F, L, R, M, N]; ring
/-- affine functions have `P = Q = 0` -/
theorem affine_drop (c0 c1 : ℝ) : 4 * (c0 - c1 - (c0 - c1)) = 0 ∧ 4 * (c0 + c1 - (c0 + c1)) = 0 := by
  constructor <;> ring
/-- `l_j = (0,.2,.4,.6)` and `q'_j = (0,0,.12,.36)` are the entries `L,I,J,R` of `λ = .3(1+z)` and `λ²` -/
theorem l_q : lam = ![0, 0.2, 0.4, 0.6] ∧ lam2 = ![0, 0, 0.12, 0.36] ∧
    (∀ f : ℝ, bern ![0, 0.2, 0.4, 0.6] f = 0.3 * (1 + (2 * f - 1))) ∧
    (∀ f : ℝ, bern ![0, 0, 0.12, 0.36] f = (0.3 * (1 + (2 * f - 1))) ^ 2) ∧ ∀ f : ℝ, bern ![1, 1, 1, 1] f = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;> norm_num [lam]
  · funext j; fin_cases j <;> norm_num [lam2]
  all_goals intro f; simp [bern]; ring
/-- the transfer factors `.36π` at `O,A,B,OA,OB,AB` -/
theorem pi_vals : piN = ![1, 0.87 ^ 2, 0.74 ^ 2, 0.87, 0.74, 0.87 * 0.74] ∧ qN 0 = 1 ∧ qN 1 = 0.87 ∧ qN 2 = 0.74 := by
  refine ⟨?_, by norm_num [qN, xN, yN], ?_, ?_⟩
  · funext j; fin_cases j <;> norm_num [piN]
  · simp [qN, xN, yN]; norm_num
  · simp [qN, xN, yN]; norm_num
/-- `(x_I, y_I) = (0,0), (r,0), (r,r)`, `r = .13` -/
theorem xy_vals : xN = ![0, 0.13, 0.13] ∧ yN = ![0, 0, 0.13] := by
  constructor <;> funext j <;> fin_cases j <;> norm_num [xN, yN]
/-- `2C_AB - C_AA - C_BB = -q'_j H₁ r²` -/
theorem C_diff (F : Dat ℚ) (j : Fin 4) :
    2 * CC F j 1 2 - CC F j 1 1 - CC F j 2 2 = -(lam2 j * F.H * 0.13 ^ 2) := by
  have h1 : qN 1 = 87/100 := by simp [qN, xN, yN]; norm_num
  have h2 : qN 2 = 74/100 := by simp [qN, xN, yN]; norm_num
  unfold CC; rw [h1, h2]; ring
/-- the changes of the transfer slopes at the other node, for the three choices -/
theorem t_changes (F : Dat ℚ) (j : Fin 4) :
    tt F j 1 1 - tt F j 2 1 = 0.13 * (F.N32 + lam j * F.L) ∧
    tt F j 2 2 - tt F j 1 2 + (tt F j 1 0 - tt F j 2 0) = 0.13 * (F.N31 - lam j * F.L) := by
  have h1 : qN 1 = 87/100 := by simp [qN, xN, yN]; norm_num
  have h2 : qN 2 = 74/100 := by simp [qN, xN, yN]; norm_num
  refine ⟨?_, ?_⟩ <;> simp [tt, bb, h1, h2, xN, yN] <;> ring
/-- the coefficient of `E₁`: `λ g` with `g = 1, .87, .74` at the vertices, the mean at a mixed entry -/
theorem slopes : LongCheck.slope = ![1, 0.87, 0.74, 0.805, 0.935, 0.87, 2.48, 1.805 + 0.805 * (3/4)] ∧
    (0.805 : ℚ) = (0.87 + 0.74) / 2 ∧ (0.935 : ℚ) = (1 + 0.87) / 2 ∧ (0.87 : ℚ) = (1 + 0.74) / 2 ∧
    (2.48 : ℚ) = 0.74 + 2 * 0.87 ∧ (1.805 : ℚ) = 0.935 + 0.87 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  funext j; fin_cases j <;> norm_num [LongCheck.slope]
/-- `g = o + .87a + .74b` -/
theorem g_nodes (a b : ℝ) : 1 - 0.13 * (a + 2 * b) = (1 - a - b) + 0.87 * a + 0.74 * b := by ring
/-- restoring `E₁` shifts a normalized column `j` by `.2 j E₁` -/
theorem lam_j : ∀ j : Fin 4, lam j = 1/5 * (j : ℕ) := by decide +kernel
/-- the multipliers of (9.8) are nonnegative -/
theorem multipliers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1) :
    0 ≤ (1-a-b)^2 ∧ 0 ≤ a^2 ∧ 0 ≤ (a+b) * b^2 ∧ 0 ≤ 2*a*b*(1 - 3/4*(1-a-b)) ∧ 0 ≤ 2*(1-a-b)*a*(1-b) ∧
      0 ≤ 2*(1-a-b)^2*b ∧ 0 ≤ (1-a-b)*b^2 ∧ 0 ≤ 2*(1-a-b)*a*b := by
  have h1 : 0 ≤ 1 - a - b := by linarith
  have h2 : 0 ≤ 1 - b := by linarith
  have h3 : 0 ≤ 1 - 3/4*(1-a-b) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
/-- `.004f²(1-f) ≤ .001f` -/
theorem small_loss {f : ℝ} (h0 : 0 ≤ f) : 0.004 * f ^ 2 * (1 - f) ≤ 0.001 * f := by
  have : 0.001 * f - 0.004 * f ^ 2 * (1 - f) = 0.001 * f * (1 - 2 * f) ^ 2 := by ring
  have : 0 ≤ 0.001 * f * (1 - 2 * f) ^ 2 := by positivity
  linarith
/-- after inserting (W), the smaller value of (B) is at `h = .1` and `x = .4` or `.8`: `BB_ge`. The slope in `h` is
negative in all twelve calculations -/
theorem twelve (r : Fin 2) (I : Fin 6) : -28 * tluv r I 3 / 37 - 0.36 * piN I < 0 := by
  have := (tluv_signs r I).2.2.2.2; norm_num at this ⊢; linarith

/-! ### One bound for a signed transfer -/

/-- after dividing by `f = 1 - y`: the expression with entries `L,I,J,R` is bounded below by the display -/
theorem reduced {L I J R E y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    R + 0.6 * E - (max (R - 3*J/2) 0) * y * (2 - y) + (3*I - 3*J/2) * y ^ 2 + L * (y ^ 3 / (1 - y)) ≤
      (bern ![L, I, J, R] (1 - y) + 0.6 * E * (1 - y)) / (1 - y) := by
  have hy : 0 < 1 - y := by linarith
  have e : (bern ![L, I, J, R] (1 - y) + 0.6 * E * (1 - y)) / (1 - y) =
      R + 0.6 * E - (R - 3*J/2) * y * (2 - y) + (3*I - 3*J/2) * y ^ 2 + L * (y ^ 3 / (1 - y)) := by
    simp only [bern, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right (le_max_left (R - 3*J/2) 0) (mul_nonneg h0 (by linarith : 0 ≤ 2 - y))
  linarith
/-- the identity, for any `h` -/
theorem cube_id {y h : ℝ} (hy : y ≠ 1) :
    y ^ 3 / (1 - y) = 2 * h * y ^ 2 - h ^ 2 * y * (1 - y) + y / (1 - y) * (y - h * (1 - y)) ^ 2 := by
  have : 1 - y ≠ 0 := sub_ne_zero.2 hy.symm
  field_simp; ring
/-- discarding the square and minimizing the quadratic in `y` gives the bound `(a+Lh²/2)²/(a+d+Lh(2+h))` -/
theorem minimize {a d L h y : ℝ} (hpos : 0 < a + d + L * h * (2 + h)) :
    -((a + L * h ^ 2 / 2) ^ 2 / (a + d + L * h * (2 + h))) ≤
      -a * y * (2 - y) + d * y ^ 2 + L * (2 * h * y ^ 2 - h ^ 2 * y * (1 - y)) := by
  have e : -a * y * (2 - y) + d * y ^ 2 + L * (2 * h * y ^ 2 - h ^ 2 * y * (1 - y)) +
      (a + L * h ^ 2 / 2) ^ 2 / (a + d + L * h * (2 + h)) =
      ((a + d + L * h * (2 + h)) * y - (a + L * h ^ 2 / 2)) ^ 2 / (a + d + L * h * (2 + h)) := by
    field_simp; ring
  have : 0 ≤ ((a + d + L * h * (2 + h)) * y - (a + L * h ^ 2 / 2)) ^ 2 / (a + d + L * h * (2 + h)) := by positivity
  linarith
/-- for `L = 0`, `a > 0` the minimum is at `y = a/(a+d)`, where `y/(1-y) = a/d = h_*` -/
theorem contact {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : (a / (a + d)) / (1 - a / (a + d)) = a / d := by
  have := ha.ne'; have := hd.ne'; have h : a + d ≠ 0 := by positivity
  rw [show 1 - a / (a + d) = d / (a + d) by field_simp; ring]; field_simp
/-- the `BB` faces: `|E_BB - .188| ≤ .000438`, from the two printed prices -/
theorem BB_window : (0.188 - 0.187562 : ℚ) = 0.000438 ∧ (0.188438 - 0.188 : ℚ) = 0.000438 := by norm_num

end KeplerHand.Ch9.LongPrinted
