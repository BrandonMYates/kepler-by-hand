module

public import KeplerHand.Ch2Angles
public import KeplerHand.Ch2ThreeContacts
public import KeplerHand.Ch3A.Three
public import KeplerHand.Numerics

/-! Section 2.4, "Three contacts", as printed. The proof is in `Ch2Angles` (formulas (2.7), (2.8)),
`Ch2AngleSum` (the table of coefficients), `Ch2Loss` (the loss rate) and `Ch2ThreeContacts`.
Here are the displayed formulas and side numbers used there in another form.
`d = dq u = x² - 1`, `Bq` is `B`, `Pz d e` is `P_{ij}`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ch2Printed
open Ch2 Ch2A Lab

/-! ### The sum of the angles -/

/-- `N = 2 ∏ xᵢ + Σ xᵢ (1 + dⱼ + d_k)` -/
noncomputable def Nq (a b c : ℝ) : ℝ := 2 * (1 + a) * (1 + b) * (1 + c) +
  (1 + a) * (1 + dq b + dq c) + (1 + b) * (1 + dq c + dq a) + (1 + c) * (1 + dq a + dq b)

/-- `D = B/(4 ∏ xᵢ²)` and `√D/(1+Σt) = √B/N`, with `B ≥ 2`, `N > 0` -/
theorem D_and_N {a b c : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.26) (b0 : 0 ≤ b) (b1 : b ≤ 0.26)
    (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    2 ≤ Bq (dq a) (dq b) (dq c) ∧ 0 < Nq a b c ∧
    gramD (ct b c) (ct c a) (ct a b) = Bq (dq a) (dq b) (dq c) /
      (4 * ((1 + a) ^ 2 * (1 + b) ^ 2 * (1 + c) ^ 2)) ∧
    √(gramD (ct b c) (ct c a) (ct a b)) / (1 + ct b c + ct c a + ct a b) =
      √(Bq (dq a) (dq b) (dq c)) / Nq a b c := by
  have da := dq_nonneg a0
  have db := dq_nonneg b0
  have dc := dq_nonneg c0
  have B := Bq_pos da (dq_le a0 a1) db (dq_le b0 b1) dc (dq_le c0 c1)
  have xa : 0 < 1 + a := by linarith
  have xb : 0 < 1 + b := by linarith
  have xc : 0 < 1 + c := by linarith
  have D := gramD_ct a0 b0 c0
  have N0 : 0 < Nq a b c := by unfold Nq; positivity
  have e : 1 + ct b c + ct c a + ct a b = Nq a b c / (2 * (1 + a) * (1 + b) * (1 + c)) := by
    unfold Nq ct contact dq; field_simp; ring
  refine ⟨B, N0, by rw [D]; congr 1; ring, ?_⟩
  rw [D, Real.sqrt_div (by linarith), Real.sqrt_sq (by positivity), e]; field_simp

/-- `tan (Ω/2) = √B/N` -/
theorem tan_half_sum {a b c : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.26) (b0 : 0 ≤ b) (b1 : b ≤ 0.26)
    (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    tan ((ang (ct b c) (ct c a) (ct a b) + ang (ct c a) (ct a b) (ct b c) +
      ang (ct a b) (ct b c) (ct c a) - π) / 2) = √(Bq (dq a) (dq b) (dq c)) / Nq a b c := by
  rw [angle_sum_dq a0 a1 b0 b1 c0 c1, mul_div_cancel_left₀ _ two_ne_zero, tan_arctan]; rfl

/-- The three complex numbers `tᵢ - tⱼt_k + i√D`: their product over `∏(1-tᵢ²)` is
`-(1+Σt+i√D)²/((1+Σt)²+D)`. -/
theorem complex_product {a b c s : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hc : c ^ 2 < 1)
    (hs : s ^ 2 = gramD a b c) :
    ((a - b * c : ℝ) + s * Complex.I) * ((b - c * a : ℝ) + s * Complex.I) *
        ((c - a * b : ℝ) + s * Complex.I) / (((1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2) : ℝ) : ℂ) =
      -((1 + a + b + c : ℝ) + s * Complex.I) ^ 2 / (((1 + a + b + c) ^ 2 + gramD a b c : ℝ) : ℂ) := by
  have key : (1 + a + b + c) ^ 2 + gramD a b c = 2 * (1 + a) * (1 + b) * (1 + c) := by
    unfold gramD; ring
  have a1 : 0 < 1 + a := by nlinarith
  have b1 : 0 < 1 + b := by nlinarith
  have c1 : 0 < 1 + c := by nlinarith
  have p1 : (1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2) ≠ 0 :=
    (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne'
  have p2 : (1 + a + b + c) ^ 2 + gramD a b c ≠ 0 := by rw [key]; positivity
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.2 p1) (Complex.ofReal_ne_zero.2 p2)]
  have h3 : s ^ 3 = s * gramD a b c := by rw [← hs]; ring
  have h4 : s ^ 4 = gramD a b c ^ 2 := by rw [← hs]; ring
  rw [key]
  have re : ((a - b * c) * (b - c * a) * (c - a * b) -
      s ^ 2 * ((a - b * c) + (b - c * a) + (c - a * b))) * (2 * (1 + a) * (1 + b) * (1 + c)) =
      -((1 + a + b + c) ^ 2 - s ^ 2) * ((1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2)) := by
    rw [hs]; unfold gramD; ring
  have im : (s * ((a - b * c) * (b - c * a) + (b - c * a) * (c - a * b) + (c - a * b) * (a - b * c))
      - s ^ 3) * (2 * (1 + a) * (1 + b) * (1 + c)) =
      -(2 * (1 + a + b + c) * s) * ((1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2)) := by
    rw [h3]; unfold gramD; ring
  have re' := congrArg (fun x : ℝ => (x : ℂ)) re
  have im' := congrArg (fun x : ℝ => (x : ℂ)) im
  push_cast at re' im' ⊢
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have I3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, I2]; ring
  ring_nf at re' im' ⊢
  simp only [I2, I3]
  linear_combination re' + Complex.I * im'

/-- `B₀ = 2+2S-3S²-4S³-S⁴` is concave and positive at the endpoints `0`, `.52` -/
theorem B0_concave : ConcaveOn ℝ (Icc 0 0.52) B7 ∧ B7 0 = 2 ∧ 1.59 < B7 0.52 := by
  refine ⟨?_, by norm_num [B7], by norm_num [B7]⟩
  have d (s : ℝ) : HasDerivAt B7 (2 - 6 * s - 12 * s ^ 2 - 4 * s ^ 3) s := by
    have h := hasDerivAt_id s
    refine ((((h.const_mul 2).const_add 2).sub ((h.pow 2).const_mul 3)).sub
      ((h.pow 3).const_mul 4)).sub (h.pow 4) |>.congr_deriv ?_
    simp; ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun s _ => (d s).continuousAt.continuousWithinAt)
    (fun s _ => (d s).differentiableAt.differentiableWithinAt) ?_
  intro s hs t ht st
  have hs := interior_subset hs
  rw [(d s).deriv, (d t).deriv]
  have h2 := pow_le_pow_left₀ hs.1 st 2
  have h3 := pow_le_pow_left₀ hs.1 st 3
  linarith

/-- the expansions of `B` and `N` in `S`, `P`, `V` -/
theorem expansions (a b c : ℝ) :
    let S := a + b + c; let P := a * b + b * c + c * a; let V := a * b * c
    Bq (dq a) (dq b) (dq c) = B7 S + (10 + 14 * S + 4 * S ^ 2) * P - P ^ 2 - (18 + 6 * S) * V ∧
    Nq a b c = M7 S P - V ∧
    L7 S P = B7 S + (10 + 12 * S + 10 / 3 * S ^ 2) * P - P ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Bq dq B7; ring
  · unfold Nq dq M7; ring
  · unfold L7 B7; ring

/-- `9V ≤ SP`, hence `B ≥ L` and `N ≤ M` -/
theorem B_ge_L {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) :
    9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) ∧
    L7 (a + b + c) (a * b + b * c + c * a) ≤ Bq (dq a) (dq b) (dq c) ∧
    Nq a b c ≤ M7 (a + b + c) (a * b + b * c + c * a) := by
  obtain ⟨e1, e2, e3⟩ := expansions a b c
  have h : 9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) := by
    nlinarith [mul_nonneg a0 (sq_nonneg (b - c)), mul_nonneg b0 (sq_nonneg (c - a)),
      mul_nonneg c0 (sq_nonneg (a - b))]
  have V : 0 ≤ a * b * c := by positivity
  refine ⟨h, ?_, by rw [e2]; linarith⟩
  rw [e1, e3]
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (18 + 6 * (a + b + c)) / 9)
  nlinarith

/-- `max(0, .26(S-.26)) ≤ P ≤ S²/3` -/
theorem P_range {a b c : ℝ} (h : Lifts a b c) :
    max 0 (0.26 * (a + b + c - 0.26)) ≤ a * b + b * c + c * a ∧
      a * b + b * c + c * a ≤ (a + b + c) ^ 2 / 3 := by
  obtain ⟨a0, a1, b0, b1, c0, c1, s⟩ := h
  have up : a * b + b * c + c * a ≤ (a + b + c) ^ 2 / 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  refine ⟨max_le (by positivity) ?_, up⟩
  -- concentrating the lifts: `(.26-a)(.26-b) ≥ 0` and so on
  rcases le_total (a + b) 0.26 with k | k
  · nlinarith [mul_nonneg a0 b0, mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 c1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 k) c0]

/-- `L_P ≥ 10`, `M ≥ 5`, `L ≤ 2+2S+S²/3 < 3.14` -/
theorem LM_bounds {s P : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.52) (P0 : 0 ≤ P) (P1 : P ≤ s ^ 2 / 3) :
    HasDerivAt (fun P => L7 s P) (LP s P) P ∧ 10 ≤ LP s P ∧ 5 ≤ M7 s P ∧
      L7 s P ≤ 2 + 2 * s + s ^ 2 / 3 ∧ 2 + 2 * s + s ^ 2 / 3 < 3.14 := by
  refine ⟨?_, ?_, M7_pos s0 P0, ?_, by nlinarith⟩
  · have h := hasDerivAt_id P
    refine (((h.const_mul (10 + 12 * s + 10 / 3 * s ^ 2)).const_add
      (2 + 2 * s - 3 * s ^ 2 - 4 * s ^ 3 - s ^ 4)).sub (h.pow 2)).congr_deriv ?_
    simp [LP]
  · unfold LP; nlinarith
  · have : 2 + 2 * s + s ^ 2 / 3 - L7 s P =
        (s ^ 2 / 3 - P) * (10 + 12 * s + 10 / 3 * s ^ 2 - (s ^ 2 / 3 + P)) := by unfold L7; ring
    have : 0 ≤ (s ^ 2 / 3 - P) * (10 + 12 * s + 10 / 3 * s ^ 2 - (s ^ 2 / 3 + P)) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith

/-- the derivative of `2 arctan (√L/M)` in `P` is `(L_P M - 2L M_P)/((M²+L)√L)` -/
theorem two_arctan_deriv {s P : ℝ} (L : 0 < L7 s P) (M : 0 < M7 s P) :
    HasDerivAt (fun P => 2 * arctan (√(L7 s P) / M7 s P))
      ((LP s P * M7 s P - 2 * L7 s P * (2 + s)) / ((M7 s P ^ 2 + L7 s P) * √(L7 s P))) P := by
  refine ((phi_deriv L M).const_mul 2).congr_deriv ?_
  have := Real.sqrt_pos.2 L
  field_simp

/-- `0 ≤ √2 r ≤ ρS + .08Q - .62P` at the endpoints, with `Q = S² - 2P` -/
theorem r_bounds {s P : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.52) (P0 : 0 ≤ P) (P1 : P ≤ s ^ 2 / 3) :
    0 ≤ √2 * r7 s P ∧
      √2 * r7 s P ≤ √2 / 3 * s + 0.08 * (s ^ 2 - 2 * P) - 0.62 * P := by
  obtain ⟨l1, l2⟩ := sqrt_two_bounds
  have r0 : 0 ≤ r7 s P := by unfold r7; nlinarith
  refine ⟨by positivity, ?_⟩
  unfold r7
  nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 l2), mul_nonneg P0 (sub_nonneg.2 l1)]

/-- `ω₀ = 3A_* - π = 2 arctan (√2/5)` -/
theorem omega0 : 3 * Astar - π = 2 * arctan (√2 / 5) := by
  have h := angle_sum_dq (a := 0) (b := 0) (c := 0) le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
    (by norm_num)
  have e : ang (ct 0 0) (ct 0 0) (ct 0 0) = Astar := by
    unfold ang ct contact Astar
    congr 1
    have : √(1 - ((1 + 0) ^ 2 + (1 + 0) ^ 2 - 1) ^ 2 / (2 * (1 + 0) * (1 + 0) : ℝ) ^ 2) *
      √(1 - ((1 + 0) ^ 2 + (1 + 0) ^ 2 - 1) ^ 2 / (2 * (1 + 0) * (1 + 0) : ℝ) ^ 2) = 3 / 4 := by
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [div_pow, this]; norm_num
  rw [e] at h
  have : Bq (dq 0) (dq 0) (dq 0) = 2 := by norm_num [Bq, dq]
  rw [this] at h
  norm_num [dq] at h
  linarith

/-- "it suffices that `2(√2 M - 5√L) ≤ √2 r (5M + √(2L))`", which is `F7 ≥ 0`, the polynomial
`2(5+r)²L - (2-5r)²M²` of the table -/
theorem suffices_poly {s P : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.52) (P0 : 0 ≤ P) (P1 : P ≤ s ^ 2 / 3)
    (F : 0 ≤ F7 s P) :
    2 * (√2 * M7 s P - 5 * √(L7 s P)) ≤ √2 * r7 s P * (5 * M7 s P + √(2 * L7 s P)) := by
  have P2 : P ≤ 0.1 := by nlinarith
  have r0 : 0 ≤ r7 s P := by unfold r7; nlinarith
  have L0 := L7_pos s0 s1 P0 P2
  have F' : (2 - 5 * r7 s P) ^ 2 * M7 s P ^ 2 ≤ 2 * (5 + r7 s P) ^ 2 * L7 s P := by
    unfold F7 at F; linarith
  have sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sB2 := Real.sq_sqrt (by linarith : 0 ≤ L7 s P)
  have lin : √2 * ((2 - 5 * r7 s P) * M7 s P) ≤ 2 * (5 + r7 s P) * √(L7 s P) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow (2 * (5 + r7 s P)), sq2, sB2, mul_pow]; linarith
  rw [Real.sqrt_mul (by norm_num)]
  nlinarith [mul_nonneg r0 (Real.sqrt_nonneg (L7 s P))]

/-! ### One angle at a time -/

/-- the cotangent, with `P_{ij} = Pz dᵢ dⱼ`:
`cot αᵢ = (1+dⱼ+d_k+dᵢ(dⱼ+d_k)-dᵢ²-dⱼd_k)/(2xᵢ√B)` and `1+cot² = P_{ij}P_{ik}/(4xᵢ²B)` -/
theorem cot_formula {a b c : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.26) (b0 : 0 ≤ b) (b1 : b ≤ 0.26)
    (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    cot (ang (ct b c) (ct c a) (ct a b)) =
      (1 + dq b + dq c + dq a * (dq b + dq c) - dq a ^ 2 - dq b * dq c) /
        (2 * (1 + a) * √(Bq (dq a) (dq b) (dq c))) ∧
    1 + cot (ang (ct b c) (ct c a) (ct a b)) ^ 2 = Pz (dq a) (dq b) * Pz (dq a) (dq c) /
        (4 * (1 + a) ^ 2 * Bq (dq a) (dq b) (dq c)) := by
  have B := Bq_pos (dq_nonneg a0) (dq_le a0 a1) (dq_nonneg b0) (dq_le b0 b1) (dq_nonneg c0)
    (dq_le c0 c1)
  have xa : 0 < 1 + a := by linarith
  have h : cot (ang (ct b c) (ct c a) (ct a b)) =
      (1 + dq b + dq c + dq a * (dq b + dq c) - dq a ^ 2 - dq b * dq c) /
        (2 * (1 + a) * √(Bq (dq a) (dq b) (dq c))) := by
    rw [ang_psi a0 a1 b0 b1 c0 c1, cot_eq_cos_div_sin, cos_pi_div_two_sub, sin_pi_div_two_sub,
      ← tan_eq_sin_div_cos, psi, tan_arctan]
    congr 1; ring
  refine ⟨h, ?_⟩
  have sB2 := Real.sq_sqrt (by linarith : 0 ≤ Bq (dq a) (dq b) (dq c))
  have xd : (1 + a) ^ 2 = 1 + dq a := by unfold dq; ring
  rw [h, div_pow, mul_pow, sB2, eq_div_iff (by positivity)]
  field_simp
  rw [xd]; unfold Pz Bq; ring

theorem dq_deriv (w : ℝ) : HasDerivAt dq (2 * (1 + w)) w := by
  refine (((hasDerivAt_id w).const_mul 2).add ((hasDerivAt_id w).pow 2)).congr_deriv ?_
  simp; ring

/-- `-∂_{uⱼ} αᵢ = 2xᵢxⱼ(1+dᵢ+dⱼ-2d_k)/(√B P_{ij})` -/
theorem loss_derivative {a b c : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.26) (b0 : 0 < b) (b1 : b < 0.26)
    (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    HasDerivAt (fun b => -ang (ct b c) (ct c a) (ct a b))
      (2 * (1 + a) * (1 + b) * (1 + dq a + dq b - 2 * dq c) /
        (√(Bq (dq a) (dq b) (dq c)) * Pz (dq a) (dq b))) b := by
  have da := dq_nonneg a0
  have da' := dq_le a0 a1
  have db := dq_nonneg b0.le
  have db' := dq_le b0.le b1.le
  have B := Bq_pos da da' db db' (dq_nonneg c0) (dq_le c0 c1)
  have P := Pz_ge da da' db db'
  have h := ((psi_deriv (f := dq c) (by linarith : 0 < 1 + a) (by linarith)
    (by unfold Pz at P; linarith)).comp b (dq_deriv b)).sub_const (π / 2)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds b0 b1] with y hy
    rw [ang_psi a0 a1 hy.1.le hy.2.le c0 c1]; simp
  · unfold Pz; ring

/-- the loss decreases with `d_k`, since `B_{d_k} = 1+dᵢ+dⱼ-2d_k` -/
theorem loss_decreasing {d e f f' : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e)
    (e1 : e ≤ 0.5876) (f0 : 0 ≤ f) (ff : f ≤ f') (f1 : f' ≤ 0.5876) :
    HasDerivAt (fun f => Bq d e f) (1 + d + e - 2 * f) f ∧
      (1 + d + e - 2 * f') / √(Bq d e f') ≤ (1 + d + e - 2 * f) / √(Bq d e f) := by
  constructor
  · have h := hasDerivAt_id f
    refine (((h.const_add (2 + d + e - d ^ 2 - e ^ 2 + d * e)).sub (h.pow 2)).add
      ((h.const_mul e).add (h.mul_const d))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun f => ?_) |>.congr_deriv ?_
    · simp [Bq]; ring
    · simp; ring
  · have B := Bq_pos d0 d1 e0 e1 f0 (ff.trans f1)
    have B' := Bq_pos d0 d1 e0 e1 (f0.trans ff) f1
    have s := Real.sqrt_pos.2 (by linarith : 0 < Bq d e f)
    have s' := Real.sqrt_pos.2 (by linarith : 0 < Bq d e f')
    have s2 := Real.sq_sqrt (by linarith : 0 ≤ Bq d e f)
    have s2' := Real.sq_sqrt (by linarith : 0 ≤ Bq d e f')
    rw [div_le_div_iff₀ s' s]
    rcases le_total (1 + d + e - 2 * f') 0 with n | n
    · rcases le_total 0 (1 + d + e - 2 * f) with m | m
      · nlinarith [mul_nonneg m s'.le, mul_nonneg (neg_nonneg.2 n) s.le]
      · have m' : 0 ≤ 2 * f - (1 + d + e) := by linarith
        suffices h : (2 * f - (1 + d + e)) * √(Bq d e f') ≤ (2 * f' - (1 + d + e)) * √(Bq d e f) by
          linarith
        refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) s.le)
        rw [mul_pow, mul_pow, s2, s2']
        have le : (2 * f - (1 + d + e)) ^ 2 ≤ (2 * f' - (1 + d + e)) ^ 2 :=
          pow_le_pow_left₀ m' (by linarith) 2
        have k : Bq d e f' ≤ Bq d e f := by unfold Bq; nlinarith
        exact mul_le_mul le k (by linarith) (sq_nonneg _)
    · have m : 0 ≤ 1 + d + e - 2 * f := by linarith
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, s2, s2']
      have k : (1 + d + e - 2 * f) ^ 2 - (1 + d + e - 2 * f') ^ 2 =
        4 * (f' - f) * (1 + d + e - f - f') := by ring
      have k2 : Bq d e f' - Bq d e f = (f' - f) * (1 + d + e - f - f') := by unfold Bq; ring
      have p : 0 ≤ (f' - f) * (1 + d + e - f - f') := mul_nonneg (by linarith) (by linarith)
      have q : (1 + d + e - 2 * f') ^ 2 ≤ 4 * Bq d e f' := by
        unfold Bq at *; nlinarith [mul_nonneg d0 e0]
      nlinarith [mul_nonneg p (by linarith : 0 ≤ 4 * Bq d e f - 0), sq_nonneg (1 + d + e - 2 * f),
        mul_nonneg p (sq_nonneg (1 + d + e - 2 * f'))]

/-- `P₀ = 4(1+d)(1+e) - F²`, `4(1+d)(1+e) ≤ (2+d+e)²`, `(2+d+e)P₀ ≤ 8(1+d)(1+e)`, `P₀ > 2F`,
and the numerator `(1-2d+e)(1-2e+d) ≤ (1-(d+e)/2)² ≤ 1` -/
theorem P0_facts {d e : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
    Pz d e = 4 * (1 + d) * (1 + e) - (1 + d + e) ^ 2 ∧
    4 * (1 + d) * (1 + e) ≤ (2 + d + e) ^ 2 ∧
    (2 + d + e) * Pz d e ≤ 8 * (1 + d) * (1 + e) ∧ 2 * (1 + d + e) < Pz d e ∧
    (1 - 2 * d + e) * (1 - 2 * e + d) ≤ (1 - (d + e) / 2) ^ 2 ∧ (1 - (d + e) / 2) ^ 2 ≤ 1 := by
  have id : Pz d e = 4 * (1 + d) * (1 + e) - (1 + d + e) ^ 2 := by unfold Pz; ring
  have am : 4 * (1 + d) * (1 + e) ≤ (2 + d + e) ^ 2 := by nlinarith [sq_nonneg (d - e)]
  refine ⟨id, am, ?_, by unfold Pz; nlinarith, by nlinarith [sq_nonneg (d - e)], by nlinarith⟩
  rw [id]; nlinarith [mul_nonneg d0 e0, mul_le_mul_of_nonneg_left am (by linarith : 0 ≤ d + e)]

/-- the displayed mean `(l_d+l_e)/2`, with the two fractions above `.31` and the last at most `.25` -/
theorem mean_formula {d e : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
    (le' e d + le' d e) / 2 = 1 / (1 + d + e) + 1 / (4 * (1 + d)) + 1 / (4 * (1 + e)) -
      2 / Pz d e - (2 - d - e) / (4 * Bz d e) ∧
    0.31 < 1 / (4 * (1 + d)) + 1 / (4 * (1 + e)) ∧ (2 - d - e) / (4 * Bz d e) ≤ 0.25 := by
  have B0 := Bz_ge d0 d1 e0 e1
  have P0 := Pz_ge d0 d1 e0 e1
  have F0 : 0 < 1 + d + e := by linarith
  refine ⟨?_, ?_, by rw [div_le_iff₀ (by positivity)]; linarith⟩
  · unfold le'
    rw [Bz_comm e d, Pz_comm e d, show 1 + e + d = 1 + d + e by ring]
    generalize Bz d e = B at *
    generalize Pz d e = P at *
    field_simp
    ring
  · have a2 : 0.157 ≤ 1 / (4 * (1 + d)) := by rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
    have a3 : 0.157 ≤ 1 / (4 * (1 + e)) := by rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
    norm_num at *; linarith

/-- `m(u) = L₁(u,0) = 2/((4-x²)√(3-x²))`, `x = 1+u` -/
theorem m_formula {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 0.26) :
    Lz (dq u) (dq 0) = 2 / ((4 - (1 + u) ^ 2) * √(3 - (1 + u) ^ 2)) := by
  have e : 4 - (1 + u) ^ 2 = 3 - dq u := by unfold dq; ring
  have e' : 3 - (1 + u) ^ 2 = 2 - dq u := by unfold dq; ring
  rw [show dq 0 = 0 by norm_num [dq], Lz_zero (dq_nonneg u0) (dq_le u0 u1), mz, e, e']

/-- the power series of `m` in `2u+u²` has positive coefficients -/
theorem m_power_series : ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ a 0 = √2 / 3 ∧
    ∀ e, 0 ≤ e → e < 2 → HasSum (fun n => a n * e ^ n) (mz e) := m_series

/-- `m'(0) = 7√2/18` -/
theorem m_deriv_zero : HasDerivAt (fun u => mz (dq u)) (7 * √2 / 18) 0 := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s0 : 0 < √2 := by positivity
  have z : dq 0 = 0 := by norm_num [dq]
  have d := dq_deriv 0
  have r : √(2 - dq 0) = √2 := by rw [z, sub_zero]
  have := (hasDerivAt_const (0:ℝ) (2:ℝ)).div ((d.const_sub 3).mul
    ((d.const_sub 2).sqrt (by rw [z]; norm_num))) (by simp only [Pi.mul_apply, z]; norm_num)
  refine this.congr_deriv ?_
  simp only [r, Pi.mul_apply]
  rw [z]
  have s4 : √2 ^ 4 = 4 := by rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, s]; norm_num
  field_simp
  ring_nf
  simp only [s, s4]
  norm_num

/-- `∫₀ᵛ m ≤ ρv + .383v²` -/
theorem int_m {v : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 0.26) :
    ∫ u in (0:ℝ)..v, mz (dq u) ≤ √2 / 3 * v + 0.383 * v ^ 2 := by
  have cont : ContinuousOn (fun u => mz (dq u)) (Set.uIcc 0 v) := by
    rw [uIcc_of_le v0]
    intro u hu
    have := dq_le hu.1 (hu.2.trans v1)
    have c : Continuous dq := by unfold dq; fun_prop
    have q := Real.sqrt_pos.2 (by linarith : 0 < 2 - dq u)
    unfold mz
    apply ContinuousAt.continuousWithinAt
    have p : (3 - dq u) * √(2 - dq u) ≠ 0 := by
      have : 0 < 3 - dq u := by linarith
      positivity
    fun_prop (disch := exact p)
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (g := fun u => √2 / 3 + 0.55 * u + 1.24 * u ^ 2) v0
    cont.intervalIntegrable (by apply Continuous.intervalIntegrable; fun_prop)
    (fun u hu => (mz_le hu.1 (hu.2.trans v1)).2)
  refine h.trans ?_
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow, smul_eq_mul]
  have q : ∫ x in (0:ℝ)..v, (0.55:ℝ) * x = 0.55 * (v ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [q]
  norm_num
  nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.2 v1)]

/-- the angle `2 arcsin (1/√(4-xᵢ²))`, with derivative `xᵢ m(uᵢ) ≥ ρ + uᵢ` -/
theorem top_angle {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 0.26) :
    ang (ct 0 0) (ct 0 u) (ct u 0) = 2 * arcsin (1 / √(4 - (1 + u) ^ 2)) ∧
    HasDerivAt (fun u => 2 * arcsin (1 / √(4 - (1 + u) ^ 2))) ((1 + u) * mz (dq u)) u ∧
    √2 / 3 + u ≤ (1 + u) * mz (dq u) := by
  have d1 := dq_le u0 u1
  have e4 : 4 - (1 + u) ^ 2 = 3 - dq u := by unfold dq; ring
  have p : 0 < 3 - dq u := by linarith
  have s := Real.sqrt_pos.2 p
  have s2 := Real.sq_sqrt p.le
  have r0 : 0 < 2 - dq u := by linarith
  have lt1 : 1 / √(3 - dq u) < 1 := by
    rw [div_lt_one s]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  have p1 : 0 < 1 / √(3 - dq u) := by positivity
  refine ⟨?_, ?_, xm_ge u0 u1⟩
  · -- `cos (2 arcsin y) = 1 - 2y²`
    have c : cos (2 * arcsin (1 / √(4 - (1 + u) ^ 2))) = 1 - 2 / (3 - dq u) := by
      rw [e4, cos_two_mul, cos_sq', sin_arcsin (by linarith) lt1.le, div_pow, s2]; ring
    have r1 : 0 ≤ arcsin (1 / √(4 - (1 + u) ^ 2)) := by
      rw [e4]; exact arcsin_nonneg.2 p1.le
    rw [← arccos_cos (x := 2 * arcsin (1 / √(4 - (1 + u) ^ 2))) (by linarith)
      (by linarith [arcsin_le_pi_div_two (1 / √(4 - (1 + u) ^ 2))]), c, ang]
    congr 1
    have t : ct u 0 = (1 + u) / 2 := by unfold ct contact; field_simp; ring
    have t' : ct 0 u = (1 + u) / 2 := by unfold ct contact; field_simp; ring
    have t0 : ct 0 0 = 1 / 2 := by norm_num [ct, contact]
    rw [t, t', t0, Real.mul_self_sqrt (by nlinarith)]
    have : 0 < 4 - (1 + u) ^ 2 := by rw [e4]; exact p
    have k : 1 - ((1 + u) / 2) ^ 2 = (3 - dq u) / 4 := by rw [← e4]; ring
    rw [k]; field_simp; unfold dq; ring
  · have dd : HasDerivAt (fun u : ℝ => 4 - (1 + u) ^ 2) (-(2 * (1 + u))) u := by
      refine ((((hasDerivAt_id u).const_add 1).pow 2).const_sub 4).congr_deriv ?_
      simp
    have ne : 4 - (1 + u) ^ 2 ≠ 0 := by rw [e4]; exact p.ne'
    have h1 := (hasDerivAt_const u (1:ℝ)).div (dd.sqrt ne) (by rw [e4]; exact s.ne')
    have h2 := ((hasDerivAt_arcsin (x := 1 / √(4 - (1 + u) ^ 2)) (by rw [e4]; linarith)
      (by rw [e4]; exact lt1.ne)).comp u h1).const_mul 2
    refine h2.congr_deriv ?_
    rw [e4]
    have q : √(1 - (1 / √(3 - dq u)) ^ 2) = √(2 - dq u) / √(3 - dq u) := by
      rw [← Real.sqrt_div r0.le, div_pow, s2]; congr 1; field_simp; ring
    rw [q, mz]
    have w := Real.sqrt_pos.2 r0
    have s3 : 3 - dq u = √(3 - dq u) ^ 2 := s2.symm
    generalize √(3 - dq u) = σ at *
    generalize √(2 - dq u) = τ at *
    rw [s3]
    field_simp
    ring

/-! ### Putting the angles together -/
open Ch2C

/-- the table of diagonal coefficients: `Bᵢ + 2√(.23Aᵢ)` on `L`, `Bᵢ + Aᵢ/.26` otherwise -/
theorem diagonal_table :
    0.225 ≤ Bco L L L + 2 * √(0.23 * Aco L L L) ∧
    0.081 ≤ Bco L H L + 2 * √(0.23 * Aco L H L) ∧
    0.130 ≤ Bco L H H + 2 * √(0.23 * Aco L H H) ∧
    0.222 ≤ Bco L F L + 2 * √(0.23 * Aco L F L) ∧
    0.119 ≤ Bco H L L + Aco H L L / 0.26 ∧
    0.248 ≤ Bco H H L + Aco H H L / 0.26 ∧
    0.032 ≤ Bco H H H + Aco H H H / 0.26 ∧
    1.23 ≤ Bco F L L + Aco F L L / 0.26 := by
  simp only [Aco, Bco, rho, price, rr, wt, sl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> num_bound

/-- the losses: `C*` is negative only on `LL`, `FL`, bounded below by `-.116`, `-.153` -/
theorem mixed_table : Cco L L < 0 ∧ Cco F L < 0 ∧ 0 < Cco H L ∧ 0 < Cco H H ∧
    -0.116 ≤ Cco L L ∧ -0.153 ≤ Cco F L := by
  simp only [Cco, rho, rr, wt, sl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> num_bound

end KeplerHand.Ch2Printed
