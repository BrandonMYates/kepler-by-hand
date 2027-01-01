module

public import KeplerHand.Ch2AngleSum
public import KeplerHand.Ch2Loss
public import KeplerHand.Contracts.Ch2Angles

/-! Chapter 2, Section 4: formulas (7) and (8) at three contacts.

(7): `angle_sum` is `tan(Ω/2) = √D/(1+Σt)`, `gramD_ct` is `D = B/(4∏x²)`, `core7` is the passage
from `B, N` to `L, M`; the concavity in `P` and the printed table are in `Ch2AngleSum.lean`.
(8): `psi_deriv` is the derivative of one angle, `loss_rate` the bound of the loss by `L₁`; the
mixed derivative of `log L₁` and the series of `m` are in `Ch2Loss.lean`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch2A
open Ch2

/-! ### The angle and the angle sum in terms of the determinant -/

theorem gram_eq (a b c : ℝ) : gramD a b c = (1 - b ^ 2) * (1 - c ^ 2) - (a - b * c) ^ 2 := by
  unfold gramD; ring

theorem cos_sin_ang {a b c : ℝ} (hb : b ^ 2 < 1) (hc : c ^ 2 < 1) (D : 0 < gramD a b c) :
    cos (ang a b c) = (a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2)) ∧
    sin (ang a b c) = √(gramD a b c) / (√(1 - b ^ 2) * √(1 - c ^ 2)) := by
  have ub : 0 < 1 - b ^ 2 := by linarith
  have uc : 0 < 1 - c ^ 2 := by linarith
  have sb := Real.sqrt_pos.2 ub
  have sc := Real.sqrt_pos.2 uc
  set q := √(1 - b ^ 2) * √(1 - c ^ 2) with hq
  have q0 : 0 < q := by positivity
  have q2 : q ^ 2 = (1 - b ^ 2) * (1 - c ^ 2) := by
    rw [hq, mul_pow, Real.sq_sqrt ub.le, Real.sq_sqrt uc.le]
  have e : 1 - ((a - b * c) / q) ^ 2 = gramD a b c / q ^ 2 := by
    rw [gram_eq, ← q2]; field_simp
  have l : ((a - b * c) / q) ^ 2 ≤ 1 := by
    have : 0 < gramD a b c / q ^ 2 := by positivity
    linarith
  have l' := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 l)
  constructor
  · exact cos_arccos l'.1 l'.2
  · rw [ang, ← hq, sin_arccos, e, Real.sqrt_div D.le, Real.sqrt_sq q0.le]

theorem ang_arctan {a b c : ℝ} (hb : b ^ 2 < 1) (hc : c ^ 2 < 1) (D : 0 < gramD a b c) :
    ang a b c = π / 2 - arctan ((a - b * c) / √(gramD a b c)) := by
  obtain ⟨C, S⟩ := cos_sin_ang hb hc D
  have sb := Real.sqrt_pos.2 (by linarith : 0 < 1 - b ^ 2)
  have sc := Real.sqrt_pos.2 (by linarith : 0 < 1 - c ^ 2)
  have sD := Real.sqrt_pos.2 D
  have s0 : 0 < sin (ang a b c) := by rw [S]; positivity
  have r0 : 0 < ang a b c := by
    refine lt_of_le_of_ne (arccos_nonneg _) fun h => ?_
    have : ang a b c = 0 := h.symm
    rw [this, sin_zero] at s0; exact lt_irrefl _ s0
  have r1 : ang a b c < π := by
    refine lt_of_le_of_ne (arccos_le_pi _) fun h => ?_
    have : ang a b c = π := h
    rw [this, sin_pi] at s0; exact lt_irrefl _ s0
  have : (a - b * c) / √(gramD a b c) = tan (π / 2 - ang a b c) := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub, C, S]
    field_simp
  rw [this, arctan_tan (by linarith) (by linarith)]; ring

/-- `tan (Ω/2) = √D/(1+Σt)` -/
theorem angle_sum {a b c : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hc : c ^ 2 < 1)
    (D : 0 < gramD a b c) (s : 0 < 1 + a + b + c) :
    ang a b c + ang b c a + ang c a b - π = 2 * arctan (√(gramD a b c) / (1 + a + b + c)) := by
  have D2 : gramD b c a = gramD a b c := by unfold gramD; ring
  have D3 : gramD c a b = gramD a b c := by unfold gramD; ring
  obtain ⟨C1, S1⟩ := cos_sin_ang hb hc D
  obtain ⟨C2, S2⟩ := cos_sin_ang (a := b) hc ha (D2 ▸ D)
  obtain ⟨C3, S3⟩ := cos_sin_ang (a := c) ha hb (D3 ▸ D)
  rw [D2] at S2
  rw [D3] at S3
  have ua : 0 < 1 - a ^ 2 := by linarith
  have ub : 0 < 1 - b ^ 2 := by linarith
  have uc : 0 < 1 - c ^ 2 := by linarith
  have sa := Real.sqrt_pos.2 ua
  have sb := Real.sqrt_pos.2 ub
  have sc := Real.sqrt_pos.2 uc
  have sD := Real.sqrt_pos.2 D
  have a2 := Real.sq_sqrt ua.le
  have b2 := Real.sq_sqrt ub.le
  have c2 := Real.sq_sqrt uc.le
  have d2 := Real.sq_sqrt D.le
  set ψ := arctan (√(gramD a b c) / (1 + a + b + c)) with hψ
  have ψ0 : 0 < ψ := arctan_pos.2 (by positivity)
  have ψ1 : ψ < π / 2 := arctan_lt_pi_div_two _
  have t2 : cos ψ ^ 2 = (1 + a + b + c) ^ 2 / ((1 + a + b + c) ^ 2 + gramD a b c) := by
    rw [hψ, cos_sq_arctan, div_pow, d2]; field_simp
  have tt : sin ψ = √(gramD a b c) / (1 + a + b + c) * cos ψ := by
    have := tan_mul_cos (cos_arctan_pos (√(gramD a b c) / (1 + a + b + c))).ne'
    rw [tan_arctan] at this; exact this.symm
  have c2ψ : cos (2 * ψ) = ((1 + a + b + c) ^ 2 - gramD a b c) /
      ((1 + a + b + c) ^ 2 + gramD a b c) := by
    rw [cos_two_mul, t2]; field_simp; ring
  have s2ψ : sin (2 * ψ) = 2 * (1 + a + b + c) * √(gramD a b c) /
      ((1 + a + b + c) ^ 2 + gramD a b c) := by
    rw [sin_two_mul, tt]
    calc _ = 2 * (√(gramD a b c) / (1 + a + b + c)) * cos ψ ^ 2 := by ring
      _ = _ := by rw [t2]; field_simp
  have key : (1 + a + b + c) ^ 2 + gramD a b c = 2 * (1 + a) * (1 + b) * (1 + c) := by
    unfold gramD; ring
  have a1 : 0 < 1 + a := by nlinarith
  have b1 : 0 < 1 + b := by nlinarith
  have c1 : 0 < 1 + c := by nlinarith
  have one : cos (ang a b c + ang b c a + ang c a b - π - 2 * ψ) = 1 := by
    rw [cos_sub, cos_sub_pi, sin_sub_pi, cos_add (ang a b c + ang b c a),
      sin_add (ang a b c + ang b c a), cos_add (ang a b c), sin_add (ang a b c), C1, C2, C3, S1,
      S2, S3, c2ψ, s2ψ, key]
    have dd : √(gramD a b c) ^ 2 = gramD a b c := d2
    have hab : (√(1 - b ^ 2) * √(1 - c ^ 2)) * (√(1 - c ^ 2) * √(1 - a ^ 2)) *
        (√(1 - a ^ 2) * √(1 - b ^ 2)) = (1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2) := by
      calc _ = √(1 - a ^ 2) ^ 2 * √(1 - b ^ 2) ^ 2 * √(1 - c ^ 2) ^ 2 := by ring
        _ = _ := by rw [a2, b2, c2]
    generalize √(1 - a ^ 2) = A at *
    generalize √(1 - b ^ 2) = B at *
    generalize √(1 - c ^ 2) = C at *
    generalize √(gramD a b c) = E at *
    have e : ∀ X Y : ℝ, (X / ((B * C) * (C * A) * (A * B))) * (Y / (2 * (1 + a) * (1 + b) * (1 + c)))
        = X * Y / (((1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2)) * (2 * (1 + a) * (1 + b) * (1 + c))) := by
      intro X Y; rw [hab, div_mul_div_comm]
    trans (((E ^ 2 * ((a - b * c) + (b - c * a) + (c - a * b)) -
          (a - b * c) * (b - c * a) * (c - a * b)) / ((B * C) * (C * A) * (A * B))) *
        (((1 + a + b + c) ^ 2 - gramD a b c) / (2 * (1 + a) * (1 + b) * (1 + c))) +
      ((E ^ 2 - ((a - b * c) * (b - c * a) + (b - c * a) * (c - a * b) +
          (c - a * b) * (a - b * c))) * E / ((B * C) * (C * A) * (A * B))) *
        (2 * (1 + a + b + c) * E / (2 * (1 + a) * (1 + b) * (1 + c))))
    · field_simp; ring
    · rw [e, e, ← add_div, div_eq_one_iff_eq (by positivity)]
      have : E ^ 4 = gramD a b c ^ 2 := by rw [← dd]; ring
      ring_nf
      simp only [this, dd]
      unfold gramD
      ring
  have r (a b c : ℝ) : 0 ≤ ang a b c ∧ ang a b c ≤ π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have := r a b c
  have := r b c a
  have := r c a b
  have pp := pi_pos
  have lt1 : 0 < ang a b c + ang b c a + ang c a b := by
    by_contra h
    have z1 : ang a b c = 0 := by linarith
    have := S1
    rw [z1, sin_zero] at this
    have : 0 < √(gramD a b c) / (√(1 - b ^ 2) * √(1 - c ^ 2)) := by positivity
    linarith
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 one
  linarith

/-! ### Three contacts -/

/-- `B` of Section 4, `D = B/(4 ∏ x²)` -/
def Bq (d e f : ℝ) : ℝ := 2 + d + e + f - d ^ 2 - e ^ 2 - f ^ 2 + d * e + e * f + f * d
/-- `d = x² - 1` -/
def dq (u : ℝ) : ℝ := 2 * u + u ^ 2

theorem dq_nonneg {u : ℝ} (h : 0 ≤ u) : 0 ≤ dq u := by unfold dq; positivity
theorem dq_le {u : ℝ} (h : 0 ≤ u) (h1 : u ≤ 0.26) : dq u ≤ 0.5876 := by unfold dq; nlinarith

theorem Bq_pos {d e f : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876)
    (f0 : 0 ≤ f) (f1 : f ≤ 0.5876) : 2 ≤ Bq d e f := by
  unfold Bq
  nlinarith [mul_nonneg d0 e0, mul_nonneg e0 f0, mul_nonneg f0 d0,
    mul_nonneg d0 (by linarith : 0 ≤ 1 - d), mul_nonneg e0 (by linarith : 0 ≤ 1 - e),
    mul_nonneg f0 (by linarith : 0 ≤ 1 - f)]

theorem gramD_ct {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    gramD (ct b c) (ct c a) (ct a b) =
      Bq (dq a) (dq b) (dq c) / (2 * (1 + a) * (1 + b) * (1 + c)) ^ 2 := by
  have : 0 < 1 + a := by linarith
  have : 0 < 1 + b := by linarith
  have : 0 < 1 + c := by linarith
  unfold gramD ct contact Bq dq
  field_simp
  ring

theorem ct_sq_lt {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    0 < ct b c ∧ ct b c ^ 2 < 1 := by
  have d : 0 < 2 * (1 + b) * (1 + c) := by positivity
  have e : ct b c = ((1 + b) ^ 2 + (1 + c) ^ 2 - 1) / (2 * (1 + b) * (1 + c)) := rfl
  have p : 0 < ct b c := by rw [e]; apply div_pos <;> nlinarith
  refine ⟨p, ?_⟩
  have : ct b c < 1 := by rw [e, div_lt_one d]; nlinarith [sq_nonneg (b - c)]
  nlinarith

/-- minus the arctangent part of the angle at the first corner -/
noncomputable def psi (a e f : ℝ) : ℝ :=
  arctan ((1 + e + f + dq a * e + dq a * f - dq a ^ 2 - e * f) /
    (2 * (1 + a) * √(Bq (dq a) e f)))

theorem ang_psi {a b c : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.26) (b0 : 0 ≤ b) (b1 : b ≤ 0.26)
    (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    ang (ct b c) (ct c a) (ct a b) = π / 2 - psi a (dq b) (dq c) := by
  have B := Bq_pos (dq_nonneg a0) (dq_le a0 a1) (dq_nonneg b0) (dq_le b0 b1) (dq_nonneg c0)
    (dq_le c0 c1)
  have xa : 0 < 1 + a := by linarith
  have xb : 0 < 1 + b := by linarith
  have xc : 0 < 1 + c := by linarith
  have D := gramD_ct a0 b0 c0
  rw [ang_arctan (ct_sq_lt c0 c1 a0 a1).2 (ct_sq_lt a0 a1 b0 b1).2
    (by rw [D]; exact div_pos (by linarith) (by positivity)), D, Real.sqrt_div (by linarith),
    Real.sqrt_sq (by positivity), psi]
  congr 2
  have sB := Real.sqrt_pos.2 (by linarith : 0 < Bq (dq a) (dq b) (dq c))
  generalize √(Bq (dq a) (dq b) (dq c)) = Q at *
  unfold ct contact dq
  field_simp
  ring

theorem Astar_psi : Astar = π / 2 - psi 0 0 0 := by
  have := ang_psi (a := 0) (b := 0) (c := 0) le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
    (by norm_num)
  rw [show dq 0 = 0 by norm_num [dq]] at this
  rw [← this, Astar, ang]
  have e : ct 0 0 = 1 / 2 := by norm_num [ct, contact]
  rw [e, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### Formula (7) -/

theorem angle_sum_dq {a b c : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.26) (b0 : 0 ≤ b) (b1 : b ≤ 0.26)
    (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    ang (ct b c) (ct c a) (ct a b) + ang (ct c a) (ct a b) (ct b c) +
        ang (ct a b) (ct b c) (ct c a) - π =
      2 * arctan (√(Bq (dq a) (dq b) (dq c)) / (2 * (1 + a) * (1 + b) * (1 + c) +
        (1 + a) * (1 + dq b + dq c) + (1 + b) * (1 + dq c + dq a) +
        (1 + c) * (1 + dq a + dq b))) := by
  have B := Bq_pos (dq_nonneg a0) (dq_le a0 a1) (dq_nonneg b0) (dq_le b0 b1) (dq_nonneg c0)
    (dq_le c0 c1)
  have xa : 0 < 1 + a := by linarith
  have xb : 0 < 1 + b := by linarith
  have xc : 0 < 1 + c := by linarith
  have D := gramD_ct a0 b0 c0
  have t1 := ct_sq_lt b0 b1 c0 c1
  have t2 := ct_sq_lt c0 c1 a0 a1
  have t3 := ct_sq_lt a0 a1 b0 b1
  rw [angle_sum t1.2 t2.2 t3.2 (by rw [D]; exact div_pos (by linarith) (by positivity))
    (by linarith [t1.1, t2.1, t3.1]), D, Real.sqrt_div (by linarith), Real.sqrt_sq (by positivity)]
  congr 2
  have da := dq_nonneg a0
  have db := dq_nonneg b0
  have dc := dq_nonneg c0
  have e : 1 + ct b c + ct c a + ct a b = (2 * (1 + a) * (1 + b) * (1 + c) +
        (1 + a) * (1 + dq b + dq c) + (1 + b) * (1 + dq c + dq a) +
        (1 + c) * (1 + dq a + dq b)) / (2 * (1 + a) * (1 + b) * (1 + c)) := by
    unfold ct contact dq; field_simp; ring
  rw [e]; field_simp

/-- the arctangent step of (7), from the polynomial inequality -/
theorem core7 {s P V N Bv : ℝ} (s0 : 0 ≤ s) (hs : s ≤ 0.52) (P0 : 0 ≤ P) (V0 : 0 ≤ V)
    (P1 : P ≤ s ^ 2 / 3) (P2 : 0.26 * (s - 0.26) ≤ P) (V1 : 9 * V ≤ s * P) (N0 : 0 < N)
    (B : 2 ≤ Bv) (eN : N = 5 + 7 * s + 2 * s ^ 2 + (2 + s) * P - V)
    (eB : Bv = 2 + 2 * s - 3 * s ^ 2 - 4 * s ^ 3 - s ^ 4 +
      (10 + 14 * s + 4 * s ^ 2) * P - P ^ 2 - (18 + 6 * s) * V) :
    arctan (√2 / 5) ≤ √2 / 2 * (s / 3 + 0.0565 * s ^ 2 - 0.552 * P) + arctan (√Bv / N) := by
  have h := core7L s0 hs P0 P1 P2
  have L0 := L7_pos s0 hs P0 (by nlinarith)
  have hL : L7 s P ≤ Bv := by
    unfold L7
    rw [eB]
    have := mul_le_mul_of_nonneg_left V1 (by positivity : 0 ≤ (18 + 6 * s) / 9)
    nlinarith
  have hM : N ≤ M7 s P := by unfold M7; rw [eN]; linarith
  have : √(L7 s P) / M7 s P ≤ √Bv / N :=
    div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hL) N0 hM
  have := arctan_strictMono.monotone this
  unfold r7 at h
  linarith

theorem _root_.KeplerHand.Ch2.angleSum7 : AngleSum7 := by
  intro a b c ⟨a0, a1, b0, b1, c0, c1, hs⟩
  have E := angle_sum_dq a0 a1 b0 b1 c0 c1
  have E0 := angle_sum_dq (a := 0) (b := 0) (c := 0) le_rfl (by norm_num) le_rfl (by norm_num)
    le_rfl (by norm_num)
  have eA : ang (ct 0 0) (ct 0 0) (ct 0 0) = Astar := by
    have := ang_psi (a := 0) (b := 0) (c := 0) le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
      (by norm_num)
    rw [this, show dq 0 = 0 by norm_num [dq], ← Astar_psi]
  rw [eA, show dq 0 = 0 by norm_num [dq], show Bq 0 0 0 = 2 by norm_num [Bq]] at E0
  have B := Bq_pos (dq_nonneg a0) (dq_le a0 a1) (dq_nonneg b0) (dq_le b0 b1) (dq_nonneg c0)
    (dq_le c0 c1)
  set N := 2 * (1 + a) * (1 + b) * (1 + c) + (1 + a) * (1 + dq b + dq c) +
    (1 + b) * (1 + dq c + dq a) + (1 + c) * (1 + dq a + dq b) with hN
  have da := dq_nonneg a0
  have db := dq_nonneg b0
  have dc := dq_nonneg c0
  have N0 : 0 < N := by positivity
  set s := a + b + c with hs'
  set P := a * b + b * c + c * a with hP
  set V := a * b * c with hV
  have s0 : 0 ≤ s := by positivity
  have P0 : 0 ≤ P := by positivity
  have V0 : 0 ≤ V := by positivity
  have P1 : P ≤ s ^ 2 / 3 := by
    rw [hP, hs']; nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have V1 : 9 * V ≤ s * P := by
    rw [hV, hs', hP]
    nlinarith [mul_nonneg a0 (sq_nonneg (b - c)), mul_nonneg b0 (sq_nonneg (c - a)),
      mul_nonneg c0 (sq_nonneg (a - b))]
  have P2 : 0.26 * (s - 0.26) ≤ P := by
    rw [hs', hP]
    rcases le_total 0.26 (a + b) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1), mul_nonneg c0 (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg a0 b0, mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 h)]
  have eN : N = 5 + 7 * s + 2 * s ^ 2 + (2 + s) * P - V := by
    rw [hN, hs', hP, hV]; unfold dq; ring
  have eB : Bq (dq a) (dq b) (dq c) = 2 + 2 * s - 3 * s ^ 2 - 4 * s ^ 3 - s ^ 4 +
      (10 + 14 * s + 4 * s ^ 2) * P - P ^ 2 - (18 + 6 * s) * V := by
    rw [hs', hP, hV]; unfold Bq dq; ring
  have sh := core7 s0 hs P0 V0 P1 P2 V1 N0 B eN eB
  have sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e5 : 2 * (1 + (0:ℝ)) * (1 + 0) * (1 + 0) + (1 + 0) * (1 + 0 + 0) + (1 + 0) * (1 + 0 + 0) +
      (1 + 0) * (1 + 0 + 0) = 5 := by norm_num
  rw [e5] at E0
  have l1 : 1.41421 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have l2 : √2 ≤ 1.41422 := Real.sqrt_le_iff.2 (by norm_num)
  have last : √2 * (s / 3 + 0.0565 * s ^ 2 - 0.552 * P) ≤ √2 / 3 * s + 0.08 * (a ^ 2 + b ^ 2 + c ^ 2) - 0.62 * P := by
    have : a ^ 2 + b ^ 2 + c ^ 2 = s ^ 2 - 2 * P := by rw [hs', hP]; ring
    rw [this]
    nlinarith [mul_nonneg (sub_nonneg.2 l2) (sq_nonneg s), mul_nonneg (sub_nonneg.2 l1) P0,
      sq_nonneg s]
  linarith

/-! ### Formula (8) -/

/-- derivative of the angle in the lift of another corner -/
theorem psi_deriv {a e f : ℝ} (xa : 0 < 1 + a) (B : 0 < Bq (dq a) e f)
    (P : 0 < 3 + 2 * (dq a + e) - (dq a - e) ^ 2) :
    HasDerivAt (fun e => psi a e f) ((1 + a) * (1 + dq a + e - 2 * f) /
      (√(Bq (dq a) e f) * (3 + 2 * (dq a + e) - (dq a - e) ^ 2))) e := by
  have sB := Real.sqrt_pos.2 B
  have sB2 := Real.sq_sqrt B.le
  have dB : HasDerivAt (fun e => Bq (dq a) e f) (1 - 2 * e + dq a + f) e := by
    have h := hasDerivAt_id e
    have := (((((h.const_add (2 + dq a)).add_const f).sub_const (dq a ^ 2)).sub (h.pow 2)).sub_const
      (f ^ 2)).add (((h.const_mul (dq a)).add (h.mul_const f)).add_const (f * dq a))
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e => ?_)).congr_deriv ?_
    · simp [Bq]; ring
    · simp; ring
  have dn : HasDerivAt (fun e => 1 + e + f + dq a * e + dq a * f - dq a ^ 2 - e * f)
      (1 + dq a - f) e := by
    have h := hasDerivAt_id e
    have := ((((h.const_add 1).add_const f).add (h.const_mul (dq a))).add_const
      (dq a * f - dq a ^ 2)).sub (h.mul_const f)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e => ?_)).congr_deriv ?_
    · simp; ring
    · simp
  have := (dn.div ((dB.sqrt B.ne').const_mul (2 * (1 + a))) (by positivity)).arctan
  refine this.congr_deriv ?_
  have xd : (1 + a) ^ 2 = 1 + dq a := by unfold dq; ring
  have id : (1 + e + f + dq a * e + dq a * f - dq a ^ 2 - e * f) ^ 2 +
      4 * (1 + a) ^ 2 * Bq (dq a) e f = (3 + 2 * (dq a + e) - (dq a - e) ^ 2) *
      (3 + 2 * (dq a + f) - (dq a - f) ^ 2) := by rw [xd]; unfold Bq; ring
  have P3 : 0 < 3 + 2 * (dq a + f) - (dq a - f) ^ 2 := by
    have : 0 < (3 + 2 * (dq a + e) - (dq a - e) ^ 2) * (3 + 2 * (dq a + f) - (dq a - f) ^ 2) := by
      rw [← id]; positivity
    exact pos_of_mul_pos_right this P.le
  have id2 : 2 * Bq (dq a) e f * (1 + dq a - f) -
      (1 + e + f + dq a * e + dq a * f - dq a ^ 2 - e * f) * (1 - 2 * e + dq a + f) =
      (1 + dq a + e - 2 * f) * (3 + 2 * (dq a + f) - (dq a - f) ^ 2) := by unfold Bq; ring
  have one : 1 + ((1 + e + f + dq a * e + dq a * f - dq a ^ 2 - e * f) /
      (2 * (1 + a) * √(Bq (dq a) e f))) ^ 2 = (3 + 2 * (dq a + e) - (dq a - e) ^ 2) *
      (3 + 2 * (dq a + f) - (dq a - f) ^ 2) / (4 * (1 + a) ^ 2 * Bq (dq a) e f) := by
    rw [← id, div_pow, mul_pow, sB2]; field_simp; ring
  simp only [Pi.div_apply]
  rw [one]
  generalize 1 + e + f + dq a * e + dq a * f - dq a ^ 2 - e * f = n at *
  generalize 3 + 2 * (dq a + e) - (dq a - e) ^ 2 = P2 at *
  generalize 3 + 2 * (dq a + f) - (dq a - f) ^ 2 = Q3 at *
  generalize √(Bq (dq a) e f) = R at *
  rw [← sB2] at id2 ⊢
  field_simp
  linear_combination 4 * id2

/-- the loss rate `L₁`: `∂` in the lift `v` of the neighbor, `u` the lift at the angle -/
theorem loss_rate {u v f : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 0.26) (v0 : 0 ≤ v) (v1 : v ≤ 0.26)
    (f0 : 0 ≤ f) (f1 : f ≤ 0.5876) :
    (1 + u) * (1 + dq u + dq v - 2 * f) / (√(Bq (dq u) (dq v) f) *
      (3 + 2 * (dq u + dq v) - (dq u - dq v) ^ 2)) * (2 * (1 + v)) ≤
      √2 / 3 + 0.88 * u + 0.55 * v + 1.24 * v ^ 2 := by
  have d0 := dq_nonneg u0
  have d1 := dq_le u0 u1
  have e0 := dq_nonneg v0
  have e1 := dq_le v0 v1
  have B0 := Bz_ge d0 d1 e0 e1
  have le : Bz (dq u) (dq v) ≤ Bq (dq u) (dq v) f := by unfold Bz Bq; nlinarith
  have P := Pz_ge d0 d1 e0 e1
  have s0 := Real.sqrt_pos.2 (by linarith : 0 < Bz (dq u) (dq v))
  have s1 := Real.sqrt_le_sqrt le
  have x2 (w : ℝ) (w0 : 0 ≤ w) : √(1 + dq w) = 1 + w := by
    rw [show 1 + dq w = (1 + w) ^ 2 by unfold dq; ring, Real.sqrt_sq (by linarith)]
  -- the loss decreases with the third lift
  have step : (1 + u) * (1 + dq u + dq v - 2 * f) / (√(Bq (dq u) (dq v) f) *
      (3 + 2 * (dq u + dq v) - (dq u - dq v) ^ 2)) * (2 * (1 + v)) ≤ Lz (dq u) (dq v) := by
    rw [Lz, x2 u u0, x2 v v0, div_mul_eq_mul_div]
    have : (3 + 2 * (dq u + dq v) - (dq u - dq v) ^ 2) = Pz (dq u) (dq v) := rfl
    rw [this]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
    have : 0 ≤ (1 + u) * (1 + v) * f := by positivity
    linarith
  have h := L1_le d0 d1 e0 e1
  have hu := (mz_le u0 u1).1
  have hv := (mz_le v0 v1).2
  rw [show 2 * u + u ^ 2 = dq u from rfl] at hu
  rw [show 2 * v + v ^ 2 = dq v from rfl] at hv
  linarith

/-- one neighbor's lift goes to zero -/
theorem loss_int {u v f : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 0.26) (v0 : 0 ≤ v) (v1 : v ≤ 0.26)
    (f0 : 0 ≤ f) (f1 : f ≤ 0.5876) :
    psi u (dq v) f ≤ psi u 0 f + √2 / 3 * v + 0.383 * v ^ 2 + 0.88 * (u * v) := by
  let G : ℝ → ℝ := fun v => √2 / 3 * v + 0.275 * v ^ 2 + 0.4134 * v ^ 3 + 0.88 * (u * v) -
    psi u (dq v) f
  have dG (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 0.26) : HasDerivAt G
      (√2 / 3 + 0.55 * w + 1.2402 * w ^ 2 + 0.88 * u -
        (1 + u) * (1 + dq u + dq w - 2 * f) / (√(Bq (dq u) (dq w) f) *
          (3 + 2 * (dq u + dq w) - (dq u - dq w) ^ 2)) * (2 * (1 + w))) w := by
    have d0 := dq_nonneg u0
    have d1 := dq_le u0 u1
    have e0 := dq_nonneg w0
    have e1 := dq_le w0 w1
    have B := Bq_pos d0 d1 e0 e1 f0 f1
    have P : 0 < 3 + 2 * (dq u + dq w) - (dq u - dq w) ^ 2 := by nlinarith
    have dd : HasDerivAt dq (2 * (1 + w)) w := by
      have := ((hasDerivAt_id w).const_mul 2).add ((hasDerivAt_id w).pow 2)
      refine this.congr_deriv ?_
      simp; ring
    have a := (psi_deriv (f := f) (by linarith : 0 < 1 + u) (by linarith) P).comp w dd
    have h := hasDerivAt_id w
    have b := ((((h.const_mul (√2 / 3)).add ((h.pow 2).const_mul 0.275)).add
      ((h.pow 3).const_mul 0.4134)).add ((h.const_mul u).const_mul 0.88)).sub a
    refine b.congr_deriv ?_
    simp; ring
  have mono : MonotoneOn G (Set.Icc 0 v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun w hw => (dG w hw.1 (hw.2.trans v1)).continuousAt.continuousWithinAt)
      (fun w hw => (dG w (interior_subset hw).1
        ((interior_subset hw).2.trans v1)).hasDerivWithinAt) (fun w hw => ?_)
    have := loss_rate u0 u1 (interior_subset hw).1 ((interior_subset hw).2.trans v1) f0 f1
    nlinarith [sq_nonneg w]
  have := mono ⟨le_rfl, v0⟩ ⟨v0, le_rfl⟩ v0
  simp only [G] at this
  rw [show dq 0 = 0 by norm_num [dq]] at this
  have : 0 ≤ v ^ 2 * (0.26 - v) := mul_nonneg (sq_nonneg v) (by linarith)
  nlinarith

theorem psi_swap (u e f : ℝ) : psi u e f = psi u f e := by
  unfold psi Bq
  rw [show 1 + e + f + dq u * e + dq u * f - dq u ^ 2 - e * f =
    1 + f + e + dq u * f + dq u * e - dq u ^ 2 - f * e by ring,
    show 2 + dq u + e + f - dq u ^ 2 - e ^ 2 - f ^ 2 + dq u * e + e * f + f * dq u =
      2 + dq u + f + e - dq u ^ 2 - f ^ 2 - e ^ 2 + dq u * f + f * e + e * dq u by ring]

/-- the angle with its own lift only: `2 arcsin (1/√(4-x²))` -/
theorem psi_diag {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 0.26) :
    psi u 0 0 + √2 / 3 * u + 0.5 * u ^ 2 ≤ psi 0 0 0 := by
  have form (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 0.26) :
      psi w 0 0 = arctan ((1 - dq w) / (2 * √(2 - dq w))) := by
    have d1 := dq_le w0 w1
    have xw : 1 + dq w = (1 + w) ^ 2 := by unfold dq; ring
    have : Bq (dq w) 0 0 = (1 + w) ^ 2 * (2 - dq w) := by rw [← xw]; unfold Bq; ring
    rw [psi, this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    have := Real.sqrt_pos.2 (by linarith : 0 < 2 - dq w)
    have x0 : 0 < 1 + w := by linarith
    congr 1
    rw [show 1 + 0 + 0 + dq w * 0 + dq w * 0 - dq w ^ 2 - 0 * 0 = (1 + dq w) * (1 - dq w) by ring,
      xw]
    field_simp
  let G : ℝ → ℝ := fun w => -(√2 / 3 * w + 0.5 * w ^ 2) - arctan ((1 - dq w) / (2 * √(2 - dq w)))
  have dG (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 0.26) : HasDerivAt G
      (-(√2 / 3 + w) + 2 * (1 + w) / ((3 - dq w) * √(2 - dq w))) w := by
    have d1 := dq_le w0 w1
    have r0 : 0 < 2 - dq w := by linarith
    have sr := Real.sqrt_pos.2 r0
    have sr2 := Real.sq_sqrt r0.le
    have dd : HasDerivAt dq (2 * (1 + w)) w := by
      have := ((hasDerivAt_id w).const_mul 2).add ((hasDerivAt_id w).pow 2)
      refine this.congr_deriv ?_
      simp; ring
    have h := hasDerivAt_id w
    have b := (((h.const_mul (√2 / 3)).add ((h.pow 2).const_mul 0.5)).neg).sub
      (((dd.const_sub 1).div (((dd.const_sub 2).sqrt r0.ne').const_mul 2)
        (by positivity)).arctan)
    refine b.congr_deriv ?_
    have one : 1 + ((1 - dq w) / (2 * √(2 - dq w))) ^ 2 = (3 - dq w) ^ 2 / (4 * (2 - dq w)) := by
      rw [div_pow, mul_pow, sr2]; field_simp; ring
    simp only [Pi.div_apply]
    rw [one]
    have t3 : 0 < 3 - dq w := by linarith
    have e : dq w = 2 - √(2 - dq w) ^ 2 := by linarith
    generalize √(2 - dq w) = R at *
    rw [e] at t3 ⊢
    have : 2 - (2 - R ^ 2) = R ^ 2 := by ring
    rw [this]
    simp only [id]
    field_simp
    ring
  have mono : MonotoneOn G (Set.Icc 0 u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun w hw => (dG w hw.1 (hw.2.trans u1)).continuousAt.continuousWithinAt)
      (fun w hw => (dG w (interior_subset hw).1
        ((interior_subset hw).2.trans u1)).hasDerivWithinAt) (fun w hw => ?_)
    have w0 : 0 ≤ w := (interior_subset hw).1
    have w1 : w ≤ 0.26 := (interior_subset hw).2.trans u1
    have d1 := dq_le w0 w1
    have h := xm_ge w0 w1
    rw [show 2 * w + w ^ 2 = dq w from rfl] at h
    have : (1 + w) * mz (dq w) = 2 * (1 + w) / ((3 - dq w) * √(2 - dq w)) := by unfold mz; ring
    linarith
  have := mono ⟨le_rfl, u0⟩ ⟨u0, le_rfl⟩ u0
  rw [form u u0 u1, form 0 le_rfl (by norm_num)]
  simp only [G] at this
  linarith

theorem _root_.KeplerHand.Ch2.angleOne8 : AngleOne8 := by
  intro a b c ⟨a0, a1, b0, b1, c0, c1, _⟩
  rw [ang_psi a0 a1 b0 b1 c0 c1, Astar_psi]
  have h1 := loss_int a0 a1 b0 b1 (dq_nonneg c0) (dq_le c0 c1)
  have h2 := loss_int a0 a1 c0 c1 le_rfl (by norm_num : (0:ℝ) ≤ 0.5876)
  rw [psi_swap a 0 (dq c)] at h1
  have h3 := psi_diag a0 a1
  linarith

end KeplerHand.Ch2A
