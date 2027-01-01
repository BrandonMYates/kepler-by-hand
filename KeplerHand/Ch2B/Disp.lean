module

public import KeplerHand.CircleCube
public import KeplerHand.Numerics
public import KeplerHand.Ch2B.Ref
public import KeplerHand.Ch2B.Angles
public import KeplerHand.Ch2C.Beyond

/-! Chapter 2, Section 6, "Range of the displacement", upper half, and the cap used for `L > 0`.

`BX` is `B(X) = arccos (.63/√(1-.63²) √((1-X)/(1+X)))`; `circB_le_BX` is `b_j ≤ B(X)` on a circle
of height at least `.63`; `BX_half` is `B(.5) < 1.0834`; `BX_deriv` with `BX_rate` is `B' < .71` on
`[.5,.686]`. `dispUpper` is (14). `negCap` is `s ≤ arctan (tan(.501)/.63) < .725`, from the caps on
the planar angles in Section 3. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ch2B
open KeplerHand.Ch2

/-- (14), before the switch, for `t ≤ v` -/
def DispUpper : Prop := ∀ a b c t : ℝ, Lifts a b c → -1 < t → t ≤ ct c a + ct a b - 1 →
  HeightGe 0.63 t (ct c a) (ct a b) →
  ang t (ct c a) (ct a b) - ang (ct c a + ct a b - 1) (ct c a) (ct a b) ≤
    0.26 + 1.2 * (ct c a + ct a b - 1)
/-- `s = |b_i| ≤ .725` for `t ≤ v` -/
def NegCap : Prop := ∀ a b c t : ℝ, Lifts a b c → -1 < t → t ≤ ct c a + ct a b - 1 →
  HeightGe 0.63 t (ct c a) (ct a b) → -0.725 ≤ sgnAng t (ct c a) (ct a b)

/-- the argument of the arccosine in `B(X)` -/
noncomputable def wX (X : ℝ) : ℝ := 0.63 / √(1 - 0.63 ^ 2) * √((1 - X) / (1 + X))
/-- `B(X)` -/
noncomputable def BX (X : ℝ) : ℝ := arccos (wX X)

theorem wX_pos {X : ℝ} (h0 : -1 < X) (h1 : X < 1) : 0 < wX X := by
  have : 0 < (1 - X) / (1 + X) := div_pos (by linarith) (by linarith)
  have : (0:ℝ) < 1 - 0.63 ^ 2 := by norm_num
  unfold wX; positivity

theorem wX_sq {X : ℝ} (h0 : -1 < X) (h1 : X < 1) :
    wX X ^ 2 = 0.3969 / 0.6031 * ((1 - X) / (1 + X)) := by
  have : 0 < (1 - X) / (1 + X) := div_pos (by linarith) (by linarith)
  rw [wX, mul_pow, div_pow, sq_sqrt (by norm_num), sq_sqrt this.le]; norm_num

/-- the angle at an end of a side of dot `X` is at most `B(X)` -/
theorem circB_le_BX {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hx : |x| < π / 2) :
    circB h x ≤ BX (circT h x) := by
  have h0 : 0 < h := by linarith
  have c := cos_pos_of_abs hx
  have S0 := circS_pos h0 h1 x
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have T1 : circT h x < 1 := by unfold circT; nlinarith [mul_pos p0 (pow_pos c 2)]
  have T0 := circT_gt h0 h1 x
  have w0 := wX_pos T0 T1
  have cb : 0 < cos (circB h x) := cos_arctan_pos _
  -- `cos² β = h²(1-X)/((1-h²)(1+X))`
  have key : wX (circT h x) ≤ cos (circB h x) := by
    refine le_of_sq_le_sq ?_ cb.le
    have e : cos (circB h x) ^ 2 = h ^ 2 * cos x ^ 2 / circS h x := by
      rw [cos_circB h0 h1 c, div_pow, sq_sqrt S0.le]; ring
    rw [wX_sq T0 T1, e]
    have e1 : 1 - circT h x = 2 * (1 - h ^ 2) * cos x ^ 2 := by unfold circT; ring
    have e2 : 1 + circT h x = 2 * circS h x := by rw [circT_eq]; ring
    rw [e1, e2, div_mul_div_comm, div_le_div_iff₀ (by positivity) S0]
    have k : 0.3969 * (1 - h ^ 2) ≤ 0.6031 * h ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 2 * cos x ^ 2 * circS h x)
    linarith
  have r1 : circB h x < π / 2 := arctan_lt_pi_div_two _
  have r0 : -(π / 2) < circB h x := neg_pi_div_two_lt_arctan _
  calc circB h x ≤ |circB h x| := le_abs_self _
    _ = arccos (cos |circB h x|) :=
      (arccos_cos (abs_nonneg _) (by linarith [abs_lt.2 ⟨r0, r1⟩, pi_pos])).symm
    _ ≤ _ := by rw [cos_abs]; exact arccos_le_arccos key

/-- `B(.5) < 1.0834` -/
theorem BX_half : BX 0.5 < 1.0834 := by
  have w0 := wX_pos (X := 0.5) (by norm_num) (by norm_num)
  have w2 := wX_sq (X := 0.5) (by norm_num) (by norm_num)
  have wl : 0.46836 ≤ wX 0.5 := le_of_sq_le_sq (by rw [w2]; norm_num) w0.le
  have : √(1 - wX 0.5 ^ 2) / wX 0.5 ≤ 1.88645 := by
    rw [div_le_iff₀ w0, sqrt_le_left (by positivity), mul_pow, w2]; norm_num
  have k := arctan_strictMono.monotone this
  have := (atan_of_chk (S := 1000000000) (n := 188645) (d := 100000) (a := 0) (b := 10833800)
    (e := 10000000) (by norm_num) (by decide +kernel)).2
  have k' : arctan 1.88645 < 1.0834 := by norm_num at this ⊢; linarith
  rw [BX, arccos_eq_arctan w0]
  exact k.trans_lt k'

/-- `(B')² = .63²/((1-X)(1+X)²(1+X-2(.63)²))` -/
theorem BX_deriv {X : ℝ} (h0 : 0 < X) (h1 : X < 1) :
    HasDerivAt BX (√(0.63 ^ 2 / ((1 - X) * (1 + X) ^ 2 * (1 + X - 2 * 0.63 ^ 2)))) X := by
  have a0 : 0 < 1 - X := by linarith
  have a1 : 0 < 1 + X := by linarith
  have a2 : 0 < 1 + X - 2 * 0.63 ^ 2 := by norm_num; linarith
  have w0 := wX_pos (by linarith) h1
  have w2 := wX_sq (by linarith) h1
  have q0 : 0 < (1 - X) / (1 + X) := by positivity
  have w1 : wX X ^ 2 = 1 - (1 + X - 2 * 0.63 ^ 2) / (0.6031 * (1 + X)) := by
    rw [w2]; field_simp; ring
  have w3 : 0 < 1 - wX X ^ 2 := by rw [w1, sub_sub_cancel]; positivity
  have hid := hasDerivAt_id X
  have dq : HasDerivAt (fun X : ℝ => (1 - X) / (1 + X)) (-2 / (1 + X) ^ 2) X := by
    refine ((hid.const_sub 1).div (hid.const_add 1) a1.ne').congr_deriv ?_
    simp only [id]; congr 1; ring
  have dw : HasDerivAt wX (0.63 / √(1 - 0.63 ^ 2) * (-2 / (1 + X) ^ 2 / (2 * √((1 - X) / (1 + X))))) X :=
    (dq.sqrt q0.ne').const_mul _
  have dB := (hasDerivAt_arccos (by linarith : wX X ≠ -1) (by nlinarith : wX X ≠ 1)).comp X dw
  refine dB.congr_deriv ?_
  symm
  have kk : (0:ℝ) < √(1 - 0.63 ^ 2) := sqrt_pos.2 (by norm_num)
  have k2 : √((1:ℝ) - 0.63 ^ 2) ^ 2 = 0.6031 := by rw [sq_sqrt (by norm_num)]; norm_num
  have s0 := sqrt_pos.2 q0
  have s2 := sq_sqrt q0.le
  have u0 := sqrt_pos.2 w3
  have u2 := sq_sqrt w3.le
  have pos : 0 ≤ -(1 / √(1 - wX X ^ 2)) *
      (0.63 / √(1 - 0.63 ^ 2) * (-2 / (1 + X) ^ 2 / (2 * √((1 - X) / (1 + X))))) := by
    have : -(1 / √(1 - wX X ^ 2)) *
      (0.63 / √(1 - 0.63 ^ 2) * (-2 / (1 + X) ^ 2 / (2 * √((1 - X) / (1 + X))))) =
      (1 / √(1 - wX X ^ 2)) *
      (0.63 / √(1 - 0.63 ^ 2) * (2 / (1 + X) ^ 2 / (2 * √((1 - X) / (1 + X))))) := by ring
    rw [this]; positivity
  rw [sqrt_eq_iff_mul_self_eq (by positivity) pos]
  have : ∀ A B C D : ℝ, -(1 / A) * (0.63 / B * (-2 / (1 + X) ^ 2 / (2 * C))) *
      (-(1 / A) * (0.63 / B * (-2 / (1 + X) ^ 2 / (2 * C)))) =
      0.63 ^ 2 / (A ^ 2 * B ^ 2 * C ^ 2 * ((1 + X) ^ 2) ^ 2) := by
    intro A B C D
    generalize (1 + X) ^ 2 = E
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [this _ _ _ 0, u2, k2, s2, w1]
  field_simp
  ring

/-- `B' < .71` on `[.5,.686]` -/
theorem BX_rate {X : ℝ} (h0 : 0.5 ≤ X) (h1 : X ≤ 0.686) :
    √(0.63 ^ 2 / ((1 - X) * (1 + X) ^ 2 * (1 + X - 2 * 0.63 ^ 2))) ≤ 0.71 := by
  have a0 : 0 < 1 - X := by linarith
  have a1 : 0 < 1 + X := by linarith
  have a2 : 0 < 1 + X - 2 * 0.63 ^ 2 := by norm_num at *; linarith
  rw [sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
  -- the denominator is concave here and is checked at the two ends
  obtain ⟨z, rfl⟩ : ∃ z, X = 0.5 + z := ⟨X - 0.5, by ring⟩
  have z0 : 0 ≤ z := by linarith
  have z1 : z ≤ 0.186 := by norm_num at *; linarith
  have : (1 - (0.5 + z)) * (1 + (0.5 + z)) ^ 2 * (1 + (0.5 + z) - 2 * 0.63 ^ 2) =
      0.794475 + z * (0.59535 - 2.5155 * z - 3.2062 * z ^ 2 - z ^ 3) := by ring
  rw [this]
  nlinarith [mul_nonneg z0 (sub_nonneg.2 z1), mul_nonneg (mul_nonneg z0 z0) (sub_nonneg.2 z1),
    mul_nonneg (mul_nonneg (mul_nonneg z0 z0) z0) (sub_nonneg.2 z1)]

theorem BX_le {X : ℝ} (h0 : 0.5 ≤ X) (h1 : X ≤ 0.686) : BX X ≤ 1.0834 + 0.71 * (X - 0.5) := by
  have d (Y : ℝ) (hY : Y ∈ Icc 0.5 X) := BX_deriv (X := Y) (by linarith [hY.1])
    (by linarith [hY.2])
  have mono : MonotoneOn (fun Y => 0.71 * Y - BX Y) (Icc 0.5 X) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun Y hY => (((hasDerivAt_id Y).const_mul 0.71).sub (d Y hY)).continuousAt.continuousWithinAt)
      (fun Y hY => (((hasDerivAt_id Y).const_mul 0.71).sub
        (d Y (interior_subset hY))).hasDerivWithinAt)
      (fun Y hY => by
        have := BX_rate (interior_subset hY).1 ((interior_subset hY).2.trans h1)
        linarith)
  have := mono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  have := BX_half
  simp only at *
  linarith

/-! ### The two bounds -/

theorem ct_range {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.26) (b0 : 0 ≤ b) (b1 : b ≤ 0.26) :
    0.5 ≤ ct a b ∧ ct a b ≤ 0.686 := by
  have p : 0 < 2 * (1 + a) * (1 + b) := by positivity
  have e : ct a b = ((1 + a) ^ 2 + (1 + b) ^ 2 - 1) / (2 * (1 + a) * (1 + b)) := rfl
  rw [e, le_div_iff₀ p, div_le_iff₀ p]
  constructor <;>
  nlinarith [mul_nonneg a0 b0, sq_nonneg (a - b), mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1),
    mul_nonneg a0 (sub_nonneg.2 a1), mul_nonneg b0 (sub_nonneg.2 b1)]

/-- the circle through the three directions -/
theorem to_circle {a b c t : ℝ} (hL : Lifts a b c) (ht : t ≤ ct c a + ct a b - 1)
    (hH : HeightGe 0.63 t (ct c a) (ct a b)) : ∃ h x₁ x₂ x₃, 0.63 ≤ h ∧ h < 1 ∧ IsComp x₁ x₂ x₃ ∧
      circT h x₂ = ct c a ∧ circT h x₃ = ct a b ∧ sgnAng t (ct c a) (ct a b) = circB h x₁ ∧
      ang t (ct c a) (ct a b) = circB h x₂ + circB h x₃ := by
  obtain ⟨a0, a1, b0, b1, c0, c1, -⟩ := hL
  have X := ct_range c0 c1 a0 a1
  have Y := ct_range a0 a1 b0 b1
  obtain ⟨h, x₁, x₂, x₃, hh, h1, H, e1, e2, e3⟩ := circleExists 0.63 t (ct c a) (ct a b)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) hH
  obtain ⟨-, -, B, A, -⟩ := circleFormulas h x₁ x₂ x₃ (by linarith) h1 H
  rw [← e1, ← e2, ← e3] at A B
  exact ⟨h, x₁, x₂, x₃, hh, h1, H, e2.symm, e3.symm, B, A⟩

/-- (14): `L ≤ .26 + 1.2 v` -/
theorem dispUpper : DispUpper := by
  intro a b c t hL _ ht hH
  obtain ⟨h, x₁, x₂, x₃, hh, h1, H, e2, e3, -, A⟩ := to_circle hL ht hH
  obtain ⟨v1, v2, v3, v4, -, -, q1, q2, -⟩ := refBounds a b c hL
  obtain ⟨a0, a1, b0, b1, c0, c1, -⟩ := hL
  have X := ct_range c0 c1 a0 a1
  have Y := ct_range a0 a1 b0 b1
  have b2 := circB_le_BX hh h1 H.2.1
  have b3 := circB_le_BX hh h1 H.2.2.1
  rw [e2] at b2
  rw [e3] at b3
  have b2 := b2.trans (BX_le X.1 X.2)
  have b3 := b3.trans (BX_le Y.1 Y.2)
  have q := q1.trans q2
  unfold qst at q
  unfold vv at *
  have v0 : 0 ≤ ct c a + ct a b - 1 := by linarith
  have Z := (refAngles sgnArctan (X := ct c a) (Y := ct a b) (by linarith) (by linarith)
    (by linarith) (by linarith) v0 (by linarith) q).2.2.1
  have q3 : ((ct a b - ct c a) / (1 - (ct c a + ct a b - 1))) ^ 2 ≤ 0.0225 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ((ct a b - ct c a) / (1 - (ct c a + ct a b - 1)))]
  have s2 : √2 ≤ 1.41422 := Real.sqrt_le_iff.2 (by norm_num)
  have As : Astar ≤ 1.2309595 := by linarith [Astar_lt]
  have pi0 := pi_gt_d6
  rw [A]
  generalize hv : ct c a + ct a b - 1 = v at *
  generalize ((ct a b - ct c a) / (1 - v)) ^ 2 = Q at *
  have V : √2 / 3 * v ≤ 0.471407 * v := by
    have := mul_le_mul_of_nonneg_right s2 v0; linarith
  have : 0 ≤ v ^ 2 * (0.316 - v) := mul_nonneg (sq_nonneg v) (by linarith)
  norm_num at *
  nlinarith [sq_nonneg v]

/-- the cap on the negative angle -/
theorem negCap : NegCap := by
  intro a b c t hL _ ht hH
  obtain ⟨h, x₁, x₂, x₃, hh, h1, H, e2, e3, B, -⟩ := to_circle hL ht hH
  obtain ⟨a0, a1, b0, b1, c0, c1, -⟩ := hL
  have X := ct_range c0 c1 a0 a1
  have Y := ct_range a0 a1 b0 b1
  have u2 := comp_le_of_dot hh h1 H.2.1 (by rw [e2]; exact X.2)
  have u3 := comp_le_of_dot hh h1 H.2.2.1 (by rw [e3]; exact Y.2)
  have pa := pi_gt_d4
  have lo : -0.5013 ≤ x₁ := by have := H.2.2.2; norm_num at *; linarith
  rw [B]
  -- `tan (.5013) ≤ .548`, `arctan (.548/.63) ≤ .725`
  have c1 := (atan_of_chk (S := 1000000000) (n := 548) (d := 1000) (a := 5013) (b := 100000)
    (e := 10000) (by norm_num) (by decide +kernel)).1
  have c2 := (atan_of_chk (S := 1000000000) (n := 87) (d := 100) (a := 0) (b := 725)
    (e := 1000) (by norm_num) (by decide +kernel)).2
  have t1 : -0.548 ≤ tan x₁ := by
    have k : arctan (-0.548) ≤ x₁ := by rw [arctan_neg]; norm_num at *; linarith
    by_contra hn
    have := arctan_strictMono (not_le.1 hn)
    rw [arctan_tan (abs_lt.1 H.1).1 (abs_lt.1 H.1).2] at this
    linarith
  have h0 : 0 < h := by linarith
  have t2 : -0.87 ≤ tan x₁ / h := by rw [le_div_iff₀ h0]; nlinarith
  have := arctan_strictMono.monotone t2
  rw [arctan_neg] at this
  unfold circB
  norm_num at *
  linarith

end KeplerHand.Ch2B
