module

public import KeplerHand.Ch3B.Scalar
public import KeplerHand.Trig

/-! Chapter 3, free side: the two fixed contacts. -/

@[expose] public section

open Real
namespace KeplerHand.Supported

/-- What this part uses from the trigonometry library. -/
structure TrigLib : Prop where
  cosAng : CosAng
  sinAng : SinAng
  angRange : AngRange
  angDeriv₁ : AngDeriv₁
  sgnDeriv : SgnDeriv
  sgnArctan : SgnArctan
  sgnRange : SgnRange
  sinSgn : SinSgn
  height63 : Height63
  contactBounds : ContactBounds
  contactSlope : ContactSlope

theorem contact_one (a : ℝ) (ha : 0 ≤ a) : contact 1 (1 + a) = (1 + a) / 2 := by
  unfold contact; field_simp; ring

/-- `2 ∂₂c(x,z) = (1-(x²-1)/z²)/x ≥ (2-1.26²)/1.26 > .327`, integrated in the second radius from `1`
to `1+b` at `x = 1+a`. -/
theorem contact_slope327 {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 0.26) (hb : 0 ≤ b) :
    (1 + a) / 2 + 0.327 / 2 * b ≤ contact (1 + b) (1 + a) := by
  have key := le_of_deriv_nonneg (f := fun z => contact z (1 + a) - 0.327 / 2 * z)
    (f' := fun z => (1 - ((1 + a) ^ 2 - 1) / z ^ 2) / (2 * (1 + a)) - 0.327 / 2)
    (p := 1) (q := 1 + b) (by linarith)
    (fun z hz => by
      have := (contactDeriv z (1 + a) (by linarith [hz.1]) (by linarith)).sub
        ((hasDerivAt_id z).const_mul (0.327 / 2))
      refine this.congr_deriv ?_
      ring)
    (fun z hz => by
      have hz2 : 1 ≤ z ^ 2 := one_le_pow₀ hz.1
      have h1 : ((1 + a) ^ 2 - 1) / z ^ 2 ≤ (1 + a) ^ 2 - 1 :=
        div_le_self (by nlinarith) hz2
      have h2 : (0.327 : ℝ) / 2 ≤ (1 - ((1 + a) ^ 2 - 1)) / (2 * (1 + a)) := by
        have h3 : (0.327 : ℝ) < (2 - 1.26 ^ 2) / 1.26 := by norm_num
        rw [le_div_iff₀ (by linarith)]
        nlinarith [mul_nonneg ha (sub_nonneg.2 ha1)]
      have h4 : (1 - ((1 + a) ^ 2 - 1)) / (2 * (1 + a)) ≤
          (1 - ((1 + a) ^ 2 - 1) / z ^ 2) / (2 * (1 + a)) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith)
  rw [contact_one a ha] at key
  linarith

/-- The scalar facts about the two contact dots used below. -/
structure Two (a b c X Y : ℝ) : Prop extends Lifts a b c where
  X0 : 0.5 ≤ X
  X1 : X ≤ 0.63
  Y0 : 0.5 ≤ Y
  Y1 : Y ≤ 0.63
  vy : (b + c) / 2 ≤ X + Y - 1
  va : a + 0.327 * ((b + c) / 2) ≤ X + Y - 1
  vlo : a + (b + c) / 2 - 1.5 * a * (b + c) ≤ X + Y - 1
  vhi : X + Y - 1 ≤ a + (b + c) / 2 - 1.1 * a * (b + c)
  dsgn : 0 ≤ (b - c) * (Y - X)
  dabs : |Y - X| ≤ |b - c| / 2
  dq : |Y - X| * (2 - b - c) ≤ |b - c| * (2 - X - Y)

set_option maxHeartbeats 1000000 in
theorem two_of_lifts (T : TrigLib) {a b c : ℝ} (h : Lifts a b c) :
    Two a b c (Xc a c) (Yc a b) := by
  obtain ⟨ha, hb, hc, hs⟩ := h
  have e1 : Xc a c = contact (1 + a) (1 + c) := contact_comm _ _
  have e2 : Yc a b = contact (1 + b) (1 + a) := contact_comm _ _
  obtain ⟨x1, x2, -, -, x3, -⟩ := T.contactBounds a c ha (by linarith) hc (by linarith)
  obtain ⟨y1, y2, -, -, y3, -⟩ := T.contactBounds a b ha (by linarith) hb (by linarith)
  have sX := T.contactSlope 1 (1 + c) (1 + a) le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  have sY := T.contactSlope 1 (1 + b) (1 + a) le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  have tX := T.contactSlope 1 (1 + a) (1 + c) le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  have tY := T.contactSlope 1 (1 + a) (1 + b) le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  rw [contact_one a ha] at sX sY
  rw [contact_one c hc] at tX
  rw [contact_one b hb] at tY
  have eX : contact (1 + c) (1 + a) = Xc a c := rfl
  have eY : contact (1 + a) (1 + b) = Yc a b := rfl
  rw [eX] at sX; rw [← e2] at sY; rw [← e1] at tX; rw [eY] at tY
  rw [← e1] at x1 x2 x3; rw [eY] at y1 y2 y3
  have hd : Yc a b - Xc a c = (b - c) * ((1 - (2 * a + a ^ 2) / ((1 + b) * (1 + c))) / (2 * (1 + a))) := by
    unfold Yc Xc contact; field_simp; ring
  set m := (1 - (2 * a + a ^ 2) / ((1 + b) * (1 + c))) / (2 * (1 + a)) with hm
  have hbc : (1 + b) * (1 + c) ≤ 1.3 := by nlinarith
  have hbc0 : 1 ≤ (1 + b) * (1 + c) := by nlinarith
  have hf1 : (2 * a + a ^ 2) / ((1 + b) * (1 + c)) ≤ 2 * a + a ^ 2 := div_le_self (by positivity) hbc0
  have hf2 : (2 * a + a ^ 2) * (10 / 13) ≤ (2 * a + a ^ 2) / ((1 + b) * (1 + c)) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hbc (by positivity : 0 ≤ 2 * a + a ^ 2)
    linarith
  have hm0 : 0 ≤ m := div_nonneg (by nlinarith) (by linarith)
  have hm1 : m ≤ 1 / 2 := by
    rw [hm, div_le_iff₀ (by linarith)]
    have : 0 ≤ (2 * a + a ^ 2) / ((1 + b) * (1 + c)) := by positivity
    linarith
  have hm2 : m * (2 - b - c) ≤ 2 - Xc a c - Yc a b := by
    have h1 : m ≤ (1 - 1.7 * a) / 2 := by
      rw [hm, div_le_iff₀ (by linarith)]; have := mul_nonneg ha (by linarith : 0 ≤ 0.26 - a); linarith
    have : m * (2 - b - c) ≤ (1 - 1.7 * a) / 2 * (2 - b - c) := by gcongr; linarith
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc]
  refine ⟨⟨ha, hb, hc, hs⟩, x3, by nlinarith [mul_nonneg ha hc], y3, by nlinarith [mul_nonneg ha hb],
    by linarith,
    by
      have k1 := contact_slope327 ha (by linarith) hb
      have k2 := contact_slope327 ha (by linarith) hc
      rw [show contact (1 + c) (1 + a) = Xc a c from rfl] at k2
      rw [← e2] at k1
      linarith, by nlinarith, by nlinarith, ?_, ?_, ?_⟩
  · rw [hd]; nlinarith [mul_nonneg hm0 (sq_nonneg (b - c))]
  · rw [hd, abs_mul, abs_of_nonneg hm0]; nlinarith [abs_nonneg (b - c)]
  · rw [hd, abs_mul, abs_of_nonneg hm0]; nlinarith [abs_nonneg (b - c)]

namespace Two
variable {a b c X Y : ℝ} (h : Two a b c X Y)
include h
theorem v0 : 0 ≤ X + Y - 1 := by linarith [h.X0, h.Y0]
theorem v1 : X + Y - 1 ≤ 0.26 := by linarith [h.X1, h.Y1]
theorem vlin : X + Y - 1 ≤ a + (b + c) / 2 := by
  nlinarith [h.vhi, mul_nonneg h.h₁ h.h₂, mul_nonneg h.h₁ h.h₃]
theorem yv : (b + c) / 2 ≤ 0.26 - (X + Y - 1) := by linarith [h.vlin, h.sum]
theorem dy : |Y - X| ≤ (b + c) / 2 := by
  have := h.dabs
  have h2 : |b - c| ≤ b + c := abs_le.2 ⟨by linarith [h.h₂, h.h₃], by linarith [h.h₂, h.h₃]⟩
  linarith
theorem d2 : (Y - X) ^ 2 ≤ ((b + c) / 2) ^ 2 := by
  have := h.dy; rw [← sq_abs]; gcongr
/-- `H ≥ .25 - .5 v` -/
theorem H1 : 0.25 - 0.5 * (X + Y - 1) ≤ (1 - X) * (1 - Y) := by
  nlinarith [h.d2, h.vy, h.h₂, h.h₃]
theorem H2 : 0.2331 - 0.37 * (X + Y - 1) ≤ (1 - X) * (1 - Y) := by
  nlinarith [h.d2, h.yv, h.h₂, h.h₃]
omit h in
theorem H3 : (1 - X) * (1 - Y) ≤ (1 - (X + Y - 1)) ^ 2 / 4 := by nlinarith [sq_nonneg (X - Y)]
theorem H0 : 0 < (1 - X) * (1 - Y) := by linarith [h.H1, h.v1]
end Two

/-- `D(t) = 2(1+t)H - (t-v)²` -/
theorem gram_eq (t X Y : ℝ) :
    gramD t X Y = 2 * (1 + t) * ((1 - X) * (1 - Y)) - (t - (X + Y - 1)) ^ 2 := by
  unfold gramD; ring

/-- the sharper bound beyond the switch -/
theorem gram_high {a b c X Y t : ℝ} (h : Two a b c X Y) (h1 : 0.45 ≤ t) (h2 : t ≤ 0.63) :
    0.25 ≤ gramD t X Y := by
  have hc : gramD t X Y = (0.63 - t) * (50 / 9) * gramD 0.45 X Y + (t - 0.45) * (50 / 9) * gramD 0.63 X Y
          + (0.63 - t) * (t - 0.45) := by unfold gramD; ring
  have g1 : 0.25 ≤ gramD 0.45 X Y := by
    unfold gramD
    nlinarith [mul_nonneg (sub_nonneg.2 h.X1) (sub_nonneg.2 h.Y1), mul_nonneg (sub_nonneg.2 h.X0) (sub_nonneg.2 h.Y0),
      mul_nonneg (sub_nonneg.2 h.X1) (sub_nonneg.2 h.X0), mul_nonneg (sub_nonneg.2 h.Y1) (sub_nonneg.2 h.Y0)]
  have g2 : 0.25 ≤ gramD 0.63 X Y := by
    unfold gramD
    nlinarith [mul_nonneg (sub_nonneg.2 h.X1) (sub_nonneg.2 h.Y1), mul_nonneg (sub_nonneg.2 h.X0) (sub_nonneg.2 h.Y0),
      mul_nonneg (sub_nonneg.2 h.X1) (sub_nonneg.2 h.X0), mul_nonneg (sub_nonneg.2 h.Y1) (sub_nonneg.2 h.Y0)]
  have a1 : (0.63 - t) * (50 / 9) * 0.25 ≤ (0.63 - t) * (50 / 9) * gramD 0.45 X Y :=
    mul_le_mul_of_nonneg_left g1 (by linarith)
  have a2 : (t - 0.45) * (50 / 9) * 0.25 ≤ (t - 0.45) * (50 / 9) * gramD 0.63 X Y :=
    mul_le_mul_of_nonneg_left g2 (by linarith)
  have a3 := mul_nonneg (by linarith : 0 ≤ 0.63 - t) (by linarith : 0 ≤ t - 0.45)
  rw [hc]; linarith

theorem gram_above {a b c X Y t : ℝ} (h : Two a b c X Y) (h1 : X + Y - 1 ≤ t) (h2 : t ≤ 0.63) :
    0.16 ≤ gramD t X Y := by
  rw [gram_eq]
  have := h.H1; have := h.v0; have := h.v1
  by_cases hx : t ≤ 0.45
  · nlinarith [mul_nonneg (by linarith : 0 ≤ t - (X+Y-1)) (by linarith : 0 ≤ 0.45 - t)]
  · have h3 := gram_high h (by linarith) h2
    rw [gram_eq] at h3; linarith
theorem tri_of {a b c X Y t : ℝ} (h : Two a b c X Y) (h0 : -1 < t) (h2 : t ≤ 0.63)
    (hD : 0 < gramD t X Y) : TriDots t X Y :=
  ⟨h0, by linarith, by linarith [h.X0], by linarith [h.X1], by linarith [h.Y0], by linarith [h.Y1], hD⟩

theorem contact_free_le (T : TrigLib) {a b c : ℝ} (h : Lifts a b c) :
    contact (1 + b) (1 + c) ≤ 0.5 + (b + c) / 2 - 1.1 * (b * c) ∧
    0.5 + (b + c) / 2 - 1.5 * (b * c) ≤ contact (1 + b) (1 + c) ∧
    contact (1 + b) (1 + c) ≤ 0.63 := by
  have := T.contactBounds b c h.h₂ (by linarith [h.h₁, h.h₃, h.sum]) h.h₃ (by linarith [h.h₁, h.h₂, h.sum])
  refine ⟨by linarith [this.2.1], by linarith [this.1], ?_⟩
  nlinarith [this.2.1, mul_nonneg h.h₂ h.h₃, h.h₁, h.sum]

end KeplerHand.Supported
