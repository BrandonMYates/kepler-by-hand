module

public import KeplerHand.VolSector.Geom

/-! Chapter 23, section 4, "Angles": formulas (axis) and (gapangles). A corner at distances `p, q`
from the ends of `x` has distance `r = √(rad2 x p q)` from the axis and `off x p q` from the
middle plane (signed). -/

@[expose] public section

namespace KeplerHand.Vol

/-- signed distance from the middle plane -/
noncomputable def off (x p q : ℝ) : ℝ := (p ^ 2 - q ^ 2) / (2 * x)

theorem sq_left {x : ℝ} (hx : x ≠ 0) (p q : ℝ) :
    p ^ 2 = rad2 x p q + (x / 2 + off x p q) ^ 2 := by
  unfold rad2 axial off; field_simp; ring
theorem sq_right {x : ℝ} (hx : x ≠ 0) (p q : ℝ) :
    q ^ 2 = rad2 x p q + (x / 2 - off x p q) ^ 2 := by
  unfold rad2 axial off; field_simp; ring

/-- The identity behind (axis). -/
theorem two_perp {x : ℝ} (hx : x ≠ 0) (p q a b z : ℝ) :
    2 * perp x p q a b z =
      rad2 x p q + rad2 x a b + (off x p q - off x a b) ^ 2 - z ^ 2 := by
  unfold perp rad2 axial off; field_simp; ring

/-- A lower bound for the angle from an upper bound for the scalar product. -/
theorem lt_dih {x p q a b z φ C : ℝ} (h0 : 0 ≤ φ) (hpi : φ < Real.pi) (hC : C < Real.cos φ)
    (hp : 0 < rad2 x p q) (ha : 0 < rad2 x a b)
    (h : perp x p q a b z ≤ C * (Real.sqrt (rad2 x p q) * Real.sqrt (rad2 x a b))) :
    φ < dih x p q a b z := by
  unfold dih
  rw [← Real.arccos_cos h0 hpi.le]
  have hs : 0 < Real.sqrt (rad2 x p q * rad2 x a b) := Real.sqrt_pos.2 (mul_pos hp ha)
  have h1 : perp x p q a b z / Real.sqrt (rad2 x p q * rad2 x a b) ≤ C := by
    rw [div_le_iff₀ hs, Real.sqrt_mul hp.le]; exact h
  have h2 : perp x p q a b z / Real.sqrt (rad2 x p q * rad2 x a b) < Real.cos φ := by linarith
  by_cases h3 : -1 ≤ perp x p q a b z / Real.sqrt (rad2 x p q * rad2 x a b)
  · exact Real.arccos_lt_arccos h3 h2 (Real.cos_le_one _)
  · rwa [Real.arccos_of_le_neg_one (not_le.1 h3).le, Real.arccos_cos h0 hpi.le]

private theorem rad_le_aux {R X Y : ℝ} (hR : 2.2201 ≤ R) (hX : 6.0688 ≤ X) (hX' : X ≤ 7.0268)
    (hY : 0 ≤ Y) (h : (R + X / 4 + Y) ^ 2 - X * Y < 8 * R) : R ≤ 4.4521 := by
  have h1 : 0 ≤ Y * (R - X / 4) := mul_nonneg hY (by linarith)
  have h2 : (R + X / 4) ^ 2 < 8 * R := by nlinarith [sq_nonneg Y]
  have h3 : (R + 1.5172) ^ 2 ≤ (R + X / 4) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  by_contra hc
  nlinarith

/-- Bounds for `r²` and `s` at a critical edge. -/
theorem Corner.bounds {x p q : ℝ} (hx : Crit x) (h : Corner x p q) :
    2.2201 ≤ rad2 x p q ∧ rad2 x p q ≤ 4.4521 ∧ |off x p q| ≤ 0.70 := by
  obtain ⟨x1, x2⟩ := hx
  have x0 : x ≠ 0 := by linarith
  have hl := h.long (by linarith)
  have hs := h.sq_lt (by linarith)
  have e1 := sq_left x0 p q
  have e2 := sq_right x0 p q
  obtain ⟨p2, q2, R0, h⟩ := h
  have P4 : 4 ≤ p ^ 2 := by nlinarith
  have Q4 : 4 ≤ q ^ 2 := by nlinarith
  have X1 : (6.0688 : ℝ) ≤ x ^ 2 := by nlinarith
  have X2 : x ^ 2 ≤ 7.0268 := by nlinarith
  have dx : 0.5172 ≤ dd x := by unfold dd; linarith
  have dp : 0 ≤ dd p := dd_nonneg p2
  have dq : 0 ≤ dd q := dd_nonneg q2
  have key : ∀ i, 0 ≤ dd i → dd x ^ 2 + dd i ^ 2 < 1 → i ^ 2 ≤ 7.4236 := fun i hi h => by
    have : dd i ≤ 0.8559 := by nlinarith
    unfold dd at this; linarith
  have c3 : 0 ≤ 2 * dd x * dd p * dd q := by positivity
  have P7 := key p dp (by nlinarith)
  have Q7 := key q dq (by nlinarith)
  set y := off x p q with hy
  set R := rad2 x p q
  have y1 : |y| ≤ 0.70 := by
    rw [hy, off, abs_div, abs_of_pos (show 0 < 2 * x by linarith), div_le_iff₀ (by linarith),
      abs_le]
    constructor <;> nlinarith
  obtain ⟨y2, y3⟩ := abs_le.1 y1
  have R1 : 2.2201 ≤ R := by
    rcases le_total 0 y with hy0 | hy0
    · nlinarith
    · nlinarith
  refine ⟨R1, ?_, y1⟩
  have e3 : p ^ 2 * q ^ 2 = (R + x ^ 2 / 4 + y ^ 2) ^ 2 - x ^ 2 * y ^ 2 := by rw [e1, e2]; ring
  rw [e3] at h
  exact rad_le_aux R1 X1 X2 (sq_nonneg y) h

/-! ### Four cosines -/

private theorem cos_dbl {t k : ℝ} (hk : 0 ≤ k) (h : k ≤ Real.cos t) :
    2 * k ^ 2 - 1 ≤ Real.cos (2 * t) := by
  rw [Real.cos_two_mul]; nlinarith

private theorem cos_ge (x k₅ k₄ k₃ k₂ k₁ : ℝ) (h5 : k₅ ≤ 1 - (x / 32) ^ 2 / 2)
    (h50 : 0 ≤ k₅) (h4 : k₄ ≤ 2 * k₅ ^ 2 - 1) (h40 : 0 ≤ k₄) (h3 : k₃ ≤ 2 * k₄ ^ 2 - 1)
    (h30 : 0 ≤ k₃) (h2 : k₂ ≤ 2 * k₃ ^ 2 - 1) (h20 : 0 ≤ k₂) (h1 : k₁ ≤ 2 * k₂ ^ 2 - 1)
    (h10 : 0 ≤ k₁) : 2 * k₁ ^ 2 - 1 ≤ Real.cos x := by
  have a5 := h5.trans (Real.one_sub_sq_div_two_le_cos (x := x / 32))
  have a4 := h4.trans (cos_dbl h50 a5)
  have a3 := h3.trans (cos_dbl h40 a4)
  have a2 := h2.trans (cos_dbl h30 a3)
  have a1 := h1.trans (cos_dbl h20 a2)
  have a0 := cos_dbl h10 a1
  rwa [show 2 * (2 * (2 * (2 * (2 * (x / 32))))) = x by ring] at a0

theorem cos_any : (0.78 : ℝ) < Real.cos 0.67 :=
  lt_of_lt_of_le (by norm_num) (cos_ge 0.67 0.999780810 0.999123336 0.996494881 0.986004095 0.944408150
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem cos_short : (0.5619 : ℝ) < Real.cos 0.974 :=
  lt_of_lt_of_le (by norm_num) (cos_ge 0.974 0.999536779 0.998147545 0.992597043 0.970497779 0.883731878
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem cos_mixed : (0.58 : ℝ) < Real.cos 0.952 :=
  lt_of_lt_of_le (by norm_num) (cos_ge 0.952 0.999557468 0.998230263 0.992927315 0.971809305 0.888826650
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem cos_S : (0.54 : ℝ) < Real.cos 1 :=
  lt_of_lt_of_le (by norm_num) (cos_ge 1 0.999511718 0.998047348 0.992197017 0.968909841 0.877572559
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-! ### The planar estimates -/

private theorem prod_le {C r r' ρ ρ' : ℝ} (_hC : 0 ≤ C) (h1 : r ≤ ρ) (h2 : r' ≤ ρ')
    (h3 : C * r' ≤ r) (h4 : C * ρ ≤ r') :
    r ^ 2 + r' ^ 2 - 2 * C * (r * r') ≤ ρ ^ 2 + ρ' ^ 2 - 2 * C * (ρ * ρ') := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ ρ + r - 2 * (C * r') by linarith),
    mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ ρ' + r' - 2 * (C * ρ) by linarith)]

/-- the chord below the radius of a corner with spokes at most `2.4635` -/
private theorem cap_short {r s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.42)
    (h : r ^ 2 ≤ 2.4635 ^ 2 - (1.23175 + s) ^ 2) :
    ∃ ρ : ℝ, r ≤ ρ ∧ ρ ^ 2 = 2.4635 ^ 2 - (1.23175 + s) ^ 2 ∧ 2.1334 - 0.7282 * s ≤ ρ ∧
      ρ ≤ 2.1335 := by
  refine ⟨Real.sqrt (2.4635 ^ 2 - (1.23175 + s) ^ 2), Real.le_sqrt_of_sq_le h,
    Real.sq_sqrt (by nlinarith), Real.le_sqrt_of_sq_le ?_, ?_⟩
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩

private theorem cap_long {r s : ℝ} (h0 : 0.4 ≤ s) (h1 : s ≤ 0.615)
    (h : r ^ 2 ≤ 2.651 ^ 2 - (1.23175 + s) ^ 2) :
    ∃ ρ : ℝ, r ≤ ρ ∧ ρ ^ 2 = 2.651 ^ 2 - (1.23175 + s) ^ 2 ∧
      2.0892 - 0.8716 * (s - 0.4) ≤ ρ := by
  refine ⟨Real.sqrt (2.651 ^ 2 - (1.23175 + s) ^ 2), Real.le_sqrt_of_sq_le h,
    Real.sq_sqrt (by nlinarith), Real.le_sqrt_of_sq_le ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

private theorem plane_any {r r' : ℝ} (h1 : 1.49 ≤ r) (h2 : r ≤ 2.11) (h3 : 1.49 ≤ r')
    (h4 : r' ≤ 2.11) : r ^ 2 + r' ^ 2 - 2 * 0.78 * (r * r') ≤ 2.04 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

private theorem plane_S {r r' : ℝ} (h1 : 1.49 ≤ r) (h2 : r ≤ 2.11) (h3 : 1.49 ≤ r')
    (h4 : r' ≤ 2.11) : r ^ 2 + r' ^ 2 - 2 * 0.54 * (r * r') ≤ 5 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

private theorem plane_short {r r' s s' : ℝ} (h1 : 1.49 ≤ r) (_h2 : r ≤ 2.11) (h3 : 1.49 ≤ r')
    (h4 : r' ≤ 2.11) (s0 : 0 ≤ s) (s1 : s ≤ 0.42) (t0 : 0 ≤ s') (t1 : s' ≤ 0.42)
    (hr : r ^ 2 ≤ 2.4635 ^ 2 - (1.23175 + s) ^ 2)
    (hr' : r' ^ 2 ≤ 2.4635 ^ 2 - (1.23175 + s') ^ 2) :
    (s + s') ^ 2 + (r ^ 2 + r' ^ 2 - 2 * 0.5619 * (r * r')) ≤ 4 := by
  obtain ⟨ρ, a1, a2, a3, a4⟩ := cap_short s0 s1 hr
  obtain ⟨ρ', b1, b2, b3, b4⟩ := cap_short t0 t1 hr'
  refine (add_le_add_right (prod_le (by norm_num) a1 b1 (by linarith) (by linarith)) _).trans ?_
  have : (2.1334 - 0.7282 * s) * (2.1334 - 0.7282 * s') ≤ ρ * ρ' :=
    mul_le_mul a3 b3 (by linarith) (by linarith)
  nlinarith [mul_nonneg s0 t0, mul_nonneg s0 (sub_nonneg.2 t1), mul_nonneg t0 (sub_nonneg.2 s1),
    mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 t1)]

private theorem plane_mixed {r r' s s' : ℝ} (h1 : 1.49 ≤ r) (_h2 : r ≤ 2.11) (h3 : 1.49 ≤ r')
    (h4 : r' ≤ 2.11) (s0 : 0 ≤ s) (s1 : s ≤ 0.42) (t0 : 0 ≤ s') (t1 : s' ≤ 0.615)
    (hr : r ^ 2 ≤ 2.4635 ^ 2 - (1.23175 + s) ^ 2)
    (hr' : r' ^ 2 ≤ 2.651 ^ 2 - (1.23175 + s') ^ 2) :
    (s + s') ^ 2 + (r ^ 2 + r' ^ 2 - 2 * 0.58 * (r * r')) ≤ 4 := by
  obtain ⟨ρ, a1, a2, a3, a4⟩ := cap_short s0 s1 hr
  rcases le_total s' 0.4 with t2 | t2
  · refine (add_le_add_right (prod_le (by norm_num) a1 h4 (by linarith) (by linarith)) _).trans ?_
    nlinarith [mul_nonneg s0 t0, mul_nonneg s0 (sub_nonneg.2 t2), mul_nonneg t0 (sub_nonneg.2 s1),
      mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 t2), mul_nonneg t0 (sub_nonneg.2 t2)]
  · obtain ⟨ρ', b1, b2, b3⟩ := cap_long t2 t1 hr'
    refine (add_le_add_right (prod_le (by norm_num) a1 b1 (by linarith) (by linarith)) _).trans ?_
    have : (2.1334 - 0.7282 * s) * (2.0892 - 0.8716 * (s' - 0.4)) ≤ ρ * ρ' :=
      mul_le_mul a3 b3 (by linarith) (by linarith)
    nlinarith [mul_nonneg s0 (sub_nonneg.2 t2), mul_nonneg s0 (sub_nonneg.2 t1),
      mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 s1),
      mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 t1)]

/-! ### The angle bounds -/

theorem Corner.sqrt_bounds {x p q : ℝ} (hx : Crit x) (h : Corner x p q) :
    1.49 ≤ Real.sqrt (rad2 x p q) ∧ Real.sqrt (rad2 x p q) ≤ 2.11 := by
  obtain ⟨h1, h2, -⟩ := h.bounds hx
  exact ⟨Real.le_sqrt_of_sq_le (by norm_num at *; linarith),
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num at *; linarith⟩⟩

/-- Reduction to the plane: `s, s'` are the distances from the middle plane. -/
theorem dih_gt {x p q a b z φ C k : ℝ} (hx : Crit x) (hp : Corner x p q) (ha : Corner x a b)
    (h0 : 0 ≤ φ) (hpi : φ < 3) (hC : C < Real.cos φ) (hz : 0 ≤ k) (hk : k ≤ z)
    (h : (|off x p q| + |off x a b|) ^ 2 + (Real.sqrt (rad2 x p q) ^ 2
      + Real.sqrt (rad2 x a b) ^ 2
      - 2 * C * (Real.sqrt (rad2 x p q) * Real.sqrt (rad2 x a b))) ≤ k ^ 2) :
    φ < dih x p q a b z := by
  refine lt_dih h0 (hpi.trans Real.pi_gt_three) hC hp.2.2.1 ha.2.2.1 ?_
  have e := two_perp (show x ≠ 0 by linarith [hx.1]) p q a b z
  rw [Real.sq_sqrt hp.2.2.1.le, Real.sq_sqrt ha.2.2.1.le] at h
  have h1 : (off x p q - off x a b) ^ 2 ≤ (|off x p q| + |off x a b|) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le (off x p q), le_abs_self (off x a b)])
      (by linarith [le_abs_self (off x p q), neg_abs_le (off x a b)])
  have h2 : k ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hz hk 2
  linarith

theorem angleAny : AngleAny := by
  intro x p q a b z hx hp ha hz
  obtain ⟨-, -, y1⟩ := hp.bounds hx
  obtain ⟨-, -, y2⟩ := ha.bounds hx
  refine dih_gt hx hp ha (by norm_num) (by norm_num) cos_any (k := 2) (by norm_num) hz ?_
  have := plane_any (hp.sqrt_bounds hx).1 (hp.sqrt_bounds hx).2 (ha.sqrt_bounds hx).1
    (ha.sqrt_bounds hx).2
  nlinarith [abs_nonneg (off x p q), abs_nonneg (off x a b)]

/-- Spokes at most `y`: bounds for the corner in terms of its distance from the middle plane. -/
theorem Corner.cap {x p q y : ℝ} (hx : Crit x) (h : Corner x p q) (hp : p ≤ y) (hq : q ≤ y) :
    |off x p q| ≤ (y ^ 2 - 4) / 4.927 ∧
      Real.sqrt (rad2 x p q) ^ 2 ≤ y ^ 2 - (1.23175 + |off x p q|) ^ 2 := by
  have x1 := hx.1
  have x0 : x ≠ 0 := by linarith
  have e1 := sq_left x0 p q
  have e2 := sq_right x0 p q
  have p2 := h.1
  have q2 := h.2.1
  have P : p ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) hp 2
  have Q : q ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) hq 2
  have P' : 4 ≤ p ^ 2 := by nlinarith
  have Q' : 4 ≤ q ^ 2 := by nlinarith
  constructor
  · rw [off, abs_div, abs_of_pos (show 0 < 2 * x by linarith)]
    exact div_le_div₀ (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
      (by linarith)
  · rw [Real.sq_sqrt h.2.2.1.le]
    have k : (1.23175 + |off x p q|) ^ 2 ≤ (x / 2 + |off x p q|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rcases abs_cases (off x p q) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at k ⊢ <;> linarith

theorem Corner.cap_short' {x p q : ℝ} (hx : Crit x) (h : Corner x p q) (hp : Short p)
    (hq : Short q) : |off x p q| ≤ 0.42 ∧
      Real.sqrt (rad2 x p q) ^ 2 ≤ 2.4635 ^ 2 - (1.23175 + |off x p q|) ^ 2 := by
  obtain ⟨h1, h2⟩ := h.cap hx hp.le hq.le
  exact ⟨h1.trans (by norm_num), h2⟩

theorem angleShort : AngleShort := by
  intro x p q a b z hx hp ha hz ⟨p1, q1, a1, b1⟩
  obtain ⟨y1, r1⟩ := hp.cap_short' hx p1 q1
  obtain ⟨y2, r2⟩ := ha.cap_short' hx a1 b1
  refine dih_gt hx hp ha (by norm_num) (by norm_num) cos_short (k := 2) (by norm_num) hz ?_
  have := plane_short (hp.sqrt_bounds hx).1 (hp.sqrt_bounds hx).2 (ha.sqrt_bounds hx).1
    (ha.sqrt_bounds hx).2 (abs_nonneg _) y1 (abs_nonneg _) y2 r1 r2
  linarith

theorem angleMixed : AngleMixed := by
  intro x p q a b z hx hp ha hz p1 q1 a1 b1
  obtain ⟨y1, r1⟩ := hp.cap_short' hx p1 q1
  obtain ⟨y2, r2⟩ := ha.cap hx a1 b1
  refine dih_gt hx hp ha (by norm_num) (by norm_num) cos_mixed (k := 2) (by norm_num) hz ?_
  have := plane_mixed (hp.sqrt_bounds hx).1 (hp.sqrt_bounds hx).2 (ha.sqrt_bounds hx).1
    (ha.sqrt_bounds hx).2 (abs_nonneg _) y1 (abs_nonneg _) (y2.trans (by norm_num)) r1 r2
  linarith

/-- In a sector `S` the angle is larger than one. -/
theorem one_lt_of_far {x p q a b z : ℝ} (hx : Crit x) (hp : Corner x p q) (ha : Corner x a b)
    (hs : ShortSpokes p q a b) (hz : 2.6508 ≤ z) : 1 < dih x p q a b z := by
  obtain ⟨p1, q1, a1, b1⟩ := hs
  obtain ⟨y1, -⟩ := hp.cap_short' hx p1 q1
  obtain ⟨y2, -⟩ := ha.cap_short' hx a1 b1
  refine dih_gt hx hp ha (by norm_num) (by norm_num) cos_S (by norm_num) hz ?_
  have := plane_S (hp.sqrt_bounds hx).1 (hp.sqrt_bounds hx).2 (ha.sqrt_bounds hx).1
    (ha.sqrt_bounds hx).2
  nlinarith [abs_nonneg (off x p q), abs_nonneg (off x a b)]

end KeplerHand.Vol
