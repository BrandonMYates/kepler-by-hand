module

public import KeplerHand.Contracts.Ch2B

/-! Chapter 2, Section 3, "The switch": table (6), by the steps of the text.
`ct_mean`, `ct_chord`: the contact dot at fixed `y` is least at `b = c` and at least `.5 + .71 y`.
`chord`: `(.907 - k y)⁻³` lies below its endpoint chord; it gives the rows LL (`k = .085`) and
HL (`k = .44/2.23`). `HH.deriv_gt`: `T' > 1`. `FL.q_bounds`, `FL.Tb`, `FL.Tc`: the displayed bounds
for the last row, so that the extreme values are at corners. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ch2A
open Ch2
open Lab

/-! ### The contact dot -/

theorem ct_mean {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (2 * (1 + (b + c) / 2) ^ 2 - 1) / (2 * (1 + (b + c) / 2) ^ 2) ≤ ct b c := by
  unfold ct contact
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (b - c)) (by nlinarith : 0 ≤ (2 + b + c) ^ 2 - 1)]

/-- the chord of the concave function `1 - 1/(2(1+y)²)` -/
theorem ct_chord {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    0.5 + 0.71 * ((b + c) / 2) ≤ ct b c := by
  refine le_trans ?_ (ct_mean b0 c0)
  set y := (b + c) / 2 with hy
  have y0 : 0 ≤ y := by rw [hy]; linarith
  have y1 : y ≤ 0.26 := by rw [hy]; linarith
  rw [le_div_iff₀ (by positivity)]
  have : 2 * (1 + y) ^ 2 - 1 - (0.5 + 0.71 * y) * (2 * (1 + y) ^ 2) =
      y * (0.58 - 1.84 * y - 1.42 * y ^ 2) := by ring
  have : 0 ≤ y * (0.58 - 1.84 * y - 1.42 * y ^ 2) := mul_nonneg y0 (by nlinarith)
  linarith

theorem cube_root_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← rpow_natCast, ← rpow_mul hx]; norm_num

theorem le_of_cube {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b :=
  le_of_pow_le_pow_left₀ (by norm_num) hb h

/-! ### The rows LL and HL -/

/-- the endpoint chord of `(.907 - k y)⁻³` -/
theorem chord {k y : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 0.2) (y0 : 0 ≤ y) (y1 : y ≤ 0.26) :
    (1 / (0.907 - k * y)) ^ 3 ≤
      (1 / 0.907) ^ 3 + y / 0.26 * ((1 / (0.907 - k * 0.26)) ^ 3 - (1 / 0.907) ^ 3) := by
  have q1 : 0 < 0.907 - k * 0.26 := by nlinarith
  have hx : (0.907 : ℝ) ∈ Ioi (0:ℝ) := by norm_num
  have hy : 0.907 - k * 0.26 ∈ Ioi (0:ℝ) := q1
  have ha : 0 ≤ 1 - y / 0.26 := by rw [sub_nonneg, div_le_one (by norm_num)]; exact y1
  have h := (convexOn_zpow (𝕜 := ℝ) (-3)).2 hx hy ha
    (div_nonneg y0 (by norm_num) : 0 ≤ y / 0.26) (by ring)
  have e : (1 - y / 0.26) • (0.907 : ℝ) + (y / 0.26) • (0.907 - k * 0.26) = 0.907 - k * y := by
    simp only [smul_eq_mul]; ring
  have z (x : ℝ) : x ^ (-3 : ℤ) = (1 / x) ^ 3 := by
    rw [zpow_neg, one_div, inv_pow]; norm_cast
  rw [e] at h
  simp only [z, smul_eq_mul] at h
  linarith

/-- `1 + T` between `.907⁻³` and `(.907 - k y)⁻³` for `λ = .907 K - s y`, `s ≤ k K` -/
theorem first_two {l m : Lab} {b c s k : ℝ} (y0 : 0 ≤ (b + c) / 2) (y1 : (b + c) / 2 ≤ 0.26)
    (s0 : 0 ≤ s) (hk : 0 ≤ k) (hk1 : k ≤ 0.2) (hK : 0 < W l b + W m c) (sk : s ≤ k * (W l b + W m c))
    (hl : lam l m b c = 0.907 * (W l b + W m c) - s * ((b + c) / 2)) :
    (1 / 0.907) ^ 3 ≤ TE l m b c + 1 ∧ TE l m b c + 1 ≤ (1 / 0.907) ^ 3 +
      (b + c) / 2 / 0.26 * ((1 / (0.907 - k * 0.26)) ^ 3 - (1 / 0.907) ^ 3) := by
  set y := (b + c) / 2
  set K := W l b + W m c with hKd
  have q : 0 < 0.907 - k * y := by nlinarith
  have lo : (0.907 - k * y) * K ≤ lam l m b c := by
    rw [hl]; have := mul_le_mul_of_nonneg_right sk y0; linarith
  have l0 : 0 < lam l m b c := lt_of_lt_of_le (by positivity) lo
  have e : TE l m b c + 1 = (K / lam l m b c) ^ 3 := by unfold TE; ring
  rw [e]
  constructor
  · refine pow_le_pow_left₀ (by norm_num) ?_ 3
    rw [div_le_div_iff₀ (by norm_num) l0, hl]; nlinarith
  · refine (pow_le_pow_left₀ (by positivity) ?_ 3).trans (chord hk hk1 y0 y1)
    rw [div_le_div_iff₀ l0 q]; linarith

theorem switch_LL {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    2 ≤ W L b + W L c ∧ 1.77 ≤ lam L L b c ∧ lam L L b c ≤ 2.251 ∧
    0.34 < TE L L b c ∧ TE L L b c < ct b c ∧
    TE L L b c < 0.451 ∧ TE L L b c - (b + c) / 2 < 0.341 - 0.58 * ((b + c) / 2) := by
  have ch := ct_chord b0 b1 c0 c1
  have K : W L b + W L c = 2 + 0.92 * ((b + c) / 2) := by simp only [W, wt, sl]; ring
  have La : lam L L b c = 0.907 * (W L b + W L c) - 0.17 * ((b + c) / 2) := rfl
  have y0 : 0 ≤ (b + c) / 2 := by linarith
  have y1 : (b + c) / 2 ≤ 0.26 := by linarith
  obtain ⟨h1, h2⟩ := first_two (k := 0.085) y0 y1 (by norm_num) (by norm_num) (by norm_num)
    (by rw [K]; positivity) (by rw [K]; linarith) La
  set y := (b + c) / 2
  have v : y / 0.26 * ((1 / (0.907 - 0.085 * 0.26)) ^ 3 - (1 / 0.907 : ℝ) ^ 3) ≤ 0.397 * y := by
    have : ((1 / (0.907 - 0.085 * 0.26)) ^ 3 - (1 / 0.907 : ℝ) ^ 3) / 0.26 ≤ 0.397 := by norm_num
    calc _ = ((1 / (0.907 - 0.085 * 0.26)) ^ 3 - (1 / 0.907 : ℝ) ^ 3) / 0.26 * y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this y0
  have w1 : (1 / 0.907 : ℝ) ^ 3 < 1.3403 := by norm_num
  have w2 : (1.34 : ℝ) < (1 / 0.907 : ℝ) ^ 3 := by norm_num
  refine ⟨by rw [K]; linarith, by rw [La, K]; linarith, by rw [La, K]; linarith, by linarith,
    by linarith, by linarith, by linarith⟩

theorem switch_HL {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    2 ≤ W H b + W L c ∧ 1.77 ≤ lam H L b c ∧ lam H L b c ≤ 2.251 ∧
    0.34 < TE H L b c ∧ TE H L b c < ct b c ∧
    TE H L b c < 0.60 ∧ TE H L b c - (b + c) / 2 < 0.341 := by
  have ch := ct_chord b0 b1 c0 c1
  have K : W H b + W L c = 2.23 + 0.04 * b + 0.46 * c := by simp only [W, wt, sl]; ring
  have La : lam H L b c = 0.907 * (W H b + W L c) - 0.44 * ((b + c) / 2) := rfl
  have y0 : 0 ≤ (b + c) / 2 := by linarith
  have y1 : (b + c) / 2 ≤ 0.26 := by linarith
  obtain ⟨h1, h2⟩ := first_two (k := 0.44 / 2.23) y0 y1 (by norm_num) (by norm_num) (by norm_num)
    (by rw [K]; positivity) (by rw [K]; linarith) La
  have la := La
  rw [K] at La
  set y := (b + c) / 2 with hy
  have v : y / 0.26 * ((1 / (0.907 - 0.44 / 2.23 * 0.26)) ^ 3 - (1 / 0.907 : ℝ) ^ 3) ≤
      0.99 * y := by
    have : ((1 / (0.907 - 0.44 / 2.23 * 0.26)) ^ 3 - (1 / 0.907 : ℝ) ^ 3) / 0.26 ≤ 0.99 := by
      norm_num
    calc _ = ((1 / (0.907 - 0.44 / 2.23 * 0.26)) ^ 3 - (1 / 0.907 : ℝ) ^ 3) / 0.26 * y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this y0
  have w1 : (1 / 0.907 : ℝ) ^ 3 < 1.3403 := by norm_num
  have w2 : (1.34 : ℝ) < (1 / 0.907 : ℝ) ^ 3 := by norm_num
  refine ⟨by rw [K]; linarith, by rw [La]; linarith, by rw [La]; linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-! ### The row HH -/

namespace HH
noncomputable def q (y : ℝ) : ℝ := (2.46 + 0.08 * y) / (2.212 + 0.18 * y)
noncomputable def T (y : ℝ) : ℝ := (1 + y) * q y ^ 3 - 1

theorem q_gt {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 0.26) : 1.098 < q y := by
  unfold q; rw [lt_div_iff₀ (by positivity)]; linarith

theorem hasDeriv {y : ℝ} (y0 : 0 ≤ y) : HasDerivAt T
    (q y ^ 3 * (1 - 3 * 0.26584 * (1 + y) / ((2.46 + 0.08 * y) * (2.212 + 0.18 * y)))) y := by
  have h := hasDerivAt_id y
  have dq : HasDerivAt q ((0.08 * (2.212 + 0.18 * y) - (2.46 + 0.08 * y) * 0.18) /
      (2.212 + 0.18 * y) ^ 2) y := by
    refine (((h.const_mul 0.08).const_add 2.46).div ((h.const_mul 0.18).const_add 2.212)
      (by simp only [id]; positivity)).congr_deriv ?_
    simp
  refine (((h.const_add 1).mul (dq.pow 3)).sub_const 1).congr_deriv ?_
  simp only [id, Pi.pow_apply]
  unfold q
  have : 0 < 2.46 + 0.08 * y := by positivity
  have : 0 < 2.212 + 0.18 * y := by positivity
  push_cast
  field_simp
  ring

theorem deriv_gt {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 0.26) :
    1 < q y ^ 3 * (1 - 3 * 0.26584 * (1 + y) / ((2.46 + 0.08 * y) * (2.212 + 0.18 * y))) := by
  have a : 1.32 < q y ^ 3 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ (q_gt y0 y1) (by norm_num) (by norm_num : 3 ≠ 0))
  have b : 3 * 0.26584 * (1 + y) / ((2.46 + 0.08 * y) * (2.212 + 0.18 * y)) ≤ 0.19 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

/-- both `T` and `T - y` increase -/
theorem mono : MonotoneOn (fun y => T y - y) (Icc 0 0.26) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun y hy => ((hasDeriv hy.1).sub (hasDerivAt_id y)).continuousAt.continuousWithinAt)
    (fun y hy => ((hasDeriv (interior_subset hy).1).sub (hasDerivAt_id y)).hasDerivWithinAt)
    (fun y hy => by linarith [deriv_gt (interior_subset hy).1 (interior_subset hy).2])
end HH

theorem cbrt_ge {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 0.26) :
    1 + 0.30 * y ≤ (1 + y) ^ (1 / 3 : ℝ) := by
  refine le_of_cube (by positivity) ?_
  rw [cube_root_cube (by linarith)]
  nlinarith [mul_nonneg y0 (sub_nonneg.2 y1), mul_nonneg (sq_nonneg y) (sub_nonneg.2 y1)]

theorem cbrt_le' {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 0.26) : (1 + y) ^ (1 / 3 : ℝ) ≤ 1.1 := by
  refine le_of_cube (by norm_num) ?_
  rw [cube_root_cube (by linarith)]; norm_num at *; linarith

theorem switch_HH {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    2 ≤ W H b + W H c ∧ 1.77 ≤ lam H H b c ∧ lam H H b c ≤ 2.251 ∧
    0.34 < TE H H b c ∧ TE H H b c < ct b c ∧
    TE H H b c < 0.67 ∧ TE H H b c - (b + c) / 2 < 0.410 := by
  have ch := ct_chord b0 b1 c0 c1
  have K : W H b + W H c = 2.46 + 0.08 * ((b + c) / 2) := by simp only [W, wt, sl]; ring
  have La : lam H H b c =
    (2.212 + 0.18 * ((b + c) / 2)) / (1 + (b + c) / 2) ^ (1 / 3 : ℝ) := rfl
  have y0 : 0 ≤ (b + c) / 2 := by linarith
  have y1 : (b + c) / 2 ≤ 0.26 := by linarith
  set y := (b + c) / 2
  have P0 : 0 < 1 + y := by linarith
  have r0 : 0 < (1 + y) ^ (1 / 3 : ℝ) := by positivity
  have T : TE H H b c = HH.T y := by
    rw [TE, K, La, HH.T, HH.q, div_div_eq_mul_div, mul_div_right_comm, mul_pow,
      cube_root_cube P0.le]; ring
  have m1 := HH.mono ⟨le_rfl, by norm_num⟩ ⟨y0, y1⟩ y0
  have m2 := HH.mono ⟨y0, y1⟩ ⟨by norm_num, le_rfl⟩ y1
  have v0 : 0.375 < HH.T 0 := by norm_num [HH.T, HH.q]
  have v1 : HH.T 0.26 < 0.66999 := by norm_num [HH.T, HH.q]
  simp only at m1 m2
  rw [T]
  refine ⟨by rw [K]; linarith, ?_, ?_, by linarith, by linarith, by linarith, by linarith⟩
  · rw [La, le_div_iff₀ r0]; nlinarith [cbrt_le' y0 y1]
  · rw [La, div_le_iff₀ r0]; nlinarith [cbrt_ge y0 y1]

/-! ### The row FL -/

namespace FL
noncomputable def B (b c : ℝ) : ℝ := 2.218 + 0.14 * b + 0.36 * c
noncomputable def K (c : ℝ) : ℝ := 2.46 + 0.46 * c
noncomputable def q (b c : ℝ) : ℝ := K c / B b c
noncomputable def T (b c : ℝ) : ℝ := (1 + (b + c) / 2) * q b c ^ 3 - 1

variable {b c : ℝ}
theorem B_pos (b0 : 0 ≤ b) (c0 : 0 ≤ c) : 0 < B b c := by unfold B; positivity
theorem K_pos (c0 : 0 ≤ c) : 0 < K c := by unfold K; positivity

/-- by the corners -/
theorem q_bounds (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    1.09 < q b c ∧ q b c < 1.117 := by
  have := B_pos b0 c0
  unfold q
  rw [lt_div_iff₀ this, div_lt_iff₀ this]; unfold B K
  constructor <;> linarith

theorem q3_bounds (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    1.295 < q b c ^ 3 ∧ q b c ^ 3 < 1.394 := by
  obtain ⟨h1, h2⟩ := q_bounds b0 b1 c0 c1
  exact ⟨lt_trans (by norm_num) (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 3 ≠ 0)),
    lt_trans (pow_lt_pow_left₀ h2 (by linarith) (by norm_num : 3 ≠ 0)) (by norm_num)⟩

theorem deriv_b (b0 : 0 ≤ b) (c0 : 0 ≤ c) : HasDerivAt (fun b => T b c)
    (q b c ^ 3 * (0.5 - 0.42 * (1 + (b + c) / 2) / B b c)) b := by
  have h := hasDerivAt_id b
  have B0 := B_pos b0 c0
  have dB : HasDerivAt (fun b => B b c) 0.14 b := by
    refine (((h.const_mul 0.14).const_add 2.218).add_const (0.36 * c)).congr_deriv ?_
    simp
  have dq := ((hasDerivAt_const b (K c)).div dB B0.ne').pow 3
  refine (((((h.add_const c).div_const 2).const_add 1).mul dq).sub_const 1).congr_deriv ?_
  simp only [id, Pi.pow_apply, Pi.div_apply]
  unfold q
  push_cast
  field_simp
  ring

theorem deriv_c (b0 : 0 ≤ b) (c0 : 0 ≤ c) : HasDerivAt (fun c => T b c)
    (q b c ^ 3 * (0.5 + 3 * (1 + (b + c) / 2) * (0.46 / K c - 0.36 / B b c))) c := by
  have h := hasDerivAt_id c
  have B0 := B_pos b0 c0
  have K0 := K_pos c0
  have dB : HasDerivAt (fun c => B b c) 0.36 c := by
    refine ((h.const_mul 0.36).const_add (2.218 + 0.14 * b)).congr_deriv ?_
    simp
  have dK : HasDerivAt K 0.46 c := by
    refine ((h.const_mul 0.46).const_add 2.46).congr_deriv ?_
    simp
  have dq := (dK.div dB B0.ne').pow 3
  refine (((((h.const_add b).div_const 2).const_add 1).mul dq).sub_const 1).congr_deriv ?_
  simp only [id, Pi.pow_apply, Pi.div_apply]
  unfold q
  push_cast
  field_simp
  ring

/-- `.33 < T_b < .5` -/
theorem Tb (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    0.33 < q b c ^ 3 * (0.5 - 0.42 * (1 + (b + c) / 2) / B b c) ∧
    q b c ^ 3 * (0.5 - 0.42 * (1 + (b + c) / 2) / B b c) < 0.5 := by
  have B0 := B_pos b0 c0
  obtain ⟨h1, h2⟩ := q3_bounds b0 b1 c0 c1
  have l : 0.42 * (1 + (b + c) / 2) / B b c ≤ 0.2255 := by
    rw [div_le_iff₀ B0]; unfold B; linarith
  have u : 0.189 ≤ 0.42 * (1 + (b + c) / 2) / B b c := by
    rw [le_div_iff₀ B0]; unfold B; linarith
  constructor <;> nlinarith

/-- `T_c > .5` -/
theorem Tc (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    0.5 < q b c ^ 3 * (0.5 + 3 * (1 + (b + c) / 2) * (0.46 / K c - 0.36 / B b c)) := by
  have B0 := B_pos b0 c0
  have K0 := K_pos c0
  obtain ⟨h1, h2⟩ := q3_bounds b0 b1 c0 c1
  have : 0 ≤ 0.46 / K c - 0.36 / B b c := by
    rw [sub_nonneg, div_le_div_iff₀ B0 K0]; unfold B K; linarith
  have : 0 ≤ 3 * (1 + (b + c) / 2) * (0.46 / K c - 0.36 / B b c) := by positivity
  nlinarith

theorem mono_b (c0 : 0 ≤ c) (c1 : c ≤ 0.26) : MonotoneOn (fun b => T b c) (Icc 0 0.26) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun _ hb => (deriv_b hb.1 c0).continuousAt.continuousWithinAt)
    (fun _ hb => (deriv_b (interior_subset hb).1 c0).hasDerivWithinAt)
    (fun _ hb => by linarith [(Tb (interior_subset hb).1 (interior_subset hb).2 c0 c1).1])

theorem anti_b (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    AntitoneOn (fun b => T b c - (b + c) / 2) (Icc 0 0.26) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun b hb => ((deriv_b hb.1 c0).sub (((hasDerivAt_id b).add_const c).div_const 2)
      ).continuousAt.continuousWithinAt)
    (fun b hb => ((deriv_b (interior_subset hb).1 c0).sub
      (((hasDerivAt_id b).add_const c).div_const 2)).hasDerivWithinAt)
    (fun _ hb => by linarith [(Tb (interior_subset hb).1 (interior_subset hb).2 c0 c1).2])

theorem mono_c (b0 : 0 ≤ b) (b1 : b ≤ 0.26) :
    MonotoneOn (fun c => T b c - (b + c) / 2) (Icc 0 0.26) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun c hc => ((deriv_c b0 hc.1).sub (((hasDerivAt_id c).const_add b).div_const 2)
      ).continuousAt.continuousWithinAt)
    (fun c hc => ((deriv_c b0 (interior_subset hc).1).sub
      (((hasDerivAt_id c).const_add b).div_const 2)).hasDerivWithinAt)
    (fun _ hc => by linarith [Tc b0 b1 (interior_subset hc).1 (interior_subset hc).2])

/-- slopes of the contact dot: `≤ .5` in either lift, `≤ 1/(2·1.26³) < .26` in `b` at `c = .26` -/
theorem ct_step_c (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    ct b 0.26 - ct b c ≤ 0.5 * (0.26 - c) := by
  have d1 : 0 < 2 * (1 + b) * (1 + c) := by positivity
  have e : ct b 0.26 - ct b c = (0.26 - c) * (1 - ((1 + b) ^ 2 - 1) / ((1 + c) * 1.26)) /
      (2 * (1 + b)) := by unfold ct contact; field_simp; ring
  rw [e, mul_div_assoc, mul_comm (0.5 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [div_le_iff₀ (by positivity)]
  have : 0 ≤ ((1 + b) ^ 2 - 1) / ((1 + c) * 1.26) := div_nonneg (by nlinarith) (by positivity)
  linarith

theorem ct_step_b (b0 : 0 ≤ b) (b1 : b ≤ 0.26) :
    ct 0.26 0.26 - ct b 0.26 ≤ 0.26 * (0.26 - b) := by
  have e : ct 0.26 0.26 - ct b 0.26 = (0.26 - b) * (1 - (1.26 ^ 2 - 1) / ((1 + b) * 1.26)) /
      (2 * 1.26) := by unfold ct contact; field_simp; ring
  rw [e, mul_div_assoc, mul_comm (0.26 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have : 0.37 ≤ (1.26 ^ 2 - 1) / ((1 + b) * 1.26) := by
    rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
  rw [div_le_iff₀ (by norm_num)]; norm_num at *; linarith

/-- the contact dot minus `T` is least at `(.26, .26)` -/
theorem lt_ct (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) : T b c < ct b c := by
  have h1 := mono_c b0 b1 ⟨c0, c1⟩ ⟨by norm_num, le_rfl⟩ c1
  have h2 := ct_step_c b0 b1 c0 c1
  have h3 : MonotoneOn (fun b => T b 0.26 - 0.33 * b) (Icc 0 0.26) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun b hb => ((deriv_b hb.1 (by norm_num)).sub ((hasDerivAt_id b).const_mul 0.33)
        ).continuousAt.continuousWithinAt)
      (fun b hb => ((deriv_b (interior_subset hb).1 (by norm_num)).sub
        ((hasDerivAt_id b).const_mul 0.33)).hasDerivWithinAt)
      (fun _ hb => by
        linarith [(Tb (interior_subset hb).1 (interior_subset hb).2 (c := 0.26) (by norm_num)
          le_rfl).1])
  have h4 := h3 ⟨b0, b1⟩ ⟨by norm_num, le_rfl⟩ b1
  have h5 := ct_step_b b0 b1
  have h6 : T 0.26 0.26 < 0.671 := by norm_num [T, q, K, B]
  have h7 : 0.685 < ct 0.26 0.26 := by norm_num [ct, contact]
  simp only at h1 h4
  linarith
end FL

theorem switch_FL {b c : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    2 ≤ W F b + W L c ∧ 1.77 ≤ lam F L b c ∧ lam F L b c ≤ 2.251 ∧
    0.34 < TE F L b c ∧ TE F L b c < ct b c ∧
    TE F L b c < 0.671 ∧ TE F L b c - (b + c) / 2 < 0.441 := by
  have K : W F b + W L c = FL.K c := by simp only [W, wt, sl, FL.K]; ring
  have La : lam F L b c = FL.B b c / (1 + (b + c) / 2) ^ (1 / 3 : ℝ) := rfl
  have y0 : 0 ≤ (b + c) / 2 := by linarith
  have y1 : (b + c) / 2 ≤ 0.26 := by linarith
  have P0 : 0 < 1 + (b + c) / 2 := by linarith
  have r0 : 0 < (1 + (b + c) / 2) ^ (1 / 3 : ℝ) := by positivity
  have T : TE F L b c = FL.T b c := by
    rw [TE, K, La, FL.T, FL.q, div_div_eq_mul_div, mul_div_right_comm, mul_pow,
      cube_root_cube P0.le]; ring
  have lt := FL.lt_ct b0 b1 c0 c1
  have z : (0:ℝ) ∈ Icc (0:ℝ) 0.26 := ⟨le_rfl, by norm_num⟩
  have e : (0.26:ℝ) ∈ Icc (0:ℝ) 0.26 := ⟨by norm_num, le_rfl⟩
  -- the largest value of `T - y` is at `(0, .26)`, of `T` at `(.26, .26)`, the least at `(0, 0)`
  have a1 := FL.anti_b c0 c1 z ⟨b0, b1⟩ b0
  have a2 := FL.mono_c le_rfl (by norm_num) ⟨c0, c1⟩ e c1
  have b2 := FL.mono_b c0 c1 ⟨b0, b1⟩ e b1
  have b3 := FL.mono_c (b := 0.26) (by norm_num) le_rfl ⟨c0, c1⟩ e c1
  have d1 := FL.mono_b c0 c1 z ⟨b0, b1⟩ b0
  have d2 := FL.mono_c le_rfl (by norm_num) z ⟨c0, c1⟩ c0
  have v1 : FL.T 0 0.26 < 0.5709 := by norm_num [FL.T, FL.q, FL.K, FL.B]
  have v2 : FL.T 0.26 0.26 < 0.671 := by norm_num [FL.T, FL.q, FL.K, FL.B]
  have v3 : 0.36 < FL.T 0 0 := by norm_num [FL.T, FL.q, FL.K, FL.B]
  simp only at a1 a2 b2 b3 d1 d2
  rw [T]
  refine ⟨by rw [K, FL.K]; linarith, ?_, ?_, by linarith, lt, by linarith, by linarith⟩
  · rw [La, le_div_iff₀ r0, FL.B]; nlinarith [cbrt_le' y0 y1]
  · rw [La, div_le_iff₀ r0, FL.B]; nlinarith [cbrt_ge y0 y1]

theorem _root_.KeplerHand.Ch2.switchBounds : SwitchBounds := by
  intro l m b c h b0 b1 c0 c1
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := switch_LL b0 b1 c0 c1
    exact ⟨h1, h2, h3, h4, h5, fun _ _ => ⟨h6, h7⟩, by simp, by simp, by simp⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := switch_HL b0 b1 c0 c1
    exact ⟨h1, h2, h3, h4, h5, by simp, fun _ _ => ⟨h6, h7⟩, by simp, by simp⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := switch_HH b0 b1 c0 c1
    exact ⟨h1, h2, h3, h4, h5, by simp, by simp, fun _ _ => ⟨h6, h7⟩, by simp⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := switch_FL b0 b1 c0 c1
    exact ⟨h1, h2, h3, h4, h5, by simp, by simp, by simp, fun _ _ => ⟨h6, h7⟩⟩

end KeplerHand.Ch2A
