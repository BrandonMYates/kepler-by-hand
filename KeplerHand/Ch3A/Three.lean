module

public import KeplerHand.Contracts.Ch3A
public import KeplerHand.Contracts.Ch2Angles
public import KeplerHand.Ch2Switch
public import KeplerHand.Ch2C.Beyond
public import KeplerHand.Numerics
public import KeplerHand.Ch3A.Easy

/-! `Supported.tex`, "The easy cases": (S1) for `LHH` and `HHH` when all three sides are contacts.

* The switch for `HH`. `Thh` is the paper's `T = (K/2.66)⁴ - 1` as a function of `y = (b+c)/2`;
  `hh_switch` is the displayed chain `.452 < T ≤ .4522 + 1.072y < .592`, `T < .5 + y - 1.5y²`, and
  `hh_contact` its last step `.5 + y - 1.5y² ≤ c(1+b,1+c)`. `CHH_contact`, `CHL_contact`: all `C`
  vanish, the second by the switch bounds (6) of Chapter 2.
* `cos_adj_antitone`, `ang_gt_one`: `cos αᵢ ≤ (.63-.25)/.75` by monotonicity in the adjacent dots,
  so all angles exceed one.
* `sum_delta_ge`: `∑ δᵢ ≥ -.493 ∑ uᵢ`, from (7) of Chapter 2.
* `three_cos_ge`: the display for `cos αᵢ`. `maxAng u` is the maximal angle; `maxAng_attained`: it
  occurs when both other lifts vanish. `hasDerivAt_maxAng`: its derivative is `(1+u) m(u)`.
* `m_series`, `m_le`: Section 4 of Chapter 2, "One angle at a time": the power series of `m` in
  `2u+u²` has positive coefficients, hence `m(u) ≤ ρ + .88u` from the endpoint `.26`.
* `deriv_le`, `three_ang_le`: `(1+u) m(u) ≤ (1+u)(ρ+.88u) ≤ ρ+1.6u`, and `δᵢ ≤ ρuᵢ + .8uᵢ²`.
* `quad_max`, `const_L`, `const_H`, `three_aux`: the final comparison with the printed constants.
* `threeContacts`: the conclusion. -/

@[expose] public section

open Real Set
namespace KeplerHand

theorem sqrt2_bounds : 1.41421 < √2 ∧ √2 < 1.41422 :=
  ⟨by linarith [sqrt_two_gt], by linarith [sqrt_two_lt]⟩

/-! ### The switch on an `HH` edge -/

/-- `T = (K/2.66)⁴ - 1` with `K = 2.92 + .26(b+c)`, `y = (b+c)/2`. -/
noncomputable def Thh (y : ℝ) : ℝ := ((2.92 + 0.52 * y) / 2.66) ^ 4 - 1

/-- the chord bound on `T`, by convexity -/
theorem Thh_chord {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 0.13) : Thh y ≤ 0.4522 + 1.072 * y := by
  have hc : ConvexOn ℝ (Icc 0 0.13) Thh := by
    have := ((convexOn_pow (𝕜 := ℝ) 4).comp_affineMap
      (AffineMap.lineMap (2.92 / 2.66 : ℝ) ((2.92 + 0.52) / 2.66))).add_const (-1)
    refine (this.subset (s := Icc 0 0.13) ?_ (convex_Icc _ _)).congr ?_
    · intro x hx
      simp only [mem_preimage, AffineMap.lineMap_apply, mem_Ici, vsub_eq_sub, vadd_eq_add,
        smul_eq_mul]
      have := hx.1
      norm_num; positivity
    · intro x _
      simp only [Thh, Pi.add_apply, Function.comp_apply, AffineMap.lineMap_apply, vsub_eq_sub,
        vadd_eq_add, smul_eq_mul]
      ring
  have h := hc.2 (show (0 : ℝ) ∈ Icc 0 0.13 by norm_num) (show (0.13 : ℝ) ∈ Icc 0 0.13 by norm_num)
    (show 0 ≤ 1 - y / 0.13 by rw [sub_nonneg, div_le_one (by norm_num)]; exact h1)
    (show 0 ≤ y / 0.13 by positivity) (by ring)
  have e : (1 - y / 0.13) • (0 : ℝ) + (y / 0.13) • (0.13 : ℝ) = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  have t0 : Thh 0 ≤ 0.4522 := by unfold Thh; norm_num
  have t1 : Thh 0.13 ≤ 0.4522 + 1.072 * 0.13 := by unfold Thh; norm_num
  simp only [smul_eq_mul] at h
  have w0 : 0 ≤ 1 - y / 0.13 := by rw [sub_nonneg, div_le_one (by norm_num)]; exact h1
  have w1 : 0 ≤ y / 0.13 := by positivity
  have := mul_le_mul_of_nonneg_left t0 w0
  have := mul_le_mul_of_nonneg_left t1 w1
  have e2 : y / 0.13 * (0.4522 + 1.072 * 0.13) = y / 0.13 * 0.4522 + 1.072 * y := by
    field_simp
  linarith

theorem hh_switch {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 0.13) :
    0.452 < Thh y ∧ Thh y ≤ 0.4522 + 1.072 * y ∧ 0.4522 + 1.072 * y < 0.592 ∧
      Thh y < 0.5 + y - 1.5 * y ^ 2 := by
  have h := Thh_chord h0 h1
  refine ⟨?_, h, by linarith, by nlinarith⟩
  have : Thh 0 ≤ Thh y := by
    unfold Thh
    have : (2.92 + 0.52 * 0) / 2.66 ≤ (2.92 + 0.52 * y) / 2.66 := by gcongr
    linarith [pow_le_pow_left₀ (by norm_num) this 4]
  have t0 : 0.452 < Thh 0 := by unfold Thh; norm_num
  linarith

theorem hh_contact (hB : ContactBounds) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    0.5 + (b + c) / 2 - 1.5 * ((b + c) / 2) ^ 2 ≤ contact (1 + b) (1 + c) := by
  have h1 := (hB b c hb (by linarith) hc (by linarith)).1
  nlinarith [sq_nonneg (b - c)]

/-- no `C` on an `HH` contact -/
theorem CHH_contact (hB : ContactBounds) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b + c ≤ 0.26) :
    Supported.Cf .H .H b c (contact (1 + b) (1 + c)) = 0 := by
  have h1 := hh_contact hB hb hc h
  have h2 := (hh_switch (y := (b + c) / 2) (by positivity) (by linarith)).2.2.2
  simp only [Supported.Cf]
  apply max_eq_right
  have k : (2.92 + 0.26 * (b + c)) / 2.66 ≤ (1 + contact (1 + b) (1 + c)) ^ (1 / 4 : ℝ) := by
    have e : ((2.92 + 0.26 * (b + c)) / 2.66) =
        (((2.92 + 0.26 * (b + c)) / 2.66) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [e]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have : ((2.92 + 0.26 * (b + c)) / 2.66) ^ 4 = 1 + Thh ((b + c) / 2) := by unfold Thh; ring
    linarith
  rw [div_le_iff₀ (by norm_num)] at k
  linarith

/-- no `C` on an `HL` contact, by table (6) of Chapter 2 -/
theorem CHL_contact {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    Supported.CHL b c (contact (1 + b) (1 + c)) = 0 := by
  have := Ch2C.Cedge_contact Ch2.switchBounds (l := .F) (m := .L) (by simp) hb (by linarith) hc
    (by linarith)
  rw [← this]
  simp only [Supported.CHL, Ch2.Cedge, Ch2.lam, Ch2.W, Ch2.wt, Ch2.sl, Supported.lamHL, Ch2.ct]
  congr 1; ring_nf

/-! ### All angles exceed one -/

/-- the cosine of an angle decreases in an adjacent dot -/
theorem cos_adj_antitone {t z : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 0.63) (hz : 0.5 ≤ z) :
    AntitoneOn (fun y => (t - y * z) / √(1 - y ^ 2)) (Icc 0.5 0.63) := by
  have hd : ∀ y ∈ Icc (0.5 : ℝ) 0.63, HasDerivAt (fun y => (t - y * z) / √(1 - y ^ 2))
      ((t * y - z) / ((1 - y ^ 2) * √(1 - y ^ 2))) y := by
    intro y hy
    have p : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have s0 := Real.sqrt_pos.2 p
    have ss := Real.sq_sqrt p.le
    have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
      simpa using ((hasDerivAt_pow 2 y).const_sub 1)
    have h2 : HasDerivAt (fun y : ℝ => t - y * z) (-z) y := by
      simpa using ((hasDerivAt_id y).mul_const z).const_sub t
    refine (h2.div (h1.sqrt p.ne') s0.ne').congr_deriv ?_
    rw [ss]
    field_simp
    rw [ss]; ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hd y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have p : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    rw [(hd y ⟨hy.1.le, hy.2.le⟩).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.1, hy.2]) (by positivity)

/-- `cos αᵢ ≤ (.63-.25)/.75` for dots between `.5` and `.63` -/
theorem cos_box {t y z : ℝ} (ht0 : 0.5 ≤ t) (ht : t ≤ 0.63) (hy : 0.5 ≤ y) (hy' : y ≤ 0.63)
    (hz : 0.5 ≤ z) (hz' : z ≤ 0.63) :
    (t - y * z) / (√(1 - y ^ 2) * √(1 - z ^ 2)) ≤ (0.63 - 0.25) / 0.75 := by
  have m1 := cos_adj_antitone (t := t) (z := z) (by linarith) ht hz
    (a := 0.5) (by norm_num) (b := y) ⟨hy, hy'⟩ hy
  have m2 := cos_adj_antitone (t := t) (z := 0.5) (by linarith) ht le_rfl
    (a := 0.5) (by norm_num) (b := z) ⟨hz, hz'⟩ hz
  simp only at m1 m2
  have q : √(1 - (0.5 : ℝ) ^ 2) * √(1 - (0.5 : ℝ) ^ 2) = 0.75 := by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have q0 : 0 < √(1 - (0.5 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  calc (t - y * z) / (√(1 - y ^ 2) * √(1 - z ^ 2))
      = (t - y * z) / √(1 - y ^ 2) / √(1 - z ^ 2) := by rw [div_div]
    _ ≤ (t - 0.5 * z) / √(1 - 0.5 ^ 2) / √(1 - z ^ 2) :=
        div_le_div_of_nonneg_right m1 (Real.sqrt_nonneg _)
    _ = (t - z * 0.5) / √(1 - z ^ 2) / √(1 - 0.5 ^ 2) := by rw [div_right_comm, mul_comm z]
    _ ≤ (t - 0.5 * 0.5) / √(1 - 0.5 ^ 2) / √(1 - 0.5 ^ 2) :=
        div_le_div_of_nonneg_right m2 q0.le
    _ = (t - 0.25) / 0.75 := by rw [div_div, q]; norm_num
    _ ≤ _ := by gcongr

theorem ang_gt_one {t y z : ℝ} (ht0 : 0.5 ≤ t) (ht : t ≤ 0.63) (hy : 0.5 ≤ y) (hy' : y ≤ 0.63)
    (hz : 0.5 ≤ z) (hz' : z ≤ 0.63) : 1 < ang t y z := by
  have hc : (0.63 - 0.25) / 0.75 < cos 1 := by num_bound
  have h := (cos_box ht0 ht hy hy' hz hz').trans_lt hc
  unfold ang
  have h0 : -1 ≤ (t - y * z) / (√(1 - y ^ 2) * √(1 - z ^ 2)) :=
    le_trans (by norm_num) (div_nonneg (by nlinarith) (by positivity))
  have := Real.arccos_lt_arccos h0 h (Real.cos_le_one 1)
  rwa [Real.arccos_cos (by norm_num) (by linarith [pi_gt_three])] at this

/-! ### The sum of the angles -/

/-- `∑ δᵢ ≥ -.493 ∑ uᵢ` at three contacts, from (7) of Chapter 2 -/
theorem sum_delta_ge (h7 : Ch2.AngleSum7) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 0.26) :
    -0.493 * (a + b + c) ≤ ang (Ch2.ct b c) (Ch2.ct c a) (Ch2.ct a b)
      + ang (Ch2.ct c a) (Ch2.ct a b) (Ch2.ct b c)
      + ang (Ch2.ct a b) (Ch2.ct b c) (Ch2.ct c a) - 3 * Astar := by
  have s7 := h7 a b c ⟨ha, by linarith, hb, by linarith, hc, by linarith, by linarith⟩
  have s2 := sqrt2_bounds.2
  have : 0 ≤ (a + b + c) * (0.26 - (a + b + c)) := mul_nonneg (by positivity) (by linarith)
  have : 0 ≤ (a + b + c) * (1.41422 - √2) := mul_nonneg (by positivity) (by linarith)
  nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]

/-! ### The maximal angle at a given lift -/

/-- The lower bound for `cos αᵢ` from the components `A_j, A_k` of the unit contact vectors in the
outward radial direction; they lie in `(0, xᵢ/2]` and the vectors have dot `.5`. -/
theorem three_cos_ge {x y z : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 1.26) (hy : 1 ≤ y) (hy' : y ≤ 1.26)
    (hz : 1 ≤ z) (hz' : z ≤ 1.26) :
    (0.5 - x ^ 2 / 4) / (1 - x ^ 2 / 4) ≤
      (contact y z - contact z x * contact x y) /
        (√(1 - contact z x ^ 2) * √(1 - contact x y ^ 2)) := by
  set A := (x ^ 2 + 1 - y ^ 2) / (2 * x) with hA
  set B := (x ^ 2 + 1 - z ^ 2) / (2 * x) with hB
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have z0 : 0 < z := by linarith
  have A0 : 0 < A := div_pos (by nlinarith) (by linarith)
  have B0 : 0 < B := div_pos (by nlinarith) (by linarith)
  have A1 : A ≤ x / 2 := by
    rw [hA, div_le_iff₀ (by linarith)]; nlinarith
  have B1 : B ≤ x / 2 := by
    rw [hB, div_le_iff₀ (by linarith)]; nlinarith
  have eN : contact y z - contact z x * contact x y = (0.5 - A * B) / (y * z) := by
    rw [hA, hB]; unfold contact; field_simp; ring
  have eY : 1 - contact z x ^ 2 = (1 - B ^ 2) / z ^ 2 := by
    rw [hB]; unfold contact; field_simp; ring
  have eZ : 1 - contact x y ^ 2 = (1 - A ^ 2) / y ^ 2 := by
    rw [hA]; unfold contact; field_simp; ring
  have A2 : A ^ 2 < 1 := by nlinarith
  have B2 : B ^ 2 < 1 := by nlinarith
  have m1 : A * B ≤ x ^ 2 / 4 := by nlinarith
  have m2 : x ^ 2 / 4 ≤ 0.397 := by nlinarith
  rw [eN, eY, eZ, Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq z0.le, Real.sqrt_sq y0.le]
  have e : (0.5 - A * B) / (y * z) / (√(1 - B ^ 2) / z * (√(1 - A ^ 2) / y))
      = (0.5 - A * B) / (√(1 - B ^ 2) * √(1 - A ^ 2)) := by
    have := Real.sqrt_pos.2 (sub_pos.2 A2)
    have := Real.sqrt_pos.2 (sub_pos.2 B2)
    field_simp
  rw [e]
  have p1 := Real.sqrt_pos.2 (sub_pos.2 A2)
  have p2 := Real.sqrt_pos.2 (sub_pos.2 B2)
  have h1 : √(1 - B ^ 2) * √(1 - A ^ 2) ≤ 1 - A * B := by
    rw [← Real.sqrt_mul (by linarith)]
    apply Real.sqrt_le_iff.2
    constructor <;> nlinarith [sq_nonneg (A - B)]
  calc (0.5 - x ^ 2 / 4) / (1 - x ^ 2 / 4) ≤ (0.5 - A * B) / (1 - A * B) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity) h1

/-- the angle with cosine `(.5 - x²/4)/(1 - x²/4)`, `x = 1+u` -/
noncomputable def maxAng (u : ℝ) : ℝ :=
  arccos ((0.5 - (1 + u) ^ 2 / 4) / (1 - (1 + u) ^ 2 / 4))

theorem ang_le_maxAng {u v w : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.26) (hv : 0 ≤ v) (hv' : v ≤ 0.26)
    (hw : 0 ≤ w) (hw' : w ≤ 0.26) :
    ang (contact (1 + v) (1 + w)) (contact (1 + w) (1 + u)) (contact (1 + u) (1 + v)) ≤
      maxAng u :=
  Real.arccos_le_arccos (three_cos_ge (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith))

/-- the maximal angle is attained when both other lifts vanish -/
theorem maxAng_attained {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.26) :
    ang (contact (1 + 0) (1 + 0)) (contact (1 + 0) (1 + u)) (contact (1 + u) (1 + 0)) =
      maxAng u := by
  have e1 : contact (1 + 0) (1 + 0) = 0.5 := by unfold contact; norm_num
  have e2 : contact (1 + 0) (1 + u) = (1 + u) / 2 := by unfold contact; field_simp; ring
  have e3 : contact (1 + u) (1 + 0) = (1 + u) / 2 := by unfold contact; field_simp; ring
  have p : 0 ≤ 1 - ((1 + u) / 2) ^ 2 := by nlinarith
  unfold ang maxAng
  rw [e1, e2, e3, Real.mul_self_sqrt p]
  congr 2 <;> ring

theorem maxAng_zero : maxAng 0 = Astar := by unfold maxAng Astar; norm_num

/-- `m(u) = 2/((4-x²)√(3-x²))`, `x = 1+u` -/
noncomputable def mfun (u : ℝ) : ℝ := 2 / ((4 - (1 + u) ^ 2) * √(3 - (1 + u) ^ 2))

theorem hasDerivAt_maxAng {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.26) :
    HasDerivAt maxAng ((1 + u) * mfun u) u := by
  have p4 : 0 < 4 - (1 + u) ^ 2 := by nlinarith
  have p3 : 0 < 3 - (1 + u) ^ 2 := by nlinarith
  have s3 := Real.sqrt_pos.2 p3
  have ss := Real.sq_sqrt p3.le
  have hf : HasDerivAt (fun u : ℝ => (0.5 - (1 + u) ^ 2 / 4) / (1 - (1 + u) ^ 2 / 4))
      (-(4 * (1 + u)) / (4 - (1 + u) ^ 2) ^ 2) u := by
    have h0 : HasDerivAt (fun u : ℝ => (1 + u) ^ 2 / 4) ((1 + u) / 2) u := by
      refine ((((hasDerivAt_id u).const_add 1).pow 2).div_const 4).congr_deriv ?_
      simp; ring
    refine ((h0.const_sub 0.5).div (h0.const_sub 1) (by linarith)).congr_deriv ?_
    have : 1 - (1 + u) ^ 2 / 4 ≠ 0 := by linarith
    field_simp
    ring
  have e : (0.5 - (1 + u) ^ 2 / 4) / (1 - (1 + u) ^ 2 / 4) = 1 - 2 / (4 - (1 + u) ^ 2) := by
    have : 1 - (1 + u) ^ 2 / 4 ≠ 0 := by linarith
    field_simp; ring
  have r1 : 2 / (4 - (1 + u) ^ 2) < 2 := by rw [div_lt_iff₀ p4]; linarith
  have r0 : 0 < 2 / (4 - (1 + u) ^ 2) := by positivity
  have hs : √(1 - ((0.5 - (1 + u) ^ 2 / 4) / (1 - (1 + u) ^ 2 / 4)) ^ 2) =
      2 * √(3 - (1 + u) ^ 2) / (4 - (1 + u) ^ 2) := by
    rw [e, show 1 - (1 - 2 / (4 - (1 + u) ^ 2)) ^ 2 =
      (2 * √(3 - (1 + u) ^ 2) / (4 - (1 + u) ^ 2)) ^ 2 by
        rw [div_pow, mul_pow, ss]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have ha := (Real.hasDerivAt_arccos (x := (0.5 - (1 + u) ^ 2 / 4) / (1 - (1 + u) ^ 2 / 4))
    (by rw [e]; linarith) (by rw [e]; linarith)).comp u hf
  refine ha.congr_deriv ?_
  rw [hs]
  unfold mfun
  field_simp
  ring

/-! ### The power series of `m` -/

theorem choose_half_nonneg (n : ℕ) : 0 ≤ Ring.choose ((1 / 2 : ℝ) + n - 1) n := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose ((1 / 2 : ℝ) + n - 1) n
  rw [← Polynomial.aeval_eq_smeval, nsmul_eq_mul, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    descPochhammer_map] at h
  have h2 : 0 ≤ (descPochhammer ℝ n).eval ((1 / 2 : ℝ) + n - 1) :=
    descPochhammer_nonneg (by linarith)
  rw [h] at h2
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

/-- as a power series in `e = 2u+u²`, `m` has nonnegative coefficients and constant term `ρ` -/
theorem m_series : ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ a 0 = √2 / 3 ∧
    ∀ e, 0 ≤ e → e < 2 → HasSum (fun n => a n * e ^ n) (2 / ((3 - e) * √(2 - e))) := by
  let f : ℕ → ℝ := fun n => (1 / 3) ^ n
  let g : ℕ → ℝ := fun n => Ring.choose ((1 / 2 : ℝ) + n - 1) n * (1 / 2) ^ n
  have f0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have g0 : ∀ n, 0 ≤ g n := fun n => mul_nonneg (choose_half_nonneg n) (by positivity)
  refine ⟨fun n => √2 / 3 * ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, f k.1 * g k.2, fun n => ?_, ?_, ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (f0 _) (g0 _))
  · simp [f, g]
  intro e h0 h2
  have F : HasSum (fun n => f n * e ^ n) (1 - e / 3)⁻¹ := by
    have := hasSum_geometric_of_lt_one (r := e / 3) (by positivity) (by linarith)
    convert this using 2 with n
    simp only [f, ← mul_pow]; ring
  have G : HasSum (fun n => g n * e ^ n) (√(1 - e / 2))⁻¹ := by
    have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum (y := e / 2) (by
      simp only [Metric.mem_eball, edist_zero_right]
      rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_lt_one]
      linarith)
    have e1 : 1 / (1 - (0 + e / 2)) ^ (1 / 2 : ℝ) = (√(1 - e / 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, zero_add, one_div]
    rw [e1] at h
    convert h using 2 with n
    simp only [g, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [mul_assoc, ← mul_pow]; ring
  have F0 : ∀ n, 0 ≤ f n * e ^ n := fun n => mul_nonneg (f0 n) (by positivity)
  have G0 : ∀ n, 0 ≤ g n * e ^ n := fun n => mul_nonneg (g0 n) (by positivity)
  have Fn : Summable fun n => ‖f n * e ^ n‖ := by
    simpa only [Real.norm_of_nonneg (F0 _)] using F.summable
  have Gn : Summable fun n => ‖g n * e ^ n‖ := by
    simpa only [Real.norm_of_nonneg (G0 _)] using G.summable
  have P := (summable_norm_sum_mul_antidiagonal_of_summable_norm Fn Gn).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm Fn Gn, F.tsum_eq, G.tsum_eq] at P
  convert P.mul_left (√2 / 3) using 1
  · ext n
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hk, pow_add]; ring
  · have e2 : 1 - e / 2 = (2 - e) / 2 := by ring
    have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have p := Real.sqrt_pos.2 (sub_pos.2 h2)
    have p2 : 0 < √2 := by positivity
    have p3 : 3 - e ≠ 0 := by linarith
    have p4 : 1 - e / 3 ≠ 0 := by linarith
    rw [e2, Real.sqrt_div (by linarith)]
    field_simp
    nlinarith

theorem mfun_eq (u : ℝ) : mfun u =
    2 / ((3 - (2 * u + u ^ 2)) * √(2 - (2 * u + u ^ 2))) := by
  unfold mfun
  rw [show 4 - (1 + u) ^ 2 = 3 - (2 * u + u ^ 2) by ring,
    show 3 - (1 + u) ^ 2 = 2 - (2 * u + u ^ 2) by ring]

/-- `m(u) ≤ ρ + .88u`: by the series, `(m-ρ)/(2u+u²)` increases, and so does `(2u+u²)/u`, so
`(m-ρ)/u` is at most its value at `.26` -/
theorem m_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.26) : mfun u ≤ √2 / 3 + 0.88 * u := by
  obtain ⟨a, a0, ar, H⟩ := m_series
  set E : ℝ := 2 * 0.26 + 0.26 ^ 2 with hE
  set e : ℝ := 2 * u + u ^ 2 with he
  have e0 : 0 ≤ e := by positivity
  have E0 : 0 < E := by rw [hE]; norm_num
  have eE : e ≤ u / 0.26 * E := by
    rw [he, hE, show u / 0.26 * (2 * 0.26 + 0.26 ^ 2) = 2 * u + 0.26 * u by field_simp]
    nlinarith
  have eE' : e ≤ E := by rw [he, hE]; nlinarith
  have S1 := H e e0 (by rw [hE] at eE'; norm_num at eE'; linarith)
  have S2 := H E E0.le (by rw [hE]; norm_num)
  rw [← mfun_eq] at S1
  have T1 := (hasSum_nat_add_iff' 1).2 S1
  have T2 := ((hasSum_nat_add_iff' 1).2 S2).mul_left (e / E)
  simp only [Finset.sum_range_one, pow_zero, mul_one, ar] at T1 T2
  have key : mfun u - √2 / 3 ≤ e / E * (2 / ((3 - E) * √(2 - E)) - √2 / 3) := by
    refine hasSum_le (fun n => ?_) T1 T2
    have h1 : e ^ (n + 1) ≤ e / E * E ^ (n + 1) := by
      rw [pow_succ, pow_succ, show e / E * (E ^ n * E) = E ^ n * e by field_simp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e0 eE' n) e0
    calc a (n + 1) * e ^ (n + 1) ≤ a (n + 1) * (e / E * E ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left h1 (a0 _)
      _ = _ := by ring
  have val : 2 / ((3 - E) * √(2 - E)) - √2 / 3 ≤ 0.88 * 0.26 := by
    have q : (1.1884 : ℝ) ≤ √(2 - E) := Real.le_sqrt_of_sq_le (by rw [hE]; norm_num)
    have : 2 / ((3 - E) * √(2 - E)) ≤ 0.6977 := by
      rw [div_le_iff₀ (mul_pos (by rw [hE]; norm_num) (lt_of_lt_of_le (by norm_num) q))]
      rw [hE] at q ⊢; norm_num at q ⊢; linarith
    linarith [sqrt2_bounds.1]
  have r1 : e / E ≤ u / 0.26 := by rw [div_le_iff₀ E0]; exact eE
  have : e / E * (2 / ((3 - E) * √(2 - E)) - √2 / 3) ≤ u / 0.26 * (0.88 * 0.26) :=
    mul_le_mul r1 val (by
      have := (H E E0.le (by rw [hE]; norm_num))
      have := sum_le_hasSum {0} (fun n _ => mul_nonneg (a0 n) (by positivity)) this
      simp only [Finset.sum_singleton, pow_zero, mul_one, ar] at this
      linarith) (by positivity)
  have e3 : u / 0.26 * (0.88 * 0.26) = 0.88 * u := by field_simp
  linarith

theorem deriv_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.26) :
    (1 + u) * mfun u ≤ (1 + u) * (√2 / 3 + 0.88 * u) ∧
      (1 + u) * (√2 / 3 + 0.88 * u) ≤ √2 / 3 + 1.6 * u := by
  refine ⟨mul_le_mul_of_nonneg_left (m_le hu hu') (by linarith), ?_⟩
  nlinarith [mul_nonneg hu (sub_pos.2 sqrt2_bounds.2).le]

/-- `δᵢ ≤ ρuᵢ + .8uᵢ²` at three contacts, by integrating `deriv_le` -/
theorem three_ang_le {u v w : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.26) (hv : 0 ≤ v) (hv' : v ≤ 0.26)
    (hw : 0 ≤ w) (hw' : w ≤ 0.26) :
    ang (contact (1 + v) (1 + w)) (contact (1 + w) (1 + u)) (contact (1 + u) (1 + v)) - Astar ≤
      √2 / 3 * u + 0.8 * u ^ 2 := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 0.26, HasDerivAt (fun x => √2 / 3 * x + 0.8 * x ^ 2 - maxAng x)
      (√2 / 3 + 1.6 * x - (1 + x) * mfun x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => √2 / 3 * x + 0.8 * x ^ 2) (√2 / 3 + 1.6 * x) x := by
      refine (((hasDerivAt_id x).const_mul _).add ((hasDerivAt_pow 2 x).const_mul 0.8)).congr_deriv ?_
      simp; ring
    exact h1.sub (hasDerivAt_maxAng hx.1 hx.2)
  have hm : MonotoneOn (fun x => √2 / 3 * x + 0.8 * x ^ 2 - maxAng x) (Icc 0 0.26) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hd y ⟨hy.1.le, hy.2.le⟩).deriv]
      have := deriv_le hy.1.le hy.2.le
      linarith
  have h := hm (show (0 : ℝ) ∈ Icc 0 0.26 by norm_num) ⟨hu, hu'⟩ hu
  simp only [maxAng_zero] at h
  linarith [ang_le_maxAng hu hu' hv hv' hw hw']

/-! ### The final comparison -/

/-- `(.46-.72a)(ρ+.8a) < .218`, by the maximum of the quadratic -/
theorem quad_max (a : ℝ) (h : 0 ≤ 0.46 - 0.72 * a) :
    (0.46 - 0.72 * a) * (√2 / 3 + 0.8 * a) < 0.218 := by
  nlinarith [mul_nonneg h (sub_pos.2 sqrt2_bounds.2).le, sq_nonneg (a - 0.025)]

theorem const_L : 1.46 * 0.493 + 0.218 < (0.943 : ℝ) := by norm_num
theorem const_H : 1.46 * 0.493 + 0.26 * (Astar - 1) < 0.798 := by linarith [Astar_lt]

/-- the comparison, with the angles abstracted: `x y z` are the angles at lifts `a b c` -/
theorem three_aux {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 0.26) (s8 : -0.493 * (a + b + c) ≤ x + y + z - 3 * Astar)
    (g1 : 1 < x) (g2 : 1 < y) (g3 : 1 < z) (up : x - Astar ≤ √2 / 3 * a + 0.8 * a ^ 2) :
    0 ≤ (1 + 0.72 * a) * (x - Astar) + 0.943 * a + ((1.46 + 0.26 * b) * (y - Astar) + 0.798 * b)
      + ((1.46 + 0.26 * c) * (z - Astar) + 0.798 * c) ∧
    0 ≤ (1.46 + 0.26 * a) * (x - Astar) + 0.798 * a
      + ((1.46 + 0.26 * b) * (y - Astar) + 0.798 * b)
      + ((1.46 + 0.26 * c) * (z - Astar) + 0.798 * c) := by
  -- each `H` slope costs at most `.26(A_*-1)u`
  have slope : ∀ {u w : ℝ}, 0 ≤ u → 1 < w → -(0.26 * (Astar - 1) * u) ≤ 0.26 * u * (w - Astar) := by
    intro u w hu hw
    nlinarith [mul_nonneg hu (sub_pos.2 hw).le]
  have h1 := slope ha g1
  have h2 := slope hb g2
  have h3 := slope hc g3
  -- the subtraction in `LHH` costs at most `.218a`
  have w0 : 0 ≤ 0.46 - 0.72 * a := by linarith
  have sub : (0.46 - 0.72 * a) * (x - Astar) ≤ 0.218 * a := by
    calc _ ≤ (0.46 - 0.72 * a) * (√2 / 3 * a + 0.8 * a ^ 2) := mul_le_mul_of_nonneg_left up w0
      _ = (0.46 - 0.72 * a) * (√2 / 3 + 0.8 * a) * a := by ring
      _ ≤ 0.218 * a := mul_le_mul_of_nonneg_right (quad_max a w0).le ha
  have cL := mul_nonneg ha (sub_pos.2 const_L).le
  have cHa := mul_nonneg ha (sub_pos.2 const_H).le
  have cHb := mul_nonneg hb (sub_pos.2 const_H).le
  have cHc := mul_nonneg hc (sub_pos.2 const_H).le
  constructor <;> linarith

/-- (S1) at three contacts, for `LHH` and `HHH` -/
theorem threeContacts (h7 : Ch2.AngleSum7) (hB : ContactBounds) (hS : ContactSmall) :
    Supported.ThreeContacts := by
  intro a b c hL
  obtain ⟨ha, hb, hc, hs⟩ := hL
  have s8 := sum_delta_ge h7 ha hb hc hs
  unfold Ch2.ct at s8
  have x1 := (hB b c hb (by linarith) hc (by linarith)).2.2.2.2.1
  have x2 := (hB c a hc (by linarith) ha (by linarith)).2.2.2.2.1
  have x3 := (hB a b ha (by linarith) hb (by linarith)).2.2.2.2.1
  have z1 := (hS b c hb hc (by linarith)).2
  have z2 := (hS c a hc ha (by linarith)).2
  have z3 := (hS a b ha hb (by linarith)).2
  have F := three_aux ha hb hc hs s8 (ang_gt_one x1 z1 x2 z2 x3 z3) (ang_gt_one x2 z2 x3 z3 x1 z1)
    (ang_gt_one x3 z3 x1 z1 x2 z2)
    (three_ang_le ha (by linarith) hb (by linarith) hc (by linarith))
  have c1 := CHH_contact hB hb hc (by linarith)
  have c2 := CHH_contact hB hc ha (by linarith)
  have c3 := CHH_contact hB ha hb (by linarith)
  have c2' : Supported.Cf .H .L c a (contact (1 + c) (1 + a)) = 0 :=
    CHL_contact hc ha (by linarith)
  have c3' : Supported.Cf .L .H a b (contact (1 + a) (1 + b)) = 0 := by
    have := CHL_contact hb ha (by linarith)
    rwa [contact_comm] at this
  constructor
  · unfold Supported.score
    rw [c1, c2', c3']
    simp only [Supported.Wt, Supported.pr3, Supported.Tf]
    refine F.1.trans_eq ?_
    simp only [sub_self, mul_zero, zero_mul, add_zero, sub_zero]
  · unfold Supported.score
    rw [c1, c2, c3]
    simp only [Supported.Wt, Supported.pr3, Supported.Tf]
    refine F.2.trans_eq ?_
    simp only [sub_self, mul_zero, zero_mul, add_zero, sub_zero, neg_zero]

end KeplerHand
