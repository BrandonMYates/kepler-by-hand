module

public import KeplerHand.Ch2B.Free
public import KeplerHand.Ch2B.Disp
public import KeplerHand.Ch2B.DispLow

/-! Section 2.6, "Angles and curvature", line by line, first half: the reference angles and the
range of the displacement. Coverage list: coverage/Sec02-5-6.md. -/

@[expose] public section

open Real
namespace KeplerHand.Ch2B.Printed
open KeplerHand.Ch2 Lab

/-! ### `q` and `q_*` -/

/-- `|q_*| ≤ |q| ≤ min (.15, 1.15 y)` -/
theorem q_min {a b c : ℝ} (h : Lifts a b c) :
    |qst a b c| ≤ |qq b c| ∧ |qq b c| ≤ min 0.15 (1.15 * ((b + c) / 2)) := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, -⟩ := refBounds a b c h
  exact ⟨h1, le_min h2 h3⟩

/-- `(1+b)(1+c) ≤ 1.26²` -/
theorem prod_126 {a b c : ℝ} (h : Lifts a b c) : (1 + b) * (1 + c) ≤ 1.26 ^ 2 := by
  obtain ⟨-, -, hb, hb', hc, hc', -⟩ := h; norm_num at *; nlinarith

/-- the multiplier of `(b-c)/2` in (2.9) is at most `1 - 1.7a` -/
theorem multiplier {a b c : ℝ} (h : Lifts a b c) :
    1 / (1 + a) * (1 - (2 * a + a ^ 2) / ((1 + b) * (1 + c))) ≤ 1 - 1.7 * a := by
  have := gg_hi h; unfold gg at this; rwa [one_div_mul_eq_div]

/-- `(1-v)/(1-y) ≥ 1 - 1.36a` -/
theorem ratio_136 {a b c : ℝ} (h : Lifts a b c) :
    1 - 1.36 * a ≤ (1 - vv a b c) / (1 - (b + c) / 2) := by
  obtain ⟨-, h2, -⟩ := refBounds a b c h
  obtain ⟨ha, -, hb, hb', hc, hc', -⟩ := h
  rw [le_div_iff₀ (by norm_num at *; linarith)]
  unfold xx at h2; norm_num at *
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc]

/-- `|b-c|/2 ≤ min (y, .26-y)` -/
theorem bc_min {a b c : ℝ} (h : Lifts a b c) :
    |b - c| / 2 ≤ min ((b + c) / 2) (0.26 - (b + c) / 2) := by
  obtain ⟨-, -, hb, hb', hc, hc', -⟩ := h
  norm_num at *
  constructor <;> rcases abs_cases (b - c) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-! ### Angles at the reference -/

/-- the endpoint angle as a function of `q_*` -/
noncomputable def aj (v q : ℝ) : ℝ := arctan √(2 * (1 + q) / ((1 + v) * (1 - q)))

theorem aj_eq {v q : ℝ} (hv : 0 ≤ v) (h : |q| < 1) : aj v q = arctan (√(2 / (1 + v)) * ur q) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 : 0 < 1 - q ^ 2 := by nlinarith
  have hW : 0 < 1 + v := by linarith
  have h4 : 0 < 1 - q := by linarith
  have h5 : 0 < 1 + q := by linarith
  unfold aj ur; congr 1
  have : 2 * (1 + q) / ((1 + v) * (1 - q)) = 2 / (1 + v) * ((1 + q) ^ 2 / (1 - q ^ 2)) := by
    rw [show 1 - q ^ 2 = (1 + q) * (1 - q) by ring]; field_simp
  have s2 : √((1 + q) ^ 2 / (1 - q ^ 2)) = (1 + q) / √(1 - q ^ 2) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq h5.le]
  rw [this, Real.sqrt_mul (by positivity), s2]

/-- `α_j^* = arctan √(2(1+q_*)/((1+v)(1-q_*)))`, and `α_k^*` is its reflection in `q_* = 0` -/
theorem reference_angles {X Y : ℝ} (hX : -1 < X) (hX' : X < 1) (hY : -1 < Y) (hY' : Y < 1)
    (hv : 0 ≤ X + Y - 1) (hv' : X + Y - 1 ≤ 0.316) (hq : |(Y - X) / (1 - (X + Y - 1))| ≤ 0.15) :
    ang X Y (X + Y - 1) = aj (X + Y - 1) ((Y - X) / (1 - (X + Y - 1))) ∧
    ang Y (X + Y - 1) X = aj (X + Y - 1) (-((Y - X) / (1 - (X + Y - 1)))) := by
  obtain ⟨T, b0, -⟩ := refAngles sgnArctan hX hX' hY hY' hv hv' hq
  obtain ⟨v, hvd⟩ : ∃ v, v = X + Y - 1 := ⟨_, rfl⟩
  rw [← hvd] at hv hv' hq T b0 ⊢
  obtain ⟨q, hqd⟩ : ∃ q, q = (Y - X) / (1 - v) := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  have h1 : 0 < 1 - v := by norm_num at *; linarith
  have hq0 : Y - X = q * (1 - v) := by rw [hqd]; field_simp
  have eX : X = (1 + v - q * (1 - v)) / 2 := by linarith
  have eY : Y = (1 + v + q * (1 - v)) / 2 := by linarith
  have ql : |q| < 1 := hq.trans_lt (by norm_num)
  obtain ⟨q1, q2⟩ := abs_lt.1 ql
  have q3 : 0 < 1 - q ^ 2 := by nlinarith
  have hD : gramD v X Y = (1 - v) ^ 2 * (1 - q ^ 2) * ((1 + v) / 2) := by
    rw [eX, eY]; unfold gramD; ring
  have hsq : √(gramD v X Y) = (1 - v) * √(1 - q ^ 2) / √(2 / (1 + v)) := by
    rw [hD, show (1 + v) / 2 = (2 / (1 + v))⁻¹ by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq h1.le, Real.sqrt_inv]; ring
  have hs1 := Real.sqrt_pos.2 q3
  have hA : 0 < √(2 / (1 + v)) := Real.sqrt_pos.2 (by positivity)
  have bY : sgnAng Y v X = arctan (√(2 / (1 + v)) * ur q) := by
    rw [sgnArctan _ _ _ T.rot.rot, gramD_rot, gramD_rot, hsq]; unfold rdot ur
    rw [show 1 + Y - v - X = (1 - v) * (1 + q) by rw [eX, eY]; ring]
    congr 1; field_simp
  have bX : sgnAng X Y v = arctan (√(2 / (1 + v)) * ur (-q)) := by
    rw [sgnArctan _ _ _ T.rot, gramD_rot, hsq]; unfold rdot ur
    rw [show 1 + X - Y - v = (1 - v) * (1 + -q) by rw [eX, eY]; ring, neg_sq]
    congr 1; field_simp
  have aX := ang_eq_sgn X Y v
  have aY := ang_eq_sgn Y v X
  rw [b0, add_zero] at aX
  rw [b0, zero_add] at aY
  exact ⟨by rw [aX, bY, aj_eq hv ql], by rw [aY, bX, aj_eq hv (by rwa [abs_neg])]⟩

/-- `g` and `e` -/
noncomputable def g (v : ℝ) : ℝ := √(2 * (1 + v)) / (3 + v)
noncomputable def e (v : ℝ) : ℝ := (1 - v) / (3 + v)

theorem aj_deriv {v q : ℝ} (hv : 0 ≤ v) (h : |q| < 1) : HasDerivAt (aj v)
    (√(2 * (1 + v)) / (√(1 - q ^ 2) * ((3 + v) + (1 - v) * q))) q := by
  refine (half_deriv hv h).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with x hx
  exact aj_eq hv hx

theorem aj_deriv_neg {v q : ℝ} (hv : 0 ≤ v) (h : |q| < 1) : HasDerivAt (fun q => aj v (-q))
    (-(√(2 * (1 + v)) / (√(1 - q ^ 2) * ((3 + v) - (1 - v) * q)))) q := by
  have := (aj_deriv (q := -q) hv (by rwa [abs_neg])).scomp q (hasDerivAt_neg q)
  refine this.congr_deriv ?_
  simp only [neg_sq, smul_eq_mul]
  rw [show (3 + v) + (1 - v) * -q = (3 + v) - (1 - v) * q by ring]; ring

theorem den_pos {v q : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) (h : |q| < 1) :
    0 < 1 - q ^ 2 ∧ 0 < (3 + v) + (1 - v) * q ∧ 0 < (3 + v) - (1 - v) * q ∧
      0 < 1 - e v ^ 2 * q ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have a : 0 < (3 + v) + (1 - v) * q := by nlinarith
  have b : 0 < (3 + v) - (1 - v) * q := by nlinarith
  refine ⟨by nlinarith, a, b, ?_⟩
  have h3 : 0 < 3 + v := by linarith
  have : 1 - e v ^ 2 * q ^ 2 = ((3 + v) + (1 - v) * q) * ((3 + v) - (1 - v) * q) / (3 + v) ^ 2 := by
    unfold e; field_simp; ring
  rw [this]; positivity

/-- the derivative of the sum `Z_0`: first component of `2g(-e q_*, 1)/((1-e²q_*²)√(1-q_*²))` -/
theorem sum_deriv {v q : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) (h : |q| < 1) :
    HasDerivAt (fun q => aj v q + aj v (-q))
      (2 * g v * (-(e v * q)) / ((1 - e v ^ 2 * q ^ 2) * √(1 - q ^ 2))) q := by
  obtain ⟨p0, p1, p2, p3⟩ := den_pos hv hv1 h
  refine ((aj_deriv hv h).add (aj_deriv_neg hv h)).congr_deriv ?_
  have h3 : 0 < 3 + v := by linarith
  have hs := Real.sqrt_pos.2 p0
  have k : 1 - e v ^ 2 * q ^ 2 = ((3 + v) + (1 - v) * q) * ((3 + v) - (1 - v) * q) / (3 + v) ^ 2 := by
    unfold e; field_simp; ring
  rw [comb_sub hs.ne' p1.ne' p2.ne', k]; unfold g e; field_simp; ring

/-- the derivative of the difference: second component -/
theorem diff_deriv {v q : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) (h : |q| < 1) :
    HasDerivAt (fun q => aj v q - aj v (-q))
      (2 * g v * 1 / ((1 - e v ^ 2 * q ^ 2) * √(1 - q ^ 2))) q := by
  obtain ⟨p0, p1, p2, p3⟩ := den_pos hv hv1 h
  refine ((aj_deriv hv h).sub (aj_deriv_neg hv h)).congr_deriv ?_
  have h3 : 0 < 3 + v := by linarith
  have hs := Real.sqrt_pos.2 p0
  have k : 1 - e v ^ 2 * q ^ 2 = ((3 + v) + (1 - v) * q) * ((3 + v) - (1 - v) * q) / (3 + v) ^ 2 := by
    unfold e; field_simp; ring
  rw [comb_add hs.ne' p1.ne' p2.ne', k]; unfold g; field_simp; ring

/-- `0 ≤ e ≤ 1/3` -/
theorem e_le {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ e v ∧ e v ≤ 1 / 3 := by
  unfold e
  exact ⟨div_nonneg (by linarith) (by linarith), by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩

/-- the reciprocal denominator is at most `1 + .63 q_*²` -/
theorem recip_den {ε q : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 3) (hq : |q| ≤ 0.15) :
    1 / ((1 - ε ^ 2 * q ^ 2) * √(1 - q ^ 2)) ≤ 1 + 0.63 * q ^ 2 := by
  have hz : q ^ 2 ≤ 0.0225 := by rw [← sq_abs]; nlinarith [abs_nonneg q]
  have hz0 := sq_nonneg q
  have he : ε ^ 2 ≤ 1 / 9 := by nlinarith
  generalize q ^ 2 = z at *
  have r : 1 - 0.51 * z ≤ √(1 - z) := by
    apply Real.le_sqrt_of_sq_le; norm_num at *; nlinarith
  have a : 1 - z / 9 ≤ 1 - ε ^ 2 * z := by nlinarith
  have p : 0 < 1 - z / 9 := by norm_num at *; linarith
  have p' : 0 < 1 - 0.51 * z := by norm_num at *; linarith
  have m := mul_le_mul a r p'.le (by linarith)
  rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos p p') m)]
  have := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 1 + 0.63 * z)
  refine le_trans ?_ this
  norm_num at *
  nlinarith [mul_nonneg hz0 (sub_nonneg.2 hz), mul_nonneg (mul_nonneg hz0 hz0) (sub_nonneg.2 hz)]

/-- `ρ ≤ g ≤ ρ(1+v/6)` and `g e ≤ ρ/3`, `ρ = √2/3` -/
theorem g_bounds {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    √2 / 3 ≤ g v ∧ g v ≤ √2 / 3 * (1 + v / 6) ∧ g v * e v ≤ √2 / 3 / 3 := by
  have h3 : 0 < 3 + v := by linarith
  have e1 : √(2 * (1 + v)) = √2 * √(1 + v) := Real.sqrt_mul (by norm_num) _
  have s2 : 0 < √2 := by positivity
  have k1 : 1 + v / 3 ≤ √(1 + v) := by apply Real.le_sqrt_of_sq_le; nlinarith
  have k2 : √(1 + v) ≤ 1 + v / 2 := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have k3 : √(1 + v) * (1 - v) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right k2 (by linarith : 0 ≤ 1 - v); nlinarith
  unfold g e; rw [e1]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) h3]
    have := mul_le_mul_of_nonneg_left k1 s2.le; linarith
  · rw [div_le_iff₀ h3]
    have := mul_le_mul_of_nonneg_left (show √(1 + v) ≤ (1 + v / 6) * (3 + v) / 3 by nlinarith) s2.le
    linarith
  · rw [div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show √(1 + v) * (1 - v) * (3 * 3) ≤ (3 + v) * (3 + v) by nlinarith) s2.le
    linarith

/-- `π - A_* - Z_0` at `q_* = 0` -/
noncomputable def F0 (v : ℝ) : ℝ := π - Astar - (aj v 0 + aj v (-0))
/-- it vanishes at `v = 0` -/
theorem F0_zero : F0 0 = 0 := by
  have h0 : 2 * arctan √2 = π - Astar := by
    have h1 : cos (2 * arctan √2) = -(1 / 3) := by
      rw [cos_two_mul, cos_sq_arctan, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : 0 ≤ 2 * arctan √2 := by
      have := Real.arctan_nonneg.2 (Real.sqrt_nonneg 2); linarith
    have h3 : 2 * arctan √2 ≤ π := by have := Real.arctan_lt_pi_div_two √2; linarith
    unfold Astar
    rw [← Real.arccos_neg, ← h1, Real.arccos_cos h2 h3]
  unfold F0 aj; norm_num; linarith

/-- the printed derivative `√2/((3+v)√(1+v))` -/
noncomputable def F1 (v : ℝ) : ℝ := √2 / ((3 + v) * √(1 + v))
theorem F0_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt F0 (F1 x) x := by
  have hW : 0 < 1 + x := by linarith
  have hp : 0 < 2 / (1 + x) := by positivity
  have d1 : HasDerivAt (fun v : ℝ => 2 / (1 + v)) (-2 / (1 + x) ^ 2) x := by
    have := (hasDerivAt_const x (2:ℝ)).div ((hasDerivAt_id x).const_add 1) hW.ne'
    refine this.congr_deriv ?_; simp
  have d2 := ((d1.sqrt hp.ne').arctan.const_mul 2).const_sub (π - Astar)
  have : F0 = fun v => π - Astar - 2 * arctan √(2 / (1 + v)) := by
    funext v; unfold F0 aj; norm_num; ring
  rw [this]
  refine d2.congr_deriv ?_
  have s1 := Real.sqrt_pos.2 hW
  have s2 : 0 < √2 := by positivity
  have q1 := Real.sq_sqrt hW.le
  have q2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 0 < 3 + x := by linarith
  unfold F1
  rw [Real.sqrt_div (by norm_num), div_pow, q1, q2]
  have h5 : 1 + 2 / (1 + x) = (3 + x) / (1 + x) := by field_simp; ring
  rw [h5]; field_simp; rw [q1, q2]; ring

/-- successive derivatives of `F1`; the third is negative -/
noncomputable def sg (v : ℝ) : ℝ := 1 / (3 + v) + 1 / (2 * (1 + v))
theorem F1_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt F1 (-(F1 x * sg x)) x := by
  have hW : 0 < 1 + x := by linarith
  have h3 : 0 < 3 + x := by linarith
  have s1 := Real.sqrt_pos.2 hW
  have q1 := Real.sq_sqrt hW.le
  have d := (((hasDerivAt_id x).const_add 3).mul (((hasDerivAt_id x).const_add 1).sqrt hW.ne'))
  have := (hasDerivAt_const x √2).div d (by simp only [id, Pi.mul_apply]; positivity)
  refine this.congr_deriv ?_
  unfold F1 sg; simp only [id, Pi.mul_apply]
  generalize √(1 + x) = S at *
  rw [← q1]; field_simp; ring
theorem sg_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt sg (-(1 / (3 + x) ^ 2 + 1 / (2 * (1 + x) ^ 2))) x := by
  have hW : 1 + x ≠ 0 := by positivity
  have h3 : 3 + x ≠ 0 := by positivity
  have := (((hasDerivAt_id x).const_add 3).inv h3).add
    ((((hasDerivAt_id x).const_add 1).inv hW).const_mul (1 / 2))
  have e : sg = fun v => (3 + v)⁻¹ + 1 / 2 * (1 + v)⁻¹ := by
    funext v; unfold sg; rw [one_div, one_div, mul_inv]; norm_num
  rw [e]
  refine this.congr_deriv ?_
  simp only [id]; field_simp; ring
noncomputable def F3 (x : ℝ) : ℝ := F1 x * (sg x ^ 2 + (1 / (3 + x) ^ 2 + 1 / (2 * (1 + x) ^ 2)))
theorem F2_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (fun x => -(F1 x * sg x)) (F3 x) x := by
  refine ((F1_deriv hx).mul (sg_deriv hx)).neg.congr_deriv ?_
  unfold F3; ring
theorem F3_deriv {x : ℝ} (hx : 0 ≤ x) : ∃ d, HasDerivAt F3 d x ∧ d < 0 := by
  have hW : 1 + x ≠ 0 := by positivity
  have h3 : 3 + x ≠ 0 := by positivity
  have p1 : HasDerivAt (fun x : ℝ => 1 / (3 + x) ^ 2 + 1 / (2 * (1 + x) ^ 2))
      (-(2 / (3 + x) ^ 3 + 1 / (1 + x) ^ 3)) x := by
    have := ((((hasDerivAt_id x).const_add 3).inv h3).pow 2).add
      (((((hasDerivAt_id x).const_add 1).inv hW).pow 2).const_mul (1 / 2))
    have e : (fun x : ℝ => 1 / (3 + x) ^ 2 + 1 / (2 * (1 + x) ^ 2)) =
        fun x => (3 + x)⁻¹ ^ 2 + 1 / 2 * (1 + x)⁻¹ ^ 2 := by
      funext v; rw [one_div, one_div, mul_inv, inv_pow, inv_pow]; norm_num
    rw [e]
    refine this.congr_deriv ?_
    simp only [id]; norm_num; field_simp; try ring
  have hF : 0 < F1 x := by unfold F1; positivity
  have hs : 0 < sg x := by unfold sg; positivity
  refine ⟨_, (F1_deriv hx).mul (((sg_deriv hx).pow 2).add p1), ?_⟩
  have a1 : 0 < 1 / (3 + x) ^ 2 + 1 / (2 * (1 + x) ^ 2) := by positivity
  have a2 : 0 < 2 / (3 + x) ^ 3 + 1 / (1 + x) ^ 3 := by positivity
  generalize 1 / (3 + x) ^ 2 + 1 / (2 * (1 + x) ^ 2) = A at *
  generalize 2 / (3 + x) ^ 3 + 1 / (1 + x) ^ 3 = C at *
  generalize F1 x = f at *
  generalize sg x = s at *
  have b1 : 0 < f * s * (s ^ 2 + A) := by positivity
  have b2 : 0 < f * (2 * s * A + C) := by positivity
  norm_num; nlinarith

/-- quadratic Taylor bound for the derivative, and `≤ f'(v)`, `f(v) = ρv - .1964v² + .103v³` -/
theorem F1_taylor {v : ℝ} (hv : 0 ≤ v) :
    F1 v ≤ F1 0 + -(F1 0 * sg 0) * v + F3 0 / 2 * v ^ 2 ∧
    F1 0 + -(F1 0 * sg 0) * v + F3 0 / 2 * v ^ 2 ≤ √2 / 3 - 0.3928 * v + 0.309 * v ^ 2 := by
  constructor
  · have k3 : ∀ x, 0 ≤ x → F3 x ≤ F3 0 := fun x hx =>
      mono_dn' hx (fun y hy => by obtain ⟨d, h1, h2⟩ := F3_deriv hy.1; exact ⟨d, h1, h2.le⟩)
    have k2 : ∀ x, 0 ≤ x → -(F1 x * sg x) ≤ -(F1 0 * sg 0) + F3 0 * x := fun x hx => by
      have := mono_up' (f := fun x => F3 0 * x - -(F1 x * sg x)) hx (fun y hy =>
        ⟨_, ((hasDerivAt_id y).const_mul (F3 0)).sub (F2_deriv hy.1), by
          have := k3 y hy.1; linarith⟩)
      simp only [mul_zero] at this; linarith
    have := mono_up' (f := fun x => (-(F1 0 * sg 0) * x + F3 0 / 2 * x ^ 2) - F1 x) hv (fun y hy =>
      ⟨_, (((hasDerivAt_id y).const_mul (-(F1 0 * sg 0))).add
        ((hasDerivAt_pow 2 y).const_mul (F3 0 / 2))).sub (F1_deriv hy.1), by
          have := k2 y hy.1; norm_num; linarith⟩)
    simp at this; linarith
  · have s1 : (1.4142:ℝ) ≤ √2 := by apply Real.le_sqrt_of_sq_le; norm_num
    have s2 : √2 ≤ 1.41422 := by apply Real.sqrt_le_iff.2; norm_num
    have e1 : F1 0 = √2 / 3 := by unfold F1; norm_num
    have e2 : sg 0 = 5 / 6 := by unfold sg; norm_num
    have e3 : F3 0 = √2 / 3 * (47 / 36) := by unfold F3; rw [e1, e2]; norm_num
    rw [e1, e2, e3]
    have a := mul_le_mul_of_nonneg_right s1 hv
    have b := mul_le_mul_of_nonneg_right s2 (sq_nonneg v)
    norm_num at *; nlinarith

/-! ### Range of the displacement -/

/-- `b_j ≤ B(X)`, `b_k ≤ B(Y)` for `t ≤ v`, and `Z = b_j + b_k` -/
theorem b_le_B {a b c t : ℝ} (hL : Lifts a b c) (ht : t ≤ ct c a + ct a b - 1)
    (hH : HeightGe 0.63 t (ct c a) (ct a b)) : ∃ bj bk : ℝ, bj ≤ BX (ct c a) ∧ bk ≤ BX (ct a b) ∧
      ang t (ct c a) (ct a b) = bj + bk ∧ (TriDots t (ct c a) (ct a b) →
        bj + bk = sgnAng (ct c a) (ct a b) t + sgnAng (ct a b) t (ct c a)) := by
  obtain ⟨h, x₁, x₂, x₃, hh, h1, H, e2, e3, -, A⟩ := to_circle hL ht hH
  have b2 := circB_le_BX hh h1 H.2.1
  have b3 := circB_le_BX hh h1 H.2.2.1
  rw [e2] at b2; rw [e3] at b3
  exact ⟨_, _, b2, b3, A, fun _ => by rw [← A]; exact ang_eq_sgn _ _ _⟩

/-- `B' < .71` on `[.5,.686]`, strictly, by the two ends -/
theorem B_rate_ends :
    0.63 ^ 2 / ((1 - 0.5) * (1 + 0.5) ^ 2 * (1 + 0.5 - 2 * 0.63 ^ 2)) < (0.71:ℝ) ^ 2 ∧
    0.63 ^ 2 / ((1 - 0.686) * (1 + 0.686) ^ 2 * (1 + 0.686 - 2 * 0.63 ^ 2)) < (0.71:ℝ) ^ 2 := by
  constructor <;> norm_num

/-- `(B')²` is log-convex -/
theorem B_logconvex : ConvexOn ℝ (Set.Icc 0.5 0.686)
    (fun X : ℝ => log (0.63 ^ 2 / ((1 - X) * (1 + X) ^ 2 * (1 + X - 2 * 0.63 ^ 2)))) := by
  have key : ∀ (m k : ℝ), (∀ X ∈ Set.Icc (0.5:ℝ) 0.686, 0 < m * X + k) →
      ConvexOn ℝ (Set.Icc 0.5 0.686) (fun X => -log (m * X + k)) := fun m k hm => by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (hm x hx)) (Set.mem_Ioi.2 (hm y hy)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e' : a * (m * x + k) + b * (m * y + k) = m * (a * x + b * y) + (a + b) * k := by ring
    rw [e', hab, one_mul] at this
    linarith
  have h1 := key (-1) 1 (fun X hX => by have := hX.2; norm_num at *; linarith)
  have h2 := key 1 1 (fun X hX => by have := hX.1; norm_num at *; linarith)
  have h3 := key 1 (1 - 2 * 0.63 ^ 2) (fun X hX => by have := hX.1; norm_num at *; linarith)
  refine (((h1.add (h2.add h2)).add h3).add_const (log (0.63 ^ 2))).congr (fun X hX => ?_)
  have a0 : 0 < 1 - X := by have := hX.2; norm_num at *; linarith
  have a1 : 0 < 1 + X := by have := hX.1; norm_num at *; linarith
  have a2 : 0 < 1 + X - 2 * 0.63 ^ 2 := by have := hX.1; norm_num at *; linarith
  simp only [Pi.add_apply]
  rw [log_div (by norm_num) (by positivity), log_mul (by positivity) a2.ne',
    log_mul a0.ne' (by positivity), show log ((1 + X) ^ 2) = 2 * log (1 + X) by simp,
    show -1 * X + 1 = 1 - X by ring, show 1 * X + 1 = 1 + X by ring,
    show 1 * X + (1 - 2 * 0.63 ^ 2) = 1 + X - 2 * 0.63 ^ 2 by ring]
  push_cast; ring

/-- `B' < .71` on `[.5,.686]` from the ends and log-convexity -/
theorem B_rate_lt {X : ℝ} (h0 : 0.5 ≤ X) (h1 : X ≤ 0.686) :
    √(0.63 ^ 2 / ((1 - X) * (1 + X) ^ 2 * (1 + X - 2 * 0.63 ^ 2))) < 0.71 := by
  have a0 : 0 < 1 - X := by norm_num at *; linarith
  have a1 : 0 < 1 + X := by norm_num at *; linarith
  have a2 : 0 < 1 + X - 2 * 0.63 ^ 2 := by norm_num at *; linarith
  have hm := B_logconvex.le_max_of_mem_Icc (x := 0.5) (y := 0.686) (z := X)
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ ⟨h0, h1⟩
  have l1 := log_lt_log (by norm_num) B_rate_ends.1
  have l2 := log_lt_log (by norm_num) B_rate_ends.2
  have := hm.trans_lt (max_lt l1 l2)
  rw [log_lt_log_iff (by positivity) (by norm_num)] at this
  rw [Real.sqrt_lt' (by norm_num)]; exact this

/-- `.26 + 1.2 v ≤ .64` -/
theorem disp_64 {v : ℝ} (hv : v ≤ 0.316) : 0.26 + 1.2 * v ≤ 0.64 := by norm_num at *; linarith

/-- (2.15), the formula for `D(t)` -/
theorem D_display (t X Y : ℝ) : gramD t X Y =
    1 - t ^ 2 - 1 / 2 * (1 - t) * (1 + (X + Y - 1)) ^ 2 - 1 / 2 * (1 + t) * (Y - X) ^ 2 := by
  unfold gramD; ring

/-- `.451 < 2XY - v = (1+v²-d²)/2` for `|d| ≤ v` -/
theorem LL_vertex {X Y : ℝ} (hd : |Y - X| ≤ X + Y - 1) :
    0.451 < 2 * (X * Y) - (X + Y - 1) ∧
    2 * (X * Y) - (X + Y - 1) = (1 + (X + Y - 1) ^ 2 - (Y - X) ^ 2) / 2 := by
  have := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
  have e : 2 * (X * Y) - (X + Y - 1) = (1 + (X + Y - 1) ^ 2 - (Y - X) ^ 2) / 2 := by ring
  exact ⟨by rw [e]; norm_num at *; linarith, e⟩

/-- the radicand of `H(t)` at `|d| = .13` -/
noncomputable def rad (v t : ℝ) : ℝ :=
  1 - t ^ 2 - 1 / 2 * (1 - t) * (1 + v) ^ 2 - 1 / 2 * (1 + t) * 0.13 ^ 2

theorem rad_le {t X Y : ℝ} (hd : |Y - X| ≤ 0.13) (ht : -1 ≤ t) : rad (X + Y - 1) t ≤ gramD t X Y := by
  rw [D_display]; unfold rad
  have := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
  have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + t)
  norm_num at *; linarith

/-- the radicand is concave in `v` for fixed `t`, and along `t = v` -/
theorem rad_concave {t : ℝ} (ht : t ≤ 1) : ConcaveOn ℝ (Set.Icc 0 0.316) (fun v => rad v t) := by
  refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have : 0 ≤ a * (1 - a) * (x - y) ^ 2 * (1 - t) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (by linarith)
  simp only [smul_eq_mul]; unfold rad; nlinarith
theorem rad_concave_diag : ConcaveOn ℝ (Set.Icc 0 0.316) (fun v => rad v v) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨y0, y1⟩ := hy
  have k : 0 ≤ 1 - x * (1 + a) - y * (1 + (1 - a)) := by
    norm_num at *
    nlinarith [mul_nonneg ha x0, mul_nonneg (sub_nonneg.2 hb) y0, mul_nonneg ha (sub_nonneg.2 x1),
      mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 y1)]
  have := mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))) k
  simp only [smul_eq_mul]; unfold rad; nlinarith

/-- `H(v) ≥ .70 - .55v` -/
theorem H_LL {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 0.316) : 0.70 - 0.55 * v ≤ √(rad v v) := by
  apply Real.le_sqrt_of_sq_le; unfold rad; norm_num at *
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

/-- first row of the table of heights, for every `0 ≤ v ≤ .26` -/
theorem H_row1 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 0.26) : 0.578 ≤ √(rad v v) ∧ 0.55 ≤ √(rad v 0.60) ∧
    0.524 ≤ √(rad v 0.67) ∧ 0.519 ≤ √(rad v 0.68) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Real.le_sqrt_of_sq_le <;> unfold rad <;> norm_num at * <;>
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
/-- second row, `v = .316` -/
theorem H_row2 : 0.544 ≤ √(rad 0.316 0.316) ∧ 0.525 ≤ √(rad 0.316 0.60) ∧
    0.501 ≤ √(rad 0.316 0.67) ∧ 0.496 ≤ √(rad 0.316 0.68) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Real.le_sqrt_of_sq_le <;> unfold rad <;> norm_num

/-- `T - v < .341, .410, .441`, from (2.6) and `y ≤ v` -/
theorem gaps {a b c : ℝ} (hS : SwitchBounds) (h : Lifts a b c) : TE H L b c - vv a b c < 0.341 ∧
    TE H H b c - vv a b c < 0.410 ∧ TE F L b c - vv a b c < 0.441 := by
  obtain ⟨hv, -⟩ := refBounds a b c h
  obtain ⟨-, -, hb, hb', hc, hc', -⟩ := h
  have h1 := (hS H L b c (by simp) hb hb' hc hc').2.2.2.2.2.2.1 rfl rfl
  have h2 := (hS H H b c (by simp) hb hb' hc hc').2.2.2.2.2.2.2.1 rfl rfl
  have h3 := (hS F L b c (by simp) hb hb' hc hc').2.2.2.2.2.2.2.2 rfl rfl
  exact ⟨by linarith [h1.2], by linarith [h2.2], by linarith [h3.2]⟩

end KeplerHand.Ch2B.Printed
