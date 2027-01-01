module

public import KeplerHand.VolLong.Defs

/-! Chapter 23, section 7, "Convexity": the two integral formulas, for one edge or one corner.

An edge `O O'` has squared length `X`; the two other corners `k`, `l` have squared distances `P, Q` and `A, B`
from `O, O'`, and `Z = |kl|²`.
* `fD_eq_integral` is formula (sweep): `y θ_e / W = ∫₀¹ max_r C_{r,t}⁻¹ dt`; `rho` is the minimum over `r` of `C_{r,t}`
  (`Cq_eq`), the squared distance from the line of `e` of the point dividing `kl` in the ratio `t : 1-t`.
* `solid_corner` is the formula for `Ω/W`. The double integral over the face is written with
  `a v₁ + c v₂ + (1-a-c) v₃`, `a = u(1-w)`, `c = u w`, so `da dc = u du dw`. -/

@[expose] public section

open Real intervalIntegral
namespace KeplerHand.Vol.Long

/-- all six squared lengths in the box -/
structure BoxV (X P Q A B Z : ℝ) : Prop where
  hX : 4 ≤ X ∧ X ≤ 7.6
  hP : 4 ≤ P ∧ P ≤ 7.6
  hQ : 4 ≤ Q ∧ Q ≤ 7.6
  hA : 4 ≤ A ∧ A ≤ 7.6
  hB : 4 ≤ B ∧ B ≤ 7.6
  hZ : 4 ≤ Z ∧ Z ≤ 7.6

/-- `-∑ cᵢcⱼ sᵢⱼ > 0` for weights of sum zero: the tetrahedra exist (Section 6). -/
theorem form_pos {X P Q A B Z : ℝ} (h : BoxV X P Q A B Z) (o o' k l : ℝ) (hs : o + o' + k + l = 0) :
    0.2 * (o ^ 2 + o' ^ 2 + k ^ 2 + l ^ 2) ≤
      -(o * o' * X + o * k * P + o' * k * Q + o * l * A + o' * l * B + k * l * Z) := by
  have key : ∀ {u v S : ℝ}, 4 ≤ S ∧ S ≤ 7.6 → u * v * S ≤ 5.8 * (u * v) + 0.9 * (u ^ 2 + v ^ 2) := by
    intro u v S hS
    norm_num at hS ⊢
    rcases le_total 0 (u * v) with h0 | h0
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 hS.2), sq_nonneg (u - v)]
    · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 hS.1), sq_nonneg (u + v)]
  have h1 := key (u := o) (v := o') h.hX
  have h2 := key (u := o) (v := k) h.hP
  have h3 := key (u := o') (v := k) h.hQ
  have h4 := key (u := o) (v := l) h.hA
  have h5 := key (u := o') (v := l) h.hB
  have h6 := key (u := k) (v := l) h.hZ
  have h7 : (o + o' + k + l) ^ 2 = 0 := by rw [hs]; ring
  norm_num at *
  nlinarith

/-- `C_{r,t}`, affine in the squared lengths. -/
def Cq (r t X P Q A B Z : ℝ) : ℝ :=
  (1 - t) * (1 - r) * P + t * (1 - r) * A + (1 - t) * r * Q + t * r * B
    - r * (1 - r) * X - t * (1 - t) * Z
/-- the minimum of `C_{r,t}` over `r` -/
noncomputable def rho (t X P Q A B Z : ℝ) : ℝ :=
  (1 - t) ^ 2 * fR X P Q + 2 * t * (1 - t) * fH X P Q A B Z + t ^ 2 * fR X A B
/-- the foot -/
noncomputable def r₀ (t X P Q A B : ℝ) : ℝ :=
  ((1 - t) * (X + P - Q) + t * (X + A - B)) / (2 * X)

theorem Cq_eq {X : ℝ} (hX : X ≠ 0) (r t P Q A B Z : ℝ) :
    Cq r t X P Q A B Z = rho t X P Q A B Z + X * (r - r₀ t X P Q A B) ^ 2 := by
  unfold Cq rho r₀ fR fH; field_simp; ring

theorem rho_le_Cq {X : ℝ} (hX : 0 < X) (r t P Q A B Z : ℝ) :
    rho t X P Q A B Z ≤ Cq r t X P Q A B Z := by
  rw [Cq_eq hX.ne']; have : 0 ≤ X * (r - r₀ t X P Q A B) ^ 2 := by positivity
  linarith

variable {X P Q A B Z : ℝ}

theorem quad_pos (h : BoxV X P Q A B Z) (m n : ℝ) (hmn : 0 < m ^ 2 + n ^ 2) :
    0 < m ^ 2 * fR X P Q + 2 * m * n * fH X P Q A B Z + n ^ 2 * fR X A B := by
  have hX : 0 < X := by linarith [h.hX.1]
  set r := (m * (X + P - Q) + n * (X + A - B)) / (2 * X) with hr
  have h1 := form_pos h (r - m - n) (-r) m n (by ring)
  have e : m ^ 2 * fR X P Q + 2 * m * n * fH X P Q A B Z + n ^ 2 * fR X A B
      = -((r - m - n) * (-r) * X + (r - m - n) * m * P + (-r) * m * Q + (r - m - n) * n * A
        + (-r) * n * B + m * n * Z) := by
    rw [hr]; unfold fR fH; field_simp; ring
  rw [e]
  nlinarith [sq_nonneg (r - m - n), sq_nonneg r]

theorem fR_pos (h : BoxV X P Q A B Z) : 0 < fR X P Q := by
  have := quad_pos h 1 0 (by norm_num); linarith
theorem fR_pos' (h : BoxV X P Q A B Z) : 0 < fR X A B := by
  have := quad_pos h 0 1 (by norm_num); linarith
theorem rho_pos (h : BoxV X P Q A B Z) (t : ℝ) : 0 < rho t X P Q A B Z := by
  have := quad_pos h (1 - t) t (by nlinarith [sq_nonneg (1 - 2 * t)])
  unfold rho; linarith
theorem fM_pos (h : BoxV X P Q A B Z) : 0 < fM X P Q A B Z := by
  have hT := fR_pos' h
  have := quad_pos h (fR X A B) (-fH X P Q A B Z) (by positivity)
  have e : fR X A B ^ 2 * fR X P Q + 2 * fR X A B * -fH X P Q A B Z * fH X P Q A B Z
      + (-fH X P Q A B Z) ^ 2 * fR X A B = fR X A B * fM X P Q A B Z := by unfold fM; ring
  rw [e] at this
  exact (mul_pos_iff_of_pos_left hT).1 this
theorem W2_eq (hX : X ≠ 0) (P Q A B Z : ℝ) : W2 X P Q A B Z = X * fM X P Q A B Z := by
  unfold W2 fM fR fH; field_simp; ring
theorem W2_pos (h : BoxV X P Q A B Z) : 0 < W2 X P Q A B Z := by
  have hX : 0 < X := by linarith [h.hX.1]
  rw [W2_eq hX.ne']; exact mul_pos hX (fM_pos h)

/-! ### Angles through the arctangent -/

theorem arctan_add_eq {x y z : ℝ} (h : 0 < x + y) (hz : z * (x + y) = 1 - x * y) :
    arctan x + arctan y = π / 2 - arctan z := by
  have h0 : 0 < arctan x + arctan y := by
    have : arctan (-y) < arctan x := arctan_strictMono (by linarith)
    rw [arctan_neg] at this; linarith
  have h1 := arctan_lt_pi_div_two x
  have h2 := arctan_lt_pi_div_two y
  have ht : tan (π / 2 - (arctan x + arctan y)) = z := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub, cos_add, sin_add]
    have sc : ∀ u : ℝ, sin (arctan u) = u * cos (arctan u) := by
      intro u; rw [sin_arctan, cos_arctan]; ring
    have cx := cos_arctan_pos x
    have cy := cos_arctan_pos y
    rw [sc x, sc y]
    have e : x * cos (arctan x) * cos (arctan y) + cos (arctan x) * (y * cos (arctan y))
        = (x + y) * (cos (arctan x) * cos (arctan y)) := by ring
    rw [e, div_eq_iff (by positivity)]
    linear_combination (-(cos (arctan x) * cos (arctan y))) * hz
  rw [← ht, arctan_tan (by linarith) (by linarith)]; ring

theorem arccos_eq {R T H : ℝ} (hR : 0 < R) (hT : 0 < T) (hM : 0 < R * T - H ^ 2) :
    arccos (H / √(R * T)) = π / 2 - arctan (H / √(R * T - H ^ 2)) := by
  have hp : 0 < R * T := mul_pos hR hT
  have hs := Real.sqrt_pos.2 hp
  have e : 1 - (H / √(R * T)) ^ 2 = (R * T - H ^ 2) / (R * T) := by
    rw [div_pow, sq_sqrt hp.le]; field_simp
  have hu : 0 < 1 - (H / √(R * T)) ^ 2 := by rw [e]; positivity
  rw [arccos, arcsin_eq_arctan ⟨by nlinarith, by nlinarith⟩, e, sqrt_div hM.le]
  congr 2
  have := Real.sqrt_pos.2 hM
  field_simp

theorem ang6_eq (h : BoxV X P Q A B Z) :
    ang6 X P Q A B Z = π / 2 - arctan (fH X P Q A B Z / √(fM X P Q A B Z)) :=
  arccos_eq (fR_pos h) (fR_pos' h) (fM_pos h)

theorem sqrt_W2 (h : BoxV X P Q A B Z) : √(W2 X P Q A B Z) = √X * √(fM X P Q A B Z) := by
  have hX : 0 < X := by linarith [h.hX.1]
  rw [W2_eq hX.ne', sqrt_mul hX.le]

/-! ### Formula (sweep) -/

theorem continuous_rho (X P Q A B Z : ℝ) : Continuous (fun t => rho t X P Q A B Z) := by
  unfold rho; fun_prop

theorem ang6_integral (h : BoxV X P Q A B Z) :
    ang6 X P Q A B Z = ∫ t in (0:ℝ)..1, √(fM X P Q A B Z) / rho t X P Q A B Z := by
  have hM := fM_pos h
  have hsM := Real.sqrt_pos.2 hM
  have hsq := Real.sq_sqrt hM.le
  have hS := quad_pos h 1 (-1) (by norm_num)
  set R := fR X P Q with hR
  set T := fR X A B with hT
  set H := fH X P Q A B Z with hH
  set M := fM X P Q A B Z with hMd
  have hMe : M = R * T - H ^ 2 := rfl
  set S := R + T - 2 * H with hSd
  have hS' : 0 < S := by rw [hSd]; linarith
  have hd : ∀ t : ℝ, HasDerivAt (fun t => arctan ((S * t + (H - R)) / √M))
      (√M / rho t X P Q A B Z) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (S * t + (H - R)) / √M) (S / √M) t := by
      simpa using (((hasDerivAt_id t).const_mul S).add_const (H - R)).div_const √M
    refine h1.arctan.congr_deriv ?_
    have hr := rho_pos h t
    have e : S * rho t X P Q A B Z = (S * t + (H - R)) ^ 2 + √M ^ 2 := by
      rw [hsq, hMe, hSd]; unfold rho; ring
    have e2 : 1 + ((S * t + (H - R)) / √M) ^ 2 = S * rho t X P Q A B Z / √M ^ 2 := by
      rw [e]; field_simp; ring
    rw [e2]; field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (ContinuousOn.intervalIntegrable (continuousOn_const.div (continuous_rho ..).continuousOn
      (fun t _ => (rho_pos h t).ne')))]
  rw [ang6_eq h]
  have e0 : (S * 0 + (H - R)) / √M = -((R - H) / √M) := by ring
  have e1 : (S * 1 + (H - R)) / √M = (T - H) / √M := by rw [hSd]; ring
  rw [e0, e1, arctan_neg, sub_neg_eq_add]
  symm
  apply arctan_add_eq
  · rw [← add_div]; apply div_pos _ hsM; linarith
  · have e2 : H / √M * ((T - H) / √M + (R - H) / √M) = H * S / √M ^ 2 := by
      rw [hSd]; field_simp; ring
    have e3 : 1 - (T - H) / √M * ((R - H) / √M) = (√M ^ 2 - (T - H) * (R - H)) / √M ^ 2 := by
      field_simp
    rw [e2, e3, hsq, hMe, hSd]; ring

theorem fD_eq_integral (h : BoxV X P Q A B Z) :
    fD X P Q A B Z = ∫ t in (0:ℝ)..1, 1 / rho t X P Q A B Z := by
  have hsM := Real.sqrt_pos.2 (fM_pos h)
  unfold fD
  rw [ang6_integral h, div_eq_iff hsM.ne', ← intervalIntegral.integral_mul_const]
  congr 1; ext t; ring

/-! ### The solid angle at the corner `O` -/

/-- `|(1-u) v₃ + u((1-w) v₁ + w v₂)|²`, with `v₃, v₁, v₂` the edges from `O` to `O', k, l`. -/
def Nq (u w X P Q A B Z : ℝ) : ℝ :=
  (1 - u) * X + u * (1 - w) * P + u * w * A - (1 - u) * u * (1 - w) * Q - (1 - u) * u * w * B
    - u ^ 2 * w * (1 - w) * Z

theorem Nq_pos (h : BoxV X P Q A B Z) (u w : ℝ) : 0 < Nq u w X P Q A B Z := by
  have h1 := form_pos h (-1) (1 - u) (u * (1 - w)) (u * w) (by ring)
  have e : Nq u w X P Q A B Z = -((-1) * (1 - u) * X + (-1) * (u * (1 - w)) * P
      + (1 - u) * (u * (1 - w)) * Q + (-1) * (u * w) * A + (1 - u) * (u * w) * B
      + (u * (1 - w)) * (u * w) * Z) := by unfold Nq; ring
  rw [e]; nlinarith [sq_nonneg (1 - u), sq_nonneg (u * (1 - w)), sq_nonneg (u * w)]

/-- `v₃ · q`, `|q|²` for `q = (1-w) v₁ + w v₂` -/
noncomputable def Tq (w X P Q A B : ℝ) : ℝ := (1 - w) * ((X + P - Q) / 2) + w * ((X + A - B) / 2)
noncomputable def qq (w P A Z : ℝ) : ℝ := (1 - w) ^ 2 * P + 2 * w * (1 - w) * ((P + A - Z) / 2) + w ^ 2 * A

theorem qq_pos (h : BoxV X P Q A B Z) (w : ℝ) : 0 < qq w P A Z := by
  have := Nq_pos h 1 w
  have e : Nq 1 w X P Q A B Z = qq w P A Z := by unfold Nq qq; ring
  rwa [e] at this
theorem gram_eq (hX : X ≠ 0) (w P Q A B Z : ℝ) :
    X * qq w P A Z - Tq w X P Q A B ^ 2 = X * rho w X P Q A B Z := by
  unfold qq Tq rho fR fH; field_simp; ring

/-- the radial integral `∫₀¹ u |(1-u) v₃ + u q|⁻³ du` -/
noncomputable def Jq (w X P Q A B Z : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, u / (Nq u w X P Q A B Z * √(Nq u w X P Q A B Z))

theorem Jq_eq (h : BoxV X P Q A B Z) (w : ℝ) :
    Jq w X P Q A B Z = (√X * √(qq w P A Z) - Tq w X P Q A B)
      / (X * rho w X P Q A B Z * √(qq w P A Z)) := by
  have hX : 0 < X := by linarith [h.hX.1]
  have hq := qq_pos h w
  have hr := rho_pos h w
  have hg := gram_eq hX.ne' w P Q A B Z
  set E := X * rho w X P Q A B Z with hE
  have hEpos : 0 < E := mul_pos hX hr
  set T := Tq w X P Q A B with hT
  set q := qq w P A Z with hqd
  have hN : ∀ u, Nq u w X P Q A B Z = (X + q - 2 * T) * u ^ 2 + 2 * (T - X) * u + X := by
    intro u; rw [hT, hqd]; unfold Nq Tq qq; ring
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u => -((T - X) * u + X) / (E * √(Nq u w X P Q A B Z)))
      (u / (Nq u w X P Q A B Z * √(Nq u w X P Q A B Z))) u := by
    intro u
    have hNp := Nq_pos h u w
    have h1 : HasDerivAt (fun u => Nq u w X P Q A B Z)
        (2 * (X + q - 2 * T) * u + 2 * (T - X)) u := by
      have : (fun u => Nq u w X P Q A B Z)
          = fun u => (X + q - 2 * T) * u ^ 2 + 2 * (T - X) * u + X := funext hN
      rw [this]
      have hid := hasDerivAt_id u
      refine (((((hid.pow 2).const_mul (X + q - 2 * T))).add (hid.const_mul (2 * (T - X)))).add_const
        X).congr_deriv ?_
      simp; ring
    have h2 := (h1.sqrt hNp.ne').const_mul E
    have h3 : HasDerivAt (fun u : ℝ => -((T - X) * u + X)) (-(T - X)) u := by
      refine ((((hasDerivAt_id u).const_mul (T - X)).add_const X).neg).congr_deriv ?_
      ring
    have hs := Real.sqrt_pos.2 hNp
    have h4 := h3.div h2 (mul_pos hEpos hs).ne'
    refine h4.congr_deriv ?_
    have hsq := Real.sq_sqrt hNp.le
    set n := √(Nq u w X P Q A B Z) with hn
    rw [← hsq]
    have hsq' : n ^ 2 = (X + q - 2 * T) * u ^ 2 + 2 * (T - X) * u + X := by rw [hsq, hN]
    field_simp
    have hg' : E = X * q - T ^ 2 := hg.symm
    rw [hg', hsq']; ring
  have hc : Continuous (fun u => Nq u w X P Q A B Z) := by unfold Nq; fun_prop
  unfold Jq
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (ContinuousOn.intervalIntegrable (continuousOn_id.div (hc.mul hc.sqrt).continuousOn
      (fun u _ => (mul_pos (Nq_pos h u w) (Real.sqrt_pos.2 (Nq_pos h u w))).ne')))]
  have e0 : Nq 0 w X P Q A B Z = X := by rw [hN]; ring
  have e1 : Nq 1 w X P Q A B Z = q := by rw [hN]; ring
  rw [e0, e1]
  have hsX := Real.sqrt_pos.2 hX
  have hsq := Real.sqrt_pos.2 hq
  have hXX := Real.sq_sqrt hX.le
  rw [show -((T - X) * 0 + X) = -(√X ^ 2) by rw [hXX]; ring]
  field_simp
  ring

/-- `(v₁ × v₂)·(v₃ × q)` -/
noncomputable def mq (w X P Q A B Z : ℝ) : ℝ :=
  (X + P - Q) / 2 * ((1 - w) * ((P + A - Z) / 2) + w * A)
    - ((1 - w) * P + w * ((P + A - Z) / 2)) * ((X + A - B) / 2)

/-- the angle at the moving point `q` of the opposite side, up to a constant -/
theorem gamma_deriv (h : BoxV X P Q A B Z) (w : ℝ) :
    HasDerivAt (fun w => -arctan (mq w X P Q A B Z / (√(W2 X P Q A B Z) * √(qq w P A Z))))
      (-(√(W2 X P Q A B Z) * Tq w X P Q A B / (X * rho w X P Q A B Z * √(qq w P A Z)))) w := by
  have hX : 0 < X := by linarith [h.hX.1]
  have hq := qq_pos h w
  have hr := rho_pos h w
  have hW := W2_pos h
  have hsW := Real.sqrt_pos.2 hW
  have hsq := Real.sqrt_pos.2 hq
  have hid := hasDerivAt_id w
  have h1 : HasDerivAt (fun w => mq w X P Q A B Z)
      ((X + P - Q) / 2 * (A - (P + A - Z) / 2) - ((P + A - Z) / 2 - P) * ((X + A - B) / 2)) w := by
    have : (fun w => mq w X P Q A B Z) = fun w =>
        ((X + P - Q) / 2 * (A - (P + A - Z) / 2) - ((P + A - Z) / 2 - P) * ((X + A - B) / 2)) * w
          + ((X + P - Q) / 2 * ((P + A - Z) / 2) - P * ((X + A - B) / 2)) := by
      funext w; unfold mq; ring
    rw [this]
    refine ((hid.const_mul _).add_const _).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun w => qq w P A Z)
      (2 * Z * w + (A - P - Z)) w := by
    have : (fun w => qq w P A Z) = fun w => Z * w ^ 2 + (A - P - Z) * w + P := by
      funext w; unfold qq; ring
    rw [this]
    refine (((hid.pow 2).const_mul Z).add (hid.const_mul (A - P - Z))).add_const P |>.congr_deriv ?_
    simp; ring
  have h3 := (h1.div ((h2.sqrt hq.ne').const_mul √(W2 X P Q A B Z)) (mul_pos hsW hsq).ne').arctan.neg
  refine h3.congr_deriv ?_
  have hWW := Real.sq_sqrt hW.le
  have hqq := Real.sq_sqrt hq.le
  have hg := gram_eq hX.ne' w P Q A B Z
  set ρ := rho w X P Q A B Z
  set a := √(W2 X P Q A B Z) with ha
  set n := √(qq w P A Z) with hn
  set K := P * A - ((P + A - Z) / 2) ^ 2 with hK
  -- `|v₃ × q|² |v₁ × v₂|² = m² + W² |q|²`
  have id1 : (X * ρ) * K = mq w X P Q A B Z ^ 2 + a ^ 2 * n ^ 2 := by
    rw [hWW, hqq, ← hg, hK]; unfold qq Tq mq W2; ring
  have hKpos : 0 < K := by
    have h0 : 0 < (X * ρ) * K := by rw [id1]; positivity
    exact (mul_pos_iff_of_pos_left (mul_pos hX hr)).1 h0
  have id2 : ((X + P - Q) / 2 * (A - (P + A - Z) / 2) - ((P + A - Z) / 2 - P) * ((X + A - B) / 2))
      * n ^ 2 - mq w X P Q A B Z * (2 * Z * w + (A - P - Z)) / 2 = Tq w X P Q A B * K := by
    rw [hqq, hK]; unfold qq Tq mq; ring
  have e2 : 1 + (mq w X P Q A B Z / (a * n)) ^ 2 = X * ρ * K / (a * n) ^ 2 := by
    rw [id1]; field_simp; ring
  simp only [Pi.div_apply]
  rw [e2]
  have hXρ : 0 < X * ρ := mul_pos hX hr
  field_simp
  linear_combination (-4 : ℝ) * id2

/-- `Ω/W` for the corner `O`: the excess of its three dihedral angles, divided by `W`. -/
theorem solid_corner (h : BoxV X P Q A B Z) (h1 : BoxV P X Q A Z B) (h2 : BoxV A X B P Z Q) :
    (ang6 X P Q A B Z + ang6 P X Q A Z B + ang6 A X B P Z Q - π) / √(W2 X P Q A B Z)
      = ∫ w in (0:ℝ)..1, Jq w X P Q A B Z := by
  have hX : 0 < X := by linarith [h.hX.1]
  have hP : 0 < P := by linarith [h.hP.1]
  have hA : 0 < A := by linarith [h.hA.1]
  have hsX := Real.sqrt_pos.2 hX
  have hsP := Real.sqrt_pos.2 hP
  have hsA := Real.sqrt_pos.2 hA
  have hXX := Real.sq_sqrt hX.le
  have hPP := Real.sq_sqrt hP.le
  have hAA := Real.sq_sqrt hA.le
  have hW := W2_pos h
  have hsW := Real.sqrt_pos.2 hW
  have w1 : W2 P X Q A Z B = W2 X P Q A B Z := by unfold W2; ring
  have w2 : W2 A X B P Z Q = W2 X P Q A B Z := by unfold W2; ring
  have s0 := sqrt_W2 h
  have s1 := sqrt_W2 h1
  have s2 := sqrt_W2 h2
  rw [w1] at s1
  rw [w2] at s2
  have hcq : Continuous (fun w => qq w P A Z) := by unfold qq; fun_prop
  have hcT : Continuous (fun w => Tq w X P Q A B) := by unfold Tq; fun_prop
  have hcr := continuous_rho X P Q A B Z
  have i1 : IntervalIntegrable (fun t => √(fM X P Q A B Z) / rho t X P Q A B Z)
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div hcr.continuousOn
      (fun t _ => (rho_pos h t).ne'))
  have i2 : IntervalIntegrable (fun w => -(√(W2 X P Q A B Z) * Tq w X P Q A B
      / (X * rho w X P Q A B Z * √(qq w P A Z)))) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (((hcT.const_mul _).continuousOn.div
      ((hcr.const_mul X).mul hcq.sqrt).continuousOn
      (fun w _ => (mul_pos (mul_pos hX (rho_pos h w)) (Real.sqrt_pos.2 (qq_pos h w))).ne')).neg)
  have g := integral_eq_sub_of_hasDerivAt (fun w _ => gamma_deriv h w) i2
  have q0 : qq 0 P A Z = P := by unfold qq; ring
  have q1 : qq 1 P A Z = A := by unfold qq; ring
  rw [q0, q1] at g
  have a1 : ang6 P X Q A Z B = π / 2 + arctan (mq 0 X P Q A B Z / (√(W2 X P Q A B Z) * √P)) := by
    rw [ang6_eq h1, sub_eq_add_neg, ← arctan_neg]
    congr 2
    have hm := Real.sqrt_pos.2 (fM_pos h1)
    rw [s1, show mq 0 X P Q A B Z = -(√P ^ 2 * fH P X Q A Z B) by
      rw [hPP]; unfold mq fH; field_simp; ring]
    field_simp
  have a2 : ang6 A X B P Z Q = π / 2 - arctan (mq 1 X P Q A B Z / (√(W2 X P Q A B Z) * √A)) := by
    rw [ang6_eq h2]
    congr 2
    have hm := Real.sqrt_pos.2 (fM_pos h2)
    rw [s2, show mq 1 X P Q A B Z = √A ^ 2 * fH A X B P Z Q by
      rw [hAA]; unfold mq fH; field_simp; ring]
    field_simp
  rw [ang6_integral h, a1, a2, div_eq_iff hsW.ne', ← intervalIntegral.integral_mul_const]
  have : (∫ t in (0:ℝ)..1, √(fM X P Q A B Z) / rho t X P Q A B Z)
      + (π / 2 + arctan (mq 0 X P Q A B Z / (√(W2 X P Q A B Z) * √P)))
      + (π / 2 - arctan (mq 1 X P Q A B Z / (√(W2 X P Q A B Z) * √A))) - π
      = (∫ t in (0:ℝ)..1, √(fM X P Q A B Z) / rho t X P Q A B Z)
        + ∫ w in (0:ℝ)..1, -(√(W2 X P Q A B Z) * Tq w X P Q A B
          / (X * rho w X P Q A B Z * √(qq w P A Z))) := by rw [g]; ring
  rw [this, ← intervalIntegral.integral_add i1 i2]
  congr 1; ext w
  rw [Jq_eq h w]
  have hr := rho_pos h w
  have hq := Real.sqrt_pos.2 (qq_pos h w)
  have hm := Real.sqrt_pos.2 (fM_pos h)
  rw [s0]
  generalize rho w X P Q A B Z = ρ at *
  generalize Tq w X P Q A B = T at *
  generalize √(qq w P A Z) = n at *
  generalize √(fM X P Q A B Z) = m at *
  have hx : X = √X ^ 2 := hXX.symm
  rw [show X * ρ * n = √X ^ 2 * ρ * n by rw [hXX]]
  field_simp
  ring

end KeplerHand.Vol.Long
