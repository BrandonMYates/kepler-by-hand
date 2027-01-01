module

public import KeplerHand.Ch2B.Gain

/-! (12) of Chapter 2, "One bound for two powers", following the text. -/

@[expose] public section

open Real MeasureTheory
namespace KeplerHand.Ch2B

/-! ### Series bounds for sine, cosine, and `tan (s/2)` -/

theorem from_zero {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hf : ∀ y, HasDerivAt f (f' y) y)
    (h : ∀ y, 0 ≤ y → 0 ≤ f' y) : f 0 ≤ f x :=
  mono_up hx (fun y _ => hf y) (fun y hy => h y hy.1)

theorem cos_lo2 (x : ℝ) : 1 - x ^ 2 / 2 ≤ cos x := one_sub_sq_div_two_le_cos

theorem sin_lo3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have := from_zero (f := fun x => sin x - x + x ^ 3 / 6) hx
    (fun y => ((hasDerivAt_sin y).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 3 y).div_const 6))
    (fun y _ => by have := cos_lo2 y; norm_num; linarith)
  simp at this; linarith

theorem cos_hi4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := from_zero (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x) hx
    (fun y => ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y))
    (fun y hy => by have := sin_lo3 hy; norm_num; linarith)
  simp at this; linarith

theorem sin_hi5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := from_zero (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - sin x) hx
    (fun y => (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y))
    (fun y hy => by have := cos_hi4 hy; norm_num; linarith)
  simp at this; linarith

theorem cos_lo6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := from_zero (f := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) hx
    (fun y => (hasDerivAt_cos y).sub ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 y).div_const 24) |>.sub ((hasDerivAt_pow 6 y).div_const 720)))
    (fun y hy => by have := sin_hi5 hy; norm_num; linarith)
  simp at this; linarith

/-- `tan(s/2)/s ≤ 1/2 + .045 s²` for `s ≤ .81` -/
theorem tan_half {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.81) :
    1 - cos s ≤ sin s * (s * (1 / 2 + 0.045 * s ^ 2)) := by
  obtain ⟨x, rfl⟩ : ∃ x, s = 2 * x := ⟨s / 2, by ring⟩
  have hx : 0 ≤ x := by linarith
  have hx1 : x ≤ 0.405 := by linarith
  have a := sin_hi5 hx
  have b := cos_lo6 hx
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_gt_three])
  have key : sin x ≤ cos x * (x + 0.36 * x ^ 3) := by
    have h2 : x ^ 2 ≤ 0.164025 := by nlinarith
    have c := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ x + 0.36 * x ^ 3)
    have h3 : 0 ≤ x ^ 3 * ((0.36 + 1 / 6 - 1 / 2) + (1 / 24 - 0.18 - 1 / 120) * x ^ 2
        + (0.015 - 1 / 720) * x ^ 4 - 0.0005 * x ^ 6) := by
      apply mul_nonneg (by positivity)
      obtain ⟨y, hy⟩ : ∃ y, y = x ^ 2 := ⟨_, rfl⟩
      have hy0 : 0 ≤ y := hy ▸ sq_nonneg x
      have e4 : x ^ 4 = y ^ 2 := by rw [hy]; ring
      have e6 : x ^ 6 = y ^ 3 := by rw [hy]; ring
      rw [e4, e6, ← hy]; rw [← hy] at h2
      nlinarith [mul_nonneg hy0 (sub_nonneg.2 h2), mul_nonneg (mul_nonneg hy0 hy0) (sub_nonneg.2 h2)]
    nlinarith
  have e1 : 1 - cos (2 * x) = 2 * sin x * sin x := by rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq x]
  rw [e1, sin_two_mul]
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 2 * sin x)
  refine this.trans (le_of_eq ?_); ring

/-! ### The power -/

/-- `P_ν` -/
noncomputable def Pnu (ν x : ℝ) : ℝ := 1 + ν * x + ν ^ 2 * x ^ 2 / 2 - x ^ 3 / 9

/-- `P_ν / φ` decreases on `[-.26,.26]`, `φ = exp (ν arsinh x)` -/
theorem Pnu_ratio {ν : ℝ} (hν : ν = 1 / 2 ∨ ν = 2 / 3) {x y : ℝ} (hx : -0.26 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 0.26) : Pnu ν y * exp (-(ν * arsinh y)) ≤ Pnu ν x * exp (-(ν * arsinh x)) := by
  have hd : ∀ z, HasDerivAt (fun x => -(Pnu ν x * exp (-(ν * arsinh x))))
      (-((ν + ν ^ 2 * z - z ^ 2 / 3) * exp (-(ν * arsinh z)) +
        Pnu ν z * (exp (-(ν * arsinh z)) * -(ν * (√(1 + z ^ 2))⁻¹)))) z := by
    intro z
    have d1 : HasDerivAt (Pnu ν) (ν + ν ^ 2 * z - z ^ 2 / 3) z := by
      have := ((((hasDerivAt_id z).const_mul ν).const_add 1).add
        (((hasDerivAt_pow 2 z).const_mul (ν ^ 2)).div_const 2)).sub ((hasDerivAt_pow 3 z).div_const 9)
      refine this.congr_deriv ?_
      norm_num; ring
    have d2 := ((hasDerivAt_arsinh z).const_mul ν).neg.exp
    exact (d1.mul d2).neg
  have := mono_up hxy (fun z _ => hd z) (fun z hz => by
    have z0 : -0.26 ≤ z := hx.trans hz.1
    have z1 : z ≤ 0.26 := hz.2.trans hy
    have hs : 0 < √(1 + z ^ 2) := by positivity
    have hs1 : √(1 + z ^ 2) ≤ 1 + z ^ 2 / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (z ^ 2)]⟩
    have hz2 : z ^ 2 ≤ 0.0676 := by nlinarith
    have hp : 0 ≤ ν + ν ^ 2 * z - z ^ 2 / 3 := by rcases hν with rfl | rfl <;> nlinarith
    have hk : (ν + ν ^ 2 * z - z ^ 2 / 3) * √(1 + z ^ 2) ≤ ν * Pnu ν z := by
      refine (mul_le_mul_of_nonneg_left hs1 hp).trans ?_
      have : 0 ≤ z ^ 2 * (1 / 2 * (ν ^ 3 - ν) + 1 / 3 - (ν / 9 + ν ^ 2 / 2) * z + z ^ 2 / 6) := by
        apply mul_nonneg (sq_nonneg z)
        rcases hν with rfl | rfl <;> nlinarith [sq_nonneg z]
      unfold Pnu; linarith
    have hk2 : (ν + ν ^ 2 * z - z ^ 2 / 3) ≤ ν * Pnu ν z * (√(1 + z ^ 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hs]; exact hk
    have := mul_nonneg (sub_nonneg.2 hk2) (exp_pos (-(ν * arsinh z))).le
    linarith)
  linarith

/-- `B{φ(S)-1} ≥ B{P_ν(S)-1}` on both sides of zero -/
theorem power_side {ν B S : ℝ} (hν : ν = 1 / 2 ∨ ν = 2 / 3) (h0 : -0.26 ≤ S) (h1 : S ≤ 0.26)
    (hBS : (0 ≤ B ∧ 0 ≤ S) ∨ (B ≤ 0 ∧ S ≤ 0)) :
    B * (Pnu ν S - 1) ≤ B * (exp (ν * arsinh S) - 1) := by
  have e : exp (-(ν * arsinh S)) * exp (ν * arsinh S) = 1 := by rw [← exp_add]; simp
  have z : Pnu ν 0 * exp (-(ν * arsinh 0)) = 1 := by simp [Pnu]
  have hp := exp_pos (ν * arsinh S)
  rcases hBS with ⟨hB, hS⟩ | ⟨hB, hS⟩
  · have := Pnu_ratio hν (by norm_num) hS h1
    rw [z] at this
    have := mul_le_mul_of_nonneg_right this hp.le
    rw [mul_assoc, e] at this
    exact mul_le_mul_of_nonneg_left (by linarith) hB
  · have := Pnu_ratio hν h0 hS (by norm_num)
    rw [z] at this
    have := mul_le_mul_of_nonneg_right this hp.le
    rw [mul_assoc, e] at this
    exact mul_le_mul_of_nonpos_left (by linarith) hB

/-! ### The integral `A` -/

noncomputable def kA (r u : ℝ) : ℝ := r * sin u / √(1 + (r * sin u) ^ 2)
/-- `A` as a function of the signed angle; it is even -/
noncomputable def IA (r x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, kA r u

theorem kA_cont (r : ℝ) : Continuous (kA r) := by
  unfold kA
  exact (continuous_const.mul continuous_sin).div
    (Real.continuous_sqrt.comp (by fun_prop)) (fun u => by positivity)

theorem IA_deriv (r x : ℝ) : HasDerivAt (IA r) (kA r x) x :=
  intervalIntegral.integral_hasDerivAt_right ((kA_cont r).intervalIntegrable _ _)
    ((kA_cont r).stronglyMeasurableAtFilter _ _) (kA_cont r).continuousAt

theorem IA_neg (r x : ℝ) : IA r (-x) = IA r x := by
  have h : ∀ u, kA r (-u) = -kA r u := fun u => by unfold kA; rw [sin_neg]; simp [neg_div]
  unfold IA
  have := intervalIntegral.integral_comp_neg (a := 0) (b := x) (kA r)
  simp only [h, neg_zero] at this
  rw [intervalIntegral.integral_neg] at this
  rw [intervalIntegral.integral_symm, ← this]; simp

theorem IA_abs (r x : ℝ) : IA r |x| = IA r x := by
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exact IA_neg r x

/-- `A ≤ r(1-cos s) - s z³/9` -/
theorem IA_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hs1 : s ≤ 0.81) (hz : r * sin s ≤ 0.26) :
    IA r s ≤ r * (1 - cos s) - s * (r * sin s) ^ 3 / 9 := by
  rcases hs.eq_or_lt with rfl | hs0
  · simp [IA]
  have hpi := pi_gt_three
  set m := sin s / s with hm
  have hm0 : 0 ≤ m := div_nonneg (sin_nonneg_of_nonneg_of_le_pi hs (by linarith)) hs
  have hle : ∀ u ∈ Set.Icc 0 s, kA r u ≤ r * sin u - 4 / 9 * (r * m) ^ 3 * u ^ 3 := by
    intro u hu
    have h1 : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2])
    have h2 : sin u ≤ sin s := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1]) (by linarith) hu.2
    -- concavity of the sine
    have h3 : m * u ≤ sin u := by
      have hc := strictConcaveOn_sin_Icc.concaveOn.2
        (⟨le_rfl, by linarith⟩ : (0:ℝ) ∈ Set.Icc 0 π) (⟨hs, by linarith⟩ : s ∈ Set.Icc 0 π)
        (by rw [sub_nonneg, div_le_one hs0]; exact hu.2 : (0:ℝ) ≤ 1 - u / s)
        (div_nonneg hu.1 hs) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hc
      rw [div_mul_cancel₀ _ hs0.ne'] at hc
      refine le_trans (le_of_eq ?_) hc
      rw [hm]; ring
    set y := r * sin u with hy
    have hy0 : 0 ≤ y := mul_nonneg hr h1
    have hy1 : y ≤ 0.26 := (mul_le_mul_of_nonneg_left h2 hr).trans hz
    have h4 : (r * m) * u ≤ y := by
      have := mul_le_mul_of_nonneg_left h3 hr; linarith
    have h5 : ((r * m) * u) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by have := hu.1; positivity) h4 3
    have h6 : 1 ≤ (1 - 4 * y ^ 2 / 9) * √(1 + y ^ 2) := by
      have hy2 : y ^ 2 ≤ 0.0676 := by nlinarith
      have hq : 0 ≤ 1 - 4 * y ^ 2 / 9 := by linarith
      have : (1:ℝ) ^ 2 ≤ ((1 - 4 * y ^ 2 / 9) * √(1 + y ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (sub_nonneg.2 hy2),
          mul_nonneg (sq_nonneg y) (sq_nonneg (y ^ 2))]
      exact le_of_sq (by positivity) this
    have h7 : kA r u ≤ y * (1 - 4 * y ^ 2 / 9) := by
      unfold kA; rw [← hy, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h6 hy0; linarith
    have e : 4 / 9 * (r * m) ^ 3 * u ^ 3 = 4 / 9 * ((r * m) * u) ^ 3 := by ring
    rw [e]; linarith
  have i1 : IntervalIntegrable (kA r) MeasureTheory.volume 0 s := (kA_cont r).intervalIntegrable 0 s
  have i2 : IntervalIntegrable (fun u : ℝ => r * sin u - 4 / 9 * (r * m) ^ 3 * u ^ 3)
      MeasureTheory.volume 0 s := Continuous.intervalIntegrable (by fun_prop) 0 s
  have i3 : IntervalIntegrable (fun u : ℝ => r * sin u) MeasureTheory.volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  have i4 : IntervalIntegrable (fun u : ℝ => 4 / 9 * (r * m) ^ 3 * u ^ 3)
      MeasureTheory.volume 0 s := Continuous.intervalIntegrable (by fun_prop) 0 s
  have hi := intervalIntegral.integral_mono_on hs i1 i2 hle
  have hv : ∫ u in (0:ℝ)..s, (r * sin u - 4 / 9 * (r * m) ^ 3 * u ^ 3) =
      r * (1 - cos s) - s * (r * sin s) ^ 3 / 9 := by
    rw [intervalIntegral.integral_sub i3 i4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
      integral_pow, cos_zero, hm]
    field_simp; norm_num; ring
  unfold IA; rw [← hv]; exact hi

/-! ### (12) -/

/-- `r = √(P/(2W))` -/
noncomputable def rr (X Y : ℝ) : ℝ := √((1 - X) * (1 - Y) / (2 * (1 + (X + Y - 1))))

namespace Setup
variable {X Y t : ℝ} (h : Setup X Y t)
include h

theorem rr_pos : 0 < rr X Y := by
  have := h.P; have := h.v0; unfold rr; positivity
theorem rr_sq : rr X Y ^ 2 = (1 - X) * (1 - Y) / (2 * (1 + (X + Y - 1))) := by
  have := h.P; have := h.v0; unfold rr; rw [Real.sq_sqrt (by positivity)]
/-- `r ≤ 1/√8` -/
theorem rr_le : rr X Y ^ 2 ≤ 1 / 8 := by
  have hv := h.v0
  rw [h.rr_sq, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (X - Y), h.X1, h.Y1, mul_nonneg hv (by linarith [h.v1] : 0 ≤ 1 - (X + Y - 1))]
/-- `H(v) = 2 W r` -/
theorem H_eq : √(gramD (X + Y - 1) X Y) = 2 * (1 + (X + Y - 1)) * rr X Y := by
  have hv := h.v0; have := h.rr_pos
  rw [Real.sqrt_eq_iff_mul_self_eq (h.tri Set.left_mem_uIcc).pos.le (by positivity), gram_at]
  have e := h.rr_sq
  have : 2 * (1 + (X + Y - 1)) * rr X Y * (2 * (1 + (X + Y - 1)) * rr X Y) =
    4 * (1 + (X + Y - 1)) ^ 2 * rr X Y ^ 2 := by ring
  rw [this, e]; field_simp; ring

/-- `r sin B = (s-v)/(2√(W(1+s)))` and `√((1+s)/W) = exp (arsinh (r sin B))` -/
theorem rsin {s : ℝ} (hs : s ∈ Set.uIcc (X + Y - 1) t) :
    rr X Y * sin (sgnAng s X Y) = (s - (X + Y - 1)) / (2 * √((1 + (X + Y - 1)) * (1 + s))) ∧
    √(1 + (rr X Y * sin (sgnAng s X Y)) ^ 2) =
      (2 + s + (X + Y - 1)) / (2 * √((1 + (X + Y - 1)) * (1 + s))) ∧
    exp (arsinh (rr X Y * sin (sgnAng s X Y))) = √((1 + s) / (1 + (X + Y - 1))) := by
  have T := h.tri hs
  have hP := h.P
  have hW : 0 < 1 + (X + Y - 1) := by linarith [h.v0]
  have hs1 : 0 < 1 + s := by linarith [T.lo₁]
  have e1 := (sinSgn s X Y T).1
  have hr : rdot s X Y = s - (X + Y - 1) := by unfold rdot; ring
  rw [hr] at e1
  set v := X + Y - 1
  set g := √((1 + v) * (1 + s)) with hg
  have hg0 : 0 < g := by positivity
  have hg2 : g ^ 2 = (1 + v) * (1 + s) := Real.sq_sqrt (by positivity)
  have a1 : rr X Y * sin (sgnAng s X Y) = (s - v) / (2 * g) := by
    rw [e1]; unfold rr
    have : √(2 * (1 + s) * (1 - X) * (1 - Y)) =
        √((1 - X) * (1 - Y) / (2 * (1 + v))) * (2 * g) := by
      rw [show 2 * (1 + s) * (1 - X) * (1 - Y) =
        (1 - X) * (1 - Y) / (2 * (1 + v)) * (2 * g) ^ 2 by rw [mul_pow, hg2]; field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [this]
    change √((1 - X) * (1 - Y) / (2 * (1 + v))) * _ = _
    have h0 : 0 < √((1 - X) * (1 - Y) / (2 * (1 + v))) := by positivity
    field_simp
  have h2v : 0 < 2 + s + v := by linarith
  have a2 : √(1 + (rr X Y * sin (sgnAng s X Y)) ^ 2) = (2 + s + v) / (2 * g) := by
    rw [a1, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; rw [hg2]; ring
  refine ⟨a1, a2, ?_⟩
  rw [exp_arsinh, a2, a1]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity)
    (by rw [← add_div]; apply div_nonneg _ (by positivity); linarith)]
  field_simp; rw [hg2]; ring

/-- `L = -B - A` -/
theorem L_eq : ang t X Y - ang (X + Y - 1) X Y = -sgnAng t X Y - IA (rr X Y) (sgnAng t X Y) := by
  have hB : sgnAng (X + Y - 1) X Y = 0 := by
    rw [sgnArctan _ _ _ (h.tri Set.left_mem_uIcc)]; unfold rdot
    rw [show 1 + (X + Y - 1) - X - Y = 0 by ring]; simp
  have hd : ∀ s ∈ Set.uIcc (X + Y - 1) t, HasDerivAt
      (fun s => ang s X Y + sgnAng s X Y + IA (rr X Y) (sgnAng s X Y)) 0 s := by
    intro s hs
    have T := h.tri hs
    have hs1 : 0 < 1 + s := by linarith [T.lo₁]
    have hW : 0 < 1 + (X + Y - 1) := by linarith [h.v0]
    obtain ⟨b1, b2, -⟩ := h.rsin hs
    have hk : kA (rr X Y) (sgnAng s X Y) = (s - (X + Y - 1)) / (2 + s + (X + Y - 1)) := by
      unfold kA; rw [b2, b1]
      have : 0 < √((1 + (X + Y - 1)) * (1 + s)) := by positivity
      have : 0 < 2 + s + (X + Y - 1) := by linarith
      field_simp
    have := ((h.dZ hs).add (h.dB hs)).add ((IA_deriv (rr X Y) (sgnAng s X Y)).comp s (h.dB hs))
    refine this.congr_deriv ?_
    rw [hk]
    have h1 := (h.sqrtD hs).1
    have h2 : 0 < 2 + s + (X + Y - 1) := by linarith
    generalize X + Y - 1 = v at *
    field_simp; ring
  have h0 : IA (rr X Y) 0 = 0 := by simp [IA]
  rcases le_total (X + Y - 1) t with ht | ht
  · have a := mono_up ht (fun s hs => hd s (by rwa [Set.uIcc_of_le ht])) (fun _ _ => le_rfl)
    have b := mono_up ht (fun s hs => (hd s (by rwa [Set.uIcc_of_le ht])).neg) (fun _ _ => by simp)
    simp only [hB, h0, Pi.neg_apply] at a b; linarith
  · have a := mono_up ht (fun s hs => hd s (by rwa [Set.uIcc_of_ge ht])) (fun _ _ => le_rfl)
    have b := mono_up ht (fun s hs => (hd s (by rwa [Set.uIcc_of_ge ht])).neg) (fun _ _ => by simp)
    simp only [hB, h0, Pi.neg_apply] at a b; linarith

theorem sin_small {B : ℝ} (hB : |B| ≤ 0.81) : 0 ≤ rr X Y * sin |B| ∧ rr X Y * sin |B| ≤ 0.26 := by
  have h0 := abs_nonneg B
  have hr := h.rr_pos
  have h1 : 0 ≤ sin |B| := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_gt_three])
  refine ⟨by positivity, ?_⟩
  have h2 : sin |B| ≤ 0.7272 := by
    have a := sin_hi5 (x := 0.81) (by norm_num)
    have b := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three])
      (by linarith [pi_gt_three]) hB
    norm_num at a ⊢; linarith
  have h3 : rr X Y ≤ 0.3536 := le_of_sq (by norm_num) (h.rr_le.trans (by norm_num))
  nlinarith

/-- **(12)**, for the exponent `m = 1/4` or `m = 1/3`; `ν = 2m`, `B = b_i`, `s = |B|`, `z = r sin s`. -/
theorem twelve {m : ℝ} (hm : m = 1 / 4 ∨ m = 1 / 3) (hs : |sgnAng t X Y| ≤ 0.81) :
    |sgnAng t X Y| * (rr X Y * sin |sgnAng t X Y|) *
      (2 * m - 1 / 2 - 0.045 * |sgnAng t X Y| ^ 2
        + 1 / 2 * (2 * m) ^ 2 * (rr X Y * sin (sgnAng t X Y))) ≤
    ((1 + t) ^ m * sgnAng t X Y + (1 + (X + Y - 1)) ^ m * (ang t X Y - ang (X + Y - 1) X Y)) /
      (1 + (X + Y - 1)) ^ m := by
  obtain ⟨-, -, c3⟩ := h.rsin (s := t) Set.right_mem_uIcc
  have hL := h.L_eq
  obtain ⟨z0, z1⟩ := h.sin_small hs
  have hr := h.rr_pos
  have hW : 0 < 1 + (X + Y - 1) := by linarith [h.v0]
  have ht : 0 < 1 + t := by linarith [h.t0]
  set B := sgnAng t X Y
  set s := |B| with hsd
  set r := rr X Y
  have hs0 : 0 ≤ s := abs_nonneg B
  -- the power is `φ (r sin B)`
  have hpow : (1 + t) ^ m / (1 + (X + Y - 1)) ^ m = exp (2 * m * arsinh (r * sin B)) := by
    rw [← Real.div_rpow ht.le hW.le, mul_comm (2 * m), Real.exp_mul, c3, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hWm : 0 < (1 + (X + Y - 1)) ^ m := by positivity
  have hJ : ((1 + t) ^ m * B + (1 + (X + Y - 1)) ^ m * (ang t X Y - ang (X + Y - 1) X Y)) /
      (1 + (X + Y - 1)) ^ m = B * (exp (2 * m * arsinh (r * sin B)) - 1) - IA r s := by
    rw [← hpow, hL, hsd, IA_abs]; field_simp; ring
  rw [hJ]
  have hν : 2 * m = 1 / 2 ∨ 2 * m = 2 / 3 := by rcases hm with rfl | rfl <;> norm_num
  have hsign : (0 ≤ B ∧ B = s ∧ r * sin B = r * sin s) ∨ (B ≤ 0 ∧ B = -s ∧ r * sin B = -(r * sin s)) := by
    rcases le_total 0 B with hb | hb
    · left; rw [hsd, abs_of_nonneg hb]; exact ⟨hb, rfl, rfl⟩
    · right; rw [hsd, abs_of_nonpos hb, sin_neg]; exact ⟨hb, by ring, by ring⟩
  have hA := IA_le hr.le hs0 hs z1
  have hT := mul_le_mul_of_nonneg_left (tan_half hs0 hs) hr.le
  have hp := power_side (B := B) (S := r * sin B) hν
    (by rcases hsign with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> linarith)
    (by rcases hsign with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> linarith)
    (by rcases hsign with ⟨a, -, e⟩ | ⟨a, -, e⟩
        · exact Or.inl ⟨a, by rw [e]; exact z0⟩
        · exact Or.inr ⟨a, by rw [e]; linarith⟩)
  -- the cubics cancel
  have key : B * (Pnu (2 * m) (r * sin B) - 1) - s * (r * sin s) ^ 3 / 9 * (-1) - r * (sin s * (s * (1 / 2 + 0.045 * s ^ 2)))
      = s * (r * sin s) * (2 * m - 1 / 2 - 0.045 * s ^ 2 + 1 / 2 * (2 * m) ^ 2 * (r * sin B)) := by
    unfold Pnu
    rcases hsign with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩
    · rw [e2, e1]; ring
    · rw [e2]; nth_rewrite 1 [e1]; ring
  rw [← key]; linarith

end Setup
end KeplerHand.Ch2B
