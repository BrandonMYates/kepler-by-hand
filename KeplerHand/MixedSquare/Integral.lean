module

public import KeplerHand.MixedSquare.Mean

/-! Chapter 12: integrals over the rectangle `[0,s] × [0,r]`.

* `mixed_integral`: a mixed increment is the integral of the mixed derivative ("by two integrations").
* `Gp`: the integral of the polynomials that occur, `Z`, `Z D` and bilinear functions;
  `int_Z`, `int_ZD`, `int_bil` are its three uses.
* `rect_scale`: scaling a rectangle to the unit square. -/

@[expose] public section

namespace KeplerHand.MixedSquare
open MeasureTheory

def Rect (s r : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 s ×ˢ Set.Icc 0 r

theorem rect_meas {s r : ℝ} : MeasurableSet (Rect s r) := measurableSet_Icc.prod measurableSet_Icc
theorem rect_int {s r : ℝ} {f : ℝ × ℝ → ℝ} (h : ContinuousOn f (Rect s r)) :
    IntegrableOn f (Rect s r) := h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem mixed_integral {h φ ψ : ℝ → ℝ → ℝ} {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h1 : ∀ x ∈ Set.Icc 0 s, ∀ y ∈ Set.Icc 0 r, HasDerivAt (fun y => h x y) (φ x y) y)
    (h2 : ∀ x ∈ Set.Icc 0 s, ∀ y ∈ Set.Icc 0 r, HasDerivAt (fun x => φ x y) (ψ x y) x)
    (hφ : ∀ x ∈ Set.Icc 0 s, ContinuousOn (fun y => φ x y) (Set.Icc 0 r))
    (hψ : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (Rect s r)) :
    ∫ p in Rect s r, ψ p.1 p.2 = h s r - h s 0 - h 0 r + h 0 0 := by
  have i1 : IntegrableOn (fun p : ℝ × ℝ => ψ p.2 p.1) (Set.Icc 0 r ×ˢ Set.Icc 0 s) := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hψ.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  have sw : ∫ p in Rect s r, ψ p.1 p.2 = ∫ p in Set.Icc 0 r ×ˢ Set.Icc 0 s, ψ p.2 p.1 := by
    unfold Rect
    rw [Measure.volume_eq_prod]
    exact (setIntegral_prod_swap (Set.Icc 0 s) (Set.Icc 0 r) (fun p : ℝ × ℝ => ψ p.1 p.2)).symm
  rw [sw, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have inner : ∀ y ∈ Set.Icc 0 r, ∫ x in Set.Icc 0 s, ψ x y = φ s y - φ 0 y := by
    intro y hy
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx; rw [Set.uIcc_of_le hs] at hx; exact h2 x hx y hy
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hs]
      exact hψ.comp (Continuous.prodMk_left y).continuousOn fun x hx => ⟨hx, hy⟩
  rw [setIntegral_congr_fun measurableSet_Icc inner, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr]
  have s0 : (0 : ℝ) ∈ Set.Icc 0 s := ⟨le_rfl, hs⟩
  have s1 : s ∈ Set.Icc 0 s := ⟨hs, le_rfl⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => h s y - h 0 y)]
  · ring
  · intro y hy; rw [Set.uIcc_of_le hr] at hy; exact (h1 s s1 y hy).sub (h1 0 s0 y hy)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr]
    exact (hφ s s1).sub (hφ 0 s0)

noncomputable def Gp (e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X Y : ℝ) : ℝ := X^4*Y*b1*ex/4 - X^3*Y^2*b1*d2*ex/6 + X^3*Y^2*b1*ey/6 - X^3*Y*b1*d1*ex/3 + X^3*Y*b1*e0/3 - X^2*Y^3*b1*d2*ey/6 + X^2*Y^3*b1*ex/6 - X^2*Y^2*b1*d1*ex/4 - X^2*Y^2*b1*d1*ey/4 - X^2*Y^2*b1*d2*e0/4 + X^2*Y^2*n2*p/4 + X^2*Y*b0*ex/2 - X^2*Y*b1*d0*ex/2 - X^2*Y*b1*d1*e0/2 - X^2*Y*n1*p/2 + X*Y^4*b1*ey/4 - X*Y^3*b1*d1*ey/3 + X*Y^3*b1*e0/3 + X*Y^2*b0*ey/2 - X*Y^2*b1*d0*ey/2 - X*Y^2*b1*d1*e0/2 - X*Y^2*n1*p/2 + X*Y*b0*e0 - X*Y*b1*d0*e0 - 113*X*Y*p/100
noncomputable def Gphi (e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X Y : ℝ) : ℝ := X^4*b1*ex/4 - X^3*Y*b1*d2*ex/3 + X^3*Y*b1*ey/3 - X^3*b1*d1*ex/3 + X^3*b1*e0/3 - X^2*Y^2*b1*d2*ey/2 + X^2*Y^2*b1*ex/2 - X^2*Y*b1*d1*ex/2 - X^2*Y*b1*d1*ey/2 - X^2*Y*b1*d2*e0/2 + X^2*Y*n2*p/2 + X^2*b0*ex/2 - X^2*b1*d0*ex/2 - X^2*b1*d1*e0/2 - X^2*n1*p/2 + X*Y^3*b1*ey - X*Y^2*b1*d1*ey + X*Y^2*b1*e0 + X*Y*b0*ey - X*Y*b1*d0*ey - X*Y*b1*d1*e0 - X*Y*n1*p + X*b0*e0 - X*b1*d0*e0 - 113*X*p/100
noncomputable def Gpsi (e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X Y : ℝ) : ℝ :=
  (e0 + ex*X + ey*Y)*(b0 - b1*(d0 + d1*(X+Y) + d2*X*Y - X^2 - Y^2)) - p*(1.13 + n1*(X+Y) - n2*X*Y)

theorem Gp_deriv (e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X Y : ℝ) :
    HasDerivAt (fun Y => Gp e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X Y) (Gphi e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X Y) Y := by
  convert polyD (0) (X^4*b1*ex/4 - X^3*b1*d1*ex/3 + X^3*b1*e0/3 + X^2*b0*ex/2 - X^2*b1*d0*ex/2 - X^2*b1*d1*e0/2 - X^2*n1*p/2 + X*b0*e0 - X*b1*d0*e0 - 113*X*p/100) (-X^3*b1*d2*ex/6 + X^3*b1*ey/6 - X^2*b1*d1*ex/4 - X^2*b1*d1*ey/4 - X^2*b1*d2*e0/4 + X^2*n2*p/4 + X*b0*ey/2 - X*b1*d0*ey/2 - X*b1*d1*e0/2 - X*n1*p/2) (-X^2*b1*d2*ey/6 + X^2*b1*ex/6 - X*b1*d1*ey/3 + X*b1*e0/3) (X*b1*ey/4) Y using 1
  · funext Y; unfold Gp; ring
  · unfold Gphi; ring
theorem Gphi_deriv (e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X Y : ℝ) :
    HasDerivAt (fun X => Gphi e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X Y) (Gpsi e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X Y) X := by
  convert polyD (0) (Y^3*b1*ey - Y^2*b1*d1*ey + Y^2*b1*e0 + Y*b0*ey - Y*b1*d0*ey - Y*b1*d1*e0 - Y*n1*p + b0*e0 - b1*d0*e0 - 113*p/100) (-Y^2*b1*d2*ey/2 + Y^2*b1*ex/2 - Y*b1*d1*ex/2 - Y*b1*d1*ey/2 - Y*b1*d2*e0/2 + Y*n2*p/2 + b0*ex/2 - b1*d0*ex/2 - b1*d1*e0/2 - n1*p/2) (-Y*b1*d2*ex/3 + Y*b1*ey/3 - b1*d1*ex/3 + b1*e0/3) (b1*ex/4) X using 1
  · funext X; unfold Gphi; ring
  · unfold Gpsi; ring

set_option maxHeartbeats 1000000 in
theorem int_Gp (e0 ex ey b0 b1 p d0 d1 d2 n1 n2 : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ∫ q in Rect s r, Gpsi e0 ex ey b0 b1 p d0 d1 d2 n1 n2 q.1 q.2 = Gp e0 ex ey b0 b1 p d0 d1 d2 n1 n2 s r := by
  rw [mixed_integral (h := Gp e0 ex ey b0 b1 p d0 d1 d2 n1 n2) (φ := Gphi e0 ex ey b0 b1 p d0 d1 d2 n1 n2) hs hr
    (fun x _ y _ => Gp_deriv ..) (fun x _ y _ => Gphi_deriv ..)
    (fun x _ => Continuous.continuousOn (by unfold Gphi; fun_prop))
    (Continuous.continuousOn (by unfold Gpsi; fun_prop))]
  have z1 : ∀ X, Gp e0 ex ey b0 b1 p d0 d1 d2 n1 n2 X 0 = 0 := by intro X; unfold Gp; ring
  have z2 : ∀ Y, Gp e0 ex ey b0 b1 p d0 d1 d2 n1 n2 0 Y = 0 := by intro X; unfold Gp; ring
  rw [z1, z2, z1]; ring

section
variable {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
include hs hr

theorem int_Z {e0 ex ey : ℝ} : ∫ q in Rect s r, (e0 + ex * q.1 + ey * q.2) =
    s * r * (e0 + ex * (s / 2) + ey * (r / 2)) := by
  have := int_Gp e0 ex ey 1 0 0 0 0 0 0 0 hs hr
  have e : ∀ q : ℝ × ℝ, Gpsi e0 ex ey 1 0 0 0 0 0 0 0 q.1 q.2 = e0 + ex * q.1 + ey * q.2 := by
    intro q; unfold Gpsi; ring
  simp only [e] at this
  rw [this]; unfold Gp; ring

theorem int_ZD (a : ℝ) {e0 ex ey : ℝ} :
    ∫ q in Rect s r, (e0 + ex * q.1 + ey * q.2) * Dg a q.1 q.2 =
    Gp e0 ex ey 0 (-1) 0 (a * (2 - a) - 2 * a * (11 / 27) ^ 2) (2 * a * (11 / 27)) (2 * (1 - a)) 0 0 s r := by
  rw [← int_Gp _ _ _ _ _ _ _ _ _ _ _ hs hr]
  congr 1; funext q; unfold Gpsi Dg gramD; ring

theorem int_bil (c0 c1 c2 c3 : ℝ) : ∫ q in Rect s r, (c0 + c1 * q.1 + c2 * q.2 + c3 * (q.1 * q.2)) =
    s * r * (c0 + c1 * (s / 2) + c2 * (r / 2) + c3 * (s / 2 * (r / 2))) := by
  have := int_Gp (c0 - 1.13) c1 c2 1 0 (-1) 0 0 0 0 (-c3) hs hr
  have e : ∀ q : ℝ × ℝ, Gpsi (c0 - 1.13) c1 c2 1 0 (-1) 0 0 0 0 (-c3) q.1 q.2 =
      c0 + c1 * q.1 + c2 * q.2 + c3 * (q.1 * q.2) := by intro q; unfold Gpsi; ring
  simp only [e] at this
  rw [this]; unfold Gp; ring

theorem rect_iter {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Rect s r)) :
    ∫ p in Rect s r, f p = ∫ x in (0 : ℝ)..s, ∫ y in (0 : ℝ)..r, f (x, y) := by
  have i1 := rect_int hf
  unfold Rect at i1 ⊢
  rw [Measure.volume_eq_prod] at i1 ⊢
  rw [setIntegral_prod _ i1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr]

/-- scaling a rectangle to the unit square -/
theorem rect_scale {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Rect s r)) :
    ∫ p in Rect s r, f p = s * r * ∫ p in Rect 1 1, f (s * p.1, r * p.2) := by
  have hf' : ContinuousOn (fun p : ℝ × ℝ => f (s * p.1, r * p.2)) (Rect 1 1) := by
    apply hf.comp (Continuous.continuousOn (by fun_prop))
    intro p hp
    exact ⟨⟨mul_nonneg hs hp.1.1, mul_le_of_le_one_right hs hp.1.2⟩,
      ⟨mul_nonneg hr hp.2.1, mul_le_of_le_one_right hr hp.2.2⟩⟩
  rw [rect_iter hs hr hf, rect_iter zero_le_one zero_le_one hf']
  have a := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun x => ∫ y in (0 : ℝ)..r, f (x, y)) (c := s)
  have b := fun x => intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun y => f (s * x, y)) (c := r)
  simp only [mul_zero, mul_one] at a b
  rw [← a, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  simp only [b]
end
end KeplerHand.MixedSquare
