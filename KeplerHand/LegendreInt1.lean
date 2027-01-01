module

public import KeplerHand.Contracts.Legendre

/-! "Why the Legendre matrices are positive semidefinite", part 1: the circle average
`H_v(y)` of `((v+ib)·y)^j` over unit `b ⊥ v`. It satisfies the Legendre recurrence, and it is
a homogeneous harmonic polynomial. -/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped BigOperators

namespace KeplerHand
namespace LegendreInt

/-- The homogeneous Legendre recurrence, in any commutative `ℝ`-algebra: `t` stands for `v·y`
and `r` for `|y|²`. -/
noncomputable def sol {R : Type*} [CommRing R] [Algebra ℝ R] : ℕ → R → R → R
  | 0, _, _ => 1
  | 1, t, _ => t
  | j + 2, t, r => ((j : ℝ) + 2)⁻¹ •
      ((2 * (j : ℝ) + 3) • (t * sol (j + 1) t r) - ((j : ℝ) + 1) • (r * sol j t r))

theorem map_sol {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    (f : R →ₐ[ℝ] S) (t r : R) : ∀ j, f (sol j t r) = sol j (f t) (f r)
  | 0 => by simp [sol]
  | 1 => by simp [sol]
  | j + 2 => by simp only [sol, map_smul, map_sub, map_mul, map_sol f t r (j + 1), map_sol f t r j]

theorem sol_one (t : ℝ) : ∀ j, sol j t 1 = legP j t
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    simp only [sol, legP, sol_one t (j + 1), sol_one t j, smul_eq_mul]
    field_simp

theorem legP_one : ∀ j, legP j 1 = 1
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    have : (j : ℝ) + 2 ≠ 0 := by positivity
    simp only [legP, legP_one (j + 1), legP_one j]
    field_simp; ring

/-! ### The circle average and its recurrence -/

/-- `z(θ) = t + i (p cos θ + q sin θ)`. -/
noncomputable def zc (t p q θ : ℝ) : ℂ :=
  (t : ℂ) + Complex.I * ((p * Real.cos θ + q * Real.sin θ : ℝ) : ℂ)

theorem continuous_zc (t p q : ℝ) : Continuous (zc t p q) := by unfold zc; fun_prop

/-- The average of `z^j` over a period. -/
noncomputable def cavg (j : ℕ) (t p q : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), zc t p q θ ^ j

/-- Integrating the derivative of (`sin θ`)`· z^(j+1)` over a period. For general `p, q` the
place of `s sin θ` is taken by `p sin θ - q cos θ`. -/
theorem cavg_rec (j : ℕ) (t p q : ℝ) :
    ((j : ℂ) + 2) * cavg (j + 2) t p q =
      (2 * (j : ℂ) + 3) * t * cavg (j + 1) t p q
        - ((j : ℂ) + 1) * (t ^ 2 + p ^ 2 + q ^ 2 : ℝ) * cavg j t p q := by
  have hw : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => ((p * Real.cos θ + q * Real.sin θ : ℝ) : ℂ))
      ((-p * Real.sin θ + q * Real.cos θ : ℝ) : ℂ) θ := fun θ => by
    apply HasDerivAt.ofReal_comp
    convert ((Real.hasDerivAt_cos θ).const_mul p).add ((Real.hasDerivAt_sin θ).const_mul q)
      using 1
    ring
  have hw' : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => ((-p * Real.sin θ + q * Real.cos θ : ℝ) : ℂ))
      ((-(p * Real.cos θ + q * Real.sin θ) : ℝ) : ℂ) θ := fun θ => by
    apply HasDerivAt.ofReal_comp
    convert ((Real.hasDerivAt_sin θ).const_mul (-p)).add ((Real.hasDerivAt_cos θ).const_mul q)
      using 1
    ring
  have hd : ∀ θ : ℝ, HasDerivAt
      (fun θ : ℝ => Complex.I * (((-p * Real.sin θ + q * Real.cos θ : ℝ) : ℂ)
        * zc t p q θ ^ (j + 1)))
      (-((j : ℂ) + 2) * zc t p q θ ^ (j + 2) + (2 * (j : ℂ) + 3) * t * zc t p q θ ^ (j + 1)
        - ((j : ℂ) + 1) * (t ^ 2 + p ^ 2 + q ^ 2 : ℝ) * zc t p q θ ^ j) θ := fun θ => by
    have hz : HasDerivAt (zc t p q)
        (Complex.I * ((-p * Real.sin θ + q * Real.cos θ : ℝ) : ℂ)) θ :=
      ((hw θ).const_mul Complex.I).const_add _
    have hzp : HasDerivAt (fun θ => zc t p q θ ^ (j + 1)) (((j : ℂ) + 1) * zc t p q θ ^ j *
        (Complex.I * ((-p * Real.sin θ + q * Real.cos θ : ℝ) : ℂ))) θ := by
      simpa using hz.fun_pow (j + 1)
    refine (((hw' θ).mul hzp).const_mul Complex.I).congr_deriv ?_
    have hcs : Complex.sin θ ^ 2 + Complex.cos θ ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
    have hzz : zc t p q θ = (t : ℂ) + Complex.I * (p * Complex.cos θ + q * Complex.sin θ) := by
      simp [zc]
    generalize hZ : zc t p q θ ^ j = Z
    have e1 : zc t p q θ ^ (j + 1) = Z * zc t p q θ := by rw [pow_succ, hZ]
    have e2 : zc t p q θ ^ (j + 2) = Z * zc t p q θ ^ 2 := by rw [pow_add, hZ]
    rw [e1, e2, hzz]
    push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    generalize Complex.I = I at *
    linear_combination ((j : ℂ) + 1) * Z * ((p ^ 2 + q ^ 2) * hI + I ^ 2 * (p ^ 2 + q ^ 2) * hcs)
  have hc : ∀ k, Continuous fun θ => zc t p q θ ^ k := fun k => (continuous_zc t p q).pow k
  have hi : ∀ k, IntervalIntegrable (fun θ => zc t p q θ ^ k) volume 0 (2 * Real.pi) :=
    fun k => (hc k).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun θ _ => hd θ) (by
      apply Continuous.intervalIntegrable
      exact (((continuous_const.mul (hc _)).add (continuous_const.mul (hc _))).sub
        (continuous_const.mul (hc _))))
  rw [intervalIntegral.integral_sub (((hi _).const_mul _).add ((hi _).const_mul _))
    ((hi _).const_mul _), intervalIntegral.integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have h0 : zc t p q (2 * Real.pi) = zc t p q 0 := by simp [zc]
  rw [h0, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, sub_self] at h
  unfold cavg
  linear_combination -(2 * Real.pi : ℂ)⁻¹ * h

theorem cavg_zero (t p q : ℝ) : cavg 0 t p q = 1 := by
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [cavg]; field_simp

theorem cavg_one (t p q : ℝ) : cavg 1 t p q = t := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : ∫ θ in (0 : ℝ)..(2 * Real.pi), (p * Real.cos θ + q * Real.sin θ) = 0 := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ => p * Real.cos θ).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ => q * Real.sin θ).intervalIntegrable _ _)]
    simp
  have h3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((p * Real.cos θ + q * Real.sin θ : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal, h, Complex.ofReal_zero]
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), zc t p q θ = (2 * Real.pi : ℂ) * t := by
    unfold zc
    rw [intervalIntegral.integral_add (by simp)
      ((by fun_prop : Continuous fun θ : ℝ =>
        Complex.I * ((p * Real.cos θ + q * Real.sin θ : ℝ) : ℂ)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, h3]
    simp
  simp only [cavg, pow_one, h2]
  field_simp

/-- The average satisfies the Legendre recurrence, so it is the solid Legendre polynomial. -/
theorem cavg_eq (t p q : ℝ) : ∀ j, cavg j t p q = ((sol j t (t ^ 2 + p ^ 2 + q ^ 2) : ℝ) : ℂ)
  | 0 => by simp [cavg_zero, sol]
  | 1 => by simp [cavg_one, sol]
  | j + 2 => by
    have h := cavg_rec j t p q
    rw [cavg_eq t p q (j + 1), cavg_eq t p q j] at h
    have : (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (by positivity : (j : ℝ) + 2 ≠ 0)
    apply mul_left_cancel₀ this
    rw [h, sol]
    simp only [smul_eq_mul]
    push_cast
    field_simp

/-- `H_v(y)`: the average of `((v + i b)·y)^j` over the unit circle `b = cos θ a₁ + sin θ a₂`,
where `v, a₁, a₂` is an orthonormal frame. -/
noncomputable def H (j : ℕ) (v a₁ a₂ y : V3) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (((inner ℝ v y : ℝ) : ℂ)
      + Complex.I * ((inner ℝ (Real.cos θ • a₁ + Real.sin θ • a₂) y : ℝ) : ℂ)) ^ j

theorem H_eq_cavg (j : ℕ) (v a₁ a₂ y : V3) :
    H j v a₁ a₂ y = cavg j (inner ℝ v y) (inner ℝ a₁ y) (inner ℝ a₂ y) := by
  unfold H cavg zc
  simp only [inner_add_left, real_inner_smul_left, mul_comm]

theorem H_eq_sol (j : ℕ) (b : OrthonormalBasis (Fin 3) ℝ V3) (y : V3) :
    H j (b 2) (b 0) (b 1) y = ((sol j (inner ℝ (b 2) y) (‖y‖ ^ 2) : ℝ) : ℂ) := by
  rw [H_eq_cavg, cavg_eq, ← b.sum_sq_norm_inner_right y]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  congr 2; ring

/-- `H_v(y) = P_j(v·y)` on the unit sphere. -/
theorem H_eq_legP (j : ℕ) (b : OrthonormalBasis (Fin 3) ℝ V3) (y : V3) (hy : ‖y‖ = 1) :
    H j (b 2) (b 0) (b 1) y = ((legP j (inner ℝ (b 2) y) : ℝ) : ℂ) := by
  rw [H_eq_sol, hy, one_pow, sol_one]

/-! ### Polynomials with averaged coefficients -/

section Poly
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The Laplacian on polynomials. -/
noncomputable def lap (p : MvPolynomial (Fin 3) A) : MvPolynomial (Fin 3) A :=
  ∑ i, pderiv i (pderiv i p)

/-- Apply an `ℝ`-linear functional (an integral) to every coefficient. -/
noncomputable def avg (L : A →ₗ[ℝ] ℝ) (p : MvPolynomial (Fin 3) A) : MvPolynomial (Fin 3) ℝ :=
  ∑ m ∈ p.support, monomial m (L (p.coeff m))

theorem coeff_avg (L : A →ₗ[ℝ] ℝ) (p : MvPolynomial (Fin 3) A) (m : Fin 3 →₀ ℕ) :
    (avg L p).coeff m = L (p.coeff m) := by
  classical
  simp only [avg, coeff_sum, coeff_monomial, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem pderiv_avg (L : A →ₗ[ℝ] ℝ) (p : MvPolynomial (Fin 3) A) (i : Fin 3) :
    pderiv i (avg L p) = avg L (pderiv i p) := by
  ext m
  rw [coeff_avg, coeff_pderiv, coeff_pderiv, coeff_avg]
  have : p.coeff (m + Finsupp.single i 1) * ((m i : A) + 1)
      = ((m i : ℝ) + 1) • p.coeff (m + Finsupp.single i 1) := by
    rw [Algebra.smul_def]; simp [mul_comm]
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem lap_avg (L : A →ₗ[ℝ] ℝ) (p : MvPolynomial (Fin 3) A) : lap (avg L p) = avg L (lap p) := by
  ext m
  rw [coeff_avg]
  simp only [lap, pderiv_avg, coeff_sum, coeff_avg, map_sum]

theorem avg_homog (L : A →ₗ[ℝ] ℝ) {p : MvPolynomial (Fin 3) A} {j : ℕ} (h : p.IsHomogeneous j) :
    (avg L p).IsHomogeneous j := by
  intro m hm
  rw [coeff_avg] at hm
  exact h (fun h0 => hm (by rw [h0, map_zero]))

theorem eval_avg (L : A →ₗ[ℝ] ℝ) (p : MvPolynomial (Fin 3) A) (y : Fin 3 → ℝ) :
    eval y (avg L p) = L (eval (fun i => algebraMap ℝ A (y i)) p) := by
  rw [avg, map_sum, eval_eq', map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : p.coeff m * ∏ i, algebraMap ℝ A (y i) ^ m i = (∏ i, y i ^ m i) • p.coeff m := by
    rw [Algebra.smul_def, map_prod]; simp [mul_comm]
  rw [this, map_smul, eval_monomial, smul_eq_mul, mul_comm]
  simp [Finsupp.prod_fintype]

/-- A power of a linear form with isotropic coefficient vector is harmonic. -/
theorem lap_pow (c : Fin 3 → A) (hc : ∑ i, c i ^ 2 = 0) (j : ℕ) :
    lap ((∑ i, C (c i) * X i : MvPolynomial (Fin 3) A) ^ j) = 0 := by
  have hd : ∀ i, pderiv i (∑ i, C (c i) * X i : MvPolynomial (Fin 3) A) = C (c i) := by
    intro i
    simp only [map_sum, Derivation.leibniz, pderiv_C, pderiv_X, smul_zero, add_zero, smul_eq_mul]
    fin_cases i <;> simp [Fin.sum_univ_three]
  have h2 : ∀ i, pderiv i (pderiv i ((∑ i, C (c i) * X i : MvPolynomial (Fin 3) A) ^ j))
      = ((j : MvPolynomial (Fin 3) A) * ((j - 1 : ℕ) : MvPolynomial (Fin 3) A)
        * (∑ i, C (c i) * X i) ^ (j - 1 - 1)) * C (c i ^ 2) := by
    intro i
    simp only [Derivation.leibniz_pow, hd, map_nsmul, Derivation.leibniz, smul_eq_mul,
      pderiv_C, nsmul_eq_mul, map_pow, Derivation.map_natCast]
    ring
  simp only [lap, h2, ← Finset.mul_sum, ← map_sum, hc, map_zero, mul_zero]

end Poly

/-- `Re` of the average over a period, as a functional on continuous functions of `θ`. -/
noncomputable def circL : C(ℝ, ℂ) →ₗ[ℝ] ℝ where
  toFun f := ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ).re
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    rw [intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
      (g.continuous.intervalIntegrable _ _), mul_add, Complex.add_re]
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, intervalIntegral.integral_smul, RingHom.id_apply,
      mul_smul_comm, Complex.smul_re]

/-- The coordinates of `v + i b(θ)`. -/
noncomputable def vib (v a₁ a₂ : V3) (i : Fin 3) : C(ℝ, ℂ) where
  toFun θ := (v i : ℂ) + Complex.I * ((a₁ i * Real.cos θ + a₂ i * Real.sin θ : ℝ) : ℂ)
  continuous_toFun := by fun_prop

/-- `H_v` as a polynomial in `y`: the average of the polynomials `((v+ib)·y)^j`. -/
noncomputable def Hpoly (j : ℕ) (v a₁ a₂ : V3) : MvPolynomial (Fin 3) ℝ :=
  avg circL ((∑ i, C (vib v a₁ a₂ i) * X i) ^ j)

theorem inner_V3 (x y : V3) : (inner ℝ x y : ℝ) = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem eval_Hpoly (j : ℕ) (v a₁ a₂ y : V3) :
    eval (fun i => y i) (Hpoly j v a₁ a₂) = (H j v a₁ a₂ y).re := by
  rw [Hpoly, eval_avg, H_eq_cavg]
  simp only [circL, LinearMap.coe_mk, AddHom.coe_mk, cavg]
  congr 3
  ext θ
  simp only [map_pow, map_sum, map_mul, eval_C, eval_X, ContinuousMap.pow_apply,
    Fin.sum_univ_three, ContinuousMap.add_apply, ContinuousMap.mul_apply, inner_V3, zc, vib,
    ContinuousMap.coe_mk, ContinuousMap.algebraMap_apply]
  congr 1
  simp
  ring

/-- `(v + i b)·(v + i b) = 0`. -/
theorem vib_isotropic (b : OrthonormalBasis (Fin 3) ℝ V3) :
    ∑ i, vib (b 2) (b 0) (b 1) i ^ 2 = 0 := by
  have h : ∀ i k, (inner ℝ (b i) (b k) : ℝ) = if i = k then 1 else 0 := fun i k =>
    b.inner_eq_ite i k
  have h00 := h 0 0; have h11 := h 1 1; have h22 := h 2 2
  have h01 := h 0 1; have h02 := h 0 2; have h12 := h 1 2
  simp only [inner_V3] at h00 h11 h22 h01 h02 h12
  simp at h00 h11 h22 h01 h02 h12
  ext θ
  have hcs := Real.sin_sq_add_cos_sq θ
  apply Complex.ext
  · simp [vib, Fin.sum_univ_three, pow_two, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    linear_combination h22 - (Real.cos θ)^2 * h00 - (Real.sin θ)^2 * h11
      - 2 * Real.cos θ * Real.sin θ * h01 - hcs
  · simp [vib, Fin.sum_univ_three, pow_two, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    linear_combination 2 * Real.cos θ * h02 + 2 * Real.sin θ * h12

/-- `H_v` is harmonic. -/
theorem lap_Hpoly (j : ℕ) (b : OrthonormalBasis (Fin 3) ℝ V3) :
    lap (Hpoly j (b 2) (b 0) (b 1)) = 0 := by
  rw [Hpoly, lap_avg, lap_pow _ (vib_isotropic b)]
  simp [avg]

/-- `H_v` is homogeneous of degree `j`. -/
theorem Hpoly_homog (j : ℕ) (v a₁ a₂ : V3) : (Hpoly j v a₁ a₂).IsHomogeneous j := by
  apply avg_homog
  have : (∑ i, C (vib v a₁ a₂ i) * X i : MvPolynomial (Fin 3) C(ℝ, ℂ)).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro i _
    simpa using (isHomogeneous_C _ (vib v a₁ a₂ i)).mul (isHomogeneous_X _ i)
  simpa using this.pow j

end LegendreInt
end KeplerHand
