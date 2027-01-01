module

public import KeplerHand.Cons.ExposedB

/-! Lemma 24.1: the area of a right triangle, `∫₀ˢ (1 - cos R(ψ)) dψ` with `cot R(ψ) = c cos ψ`,
`c = cot h`, and the bound `κ t + ε(t)` for a sector. -/

@[expose] public section

open Real Set MeasureTheory
namespace KeplerHand.Cons.Exposed
noncomputable section

theorem one_add_pos (c : ℝ) : 0 < 1 + c ^ 2 := by positivity

theorem F_continuous : Continuous F := by
  unfold F
  exact continuous_const.sub (continuous_id.div (by fun_prop)
    fun c => (Real.sqrt_pos.2 (one_add_pos c)).ne')

/-- `1 - cos R` decreases in `cot R` -/
theorem F_anti : Antitone F := by
  intro x y h
  have hx := Real.sqrt_pos.2 (one_add_pos x)
  have hy := Real.sqrt_pos.2 (one_add_pos y)
  have sx := Real.sq_sqrt (one_add_pos x).le
  have sy := Real.sq_sqrt (one_add_pos y).le
  have : x / √(1 + x ^ 2) ≤ y / √(1 + y ^ 2) := by
    rw [← Real.sin_arctan, ← Real.sin_arctan]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_lt_arctan x).le
      (Real.arctan_lt_pi_div_two y).le (Real.arctan_mono h)
  unfold F; linarith

/-- area of the right triangle with leg `h`, `cot h = c`, and angle `s` between leg and hypotenuse -/
def T (c s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, F (c * cos x)

theorem Fc_continuous (c : ℝ) : Continuous fun x => F (c * cos x) :=
  F_continuous.comp (by fun_prop)

theorem T_eq (c s : ℝ) : T c s = s - arcsin (c / √(1 + c ^ 2) * sin s) := by
  have hp := one_add_pos c
  have hs := Real.sqrt_pos.2 hp
  have hq := Real.sq_sqrt hp.le
  have hk : (c / √(1 + c ^ 2)) ^ 2 < 1 := by
    rw [div_pow, hq, div_lt_one hp]; linarith
  have hd : ∀ x ∈ uIcc 0 s, HasDerivAt (fun x => x - arcsin (c / √(1 + c ^ 2) * sin x))
      (F (c * cos x)) x := by
    intro x _
    have hlt : (c / √(1 + c ^ 2) * sin x) ^ 2 < 1 := by
      rw [mul_pow]; nlinarith [Real.sin_sq_le_one x, sq_nonneg (c / √(1 + c ^ 2)), sq_nonneg (sin x)]
    have h1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)
    have h2 := (hasDerivAt_id x).sub (HasDerivAt.scomp x (Real.hasDerivAt_arcsin h1.1.ne' h1.2.ne)
      ((Real.hasDerivAt_sin x).const_mul (c / √(1 + c ^ 2))))
    refine h2.congr_deriv ?_
    have e : √(1 - (c / √(1 + c ^ 2) * sin x) ^ 2) = √(1 + (c * cos x) ^ 2) / √(1 + c ^ 2) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      rw [mul_pow, div_pow, hq]; field_simp
      linear_combination (-c ^ 2) * Real.sin_sq_add_cos_sq x
    have h3 := Real.sqrt_pos.2 (one_add_pos (c * cos x))
    rw [e, F, smul_eq_mul]; field_simp
  rw [T, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Fc_continuous c).intervalIntegrable _ _)]
  simp

/-- the area increases with the leg `h` -/
theorem T_anti {c c' s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ π / 2) (h : c ≤ c') : T c' s ≤ T c s := by
  refine intervalIntegral.integral_mono_on h0 ((Fc_continuous _).intervalIntegrable _ _)
    ((Fc_continuous _).intervalIntegrable _ _) fun x hx => F_anti ?_
  have : 0 ≤ cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  gcongr

/-- the triangle with hypotenuse `ρ₀` and angle `t` has area `b(t)` -/
theorem T_b {s : ℝ} (h0 : 0 ≤ s) (h1 : s < π / 2) : T (√2 / cos s) s = bfun s := by
  have hc : 0 < cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  rw [T_eq, bfun, Real.arctan_eq_arcsin]
  congr 2
  have e2 : √(1 + (√(2 / 3) * tan s) ^ 2) = √(1 + (√2 / cos s) ^ 2) / √3 := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    rw [mul_pow, sqrt23, div_pow, Real.sq_sqrt (by norm_num), Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination 2 * Real.sin_sq_add_cos_sq s
  have h3 : 0 < √3 := by positivity
  have h4 := Real.sqrt_pos.2 (one_add_pos (√2 / cos s))
  rw [e2, Real.sqrt_div (by norm_num), Real.tan_eq_sin_div_cos]
  field_simp

theorem sqrt3_cos : √2 / cos rho0 = √3 := by
  rw [cos_rho0, ← Real.sqrt_div (by norm_num)]; norm_num

/-- the triangle with leg `π/6` has hypotenuse `ρ₀` at `t = ρ₀`, and area `b(ρ₀)` -/
theorem T_sqrt3 : T √3 rho0 = bfun rho0 := by rw [← sqrt3_cos, T_b rho0_pos.le rho0_lt]

/-- A sector that is a right triangle with leg `h ≥ π/6` (`c = cot h ≤ √3`) and hypotenuse
`ρ ≥ ρ₀` (`cot ρ = c cos t ≤ √2`) has area at least `κ t + ε(t)`. -/
theorem sector_tri {c t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 2) (hc : c ≤ √3)
    (hr : c * cos t ≤ √2) : kap * t + eps t ≤ T c t := by
  have hcos : 0 < cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  rcases le_total t rho0 with h | h
  · rw [kap_eps_small h0 h, ← T_b h0 h1]
    exact T_anti h0 h1.le ((le_div_iff₀ hcos).2 hr)
  · refine (kap_eps_le' h).trans (le_trans ?_ (T_anti h0 h1.le hc))
    rw [← T_sqrt3, T, T, ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := rho0) (c := t)
      ((Fc_continuous _).intervalIntegrable _ _) ((Fc_continuous _).intervalIntegrable _ _)]
    have : ∫ x in rho0..t, (1 - cos rho0) ≤ ∫ x in rho0..t, F (√3 * cos x) := by
      refine intervalIntegral.integral_mono_on h (by simp)
        ((Fc_continuous _).intervalIntegrable _ _) fun x hx => ?_
      rw [← F_sqrt2]
      apply F_anti
      have : cos x ≤ cos rho0 := Real.cos_le_cos_of_nonneg_of_le_pi rho0_pos.le
        (by linarith [hx.2, Real.pi_pos]) hx.1
      have h3 : √3 * cos rho0 = √2 := by
        rw [← sqrt3_cos]; field_simp [show cos rho0 ≠ 0 by rw [cos_rho0]; positivity]
      rw [← h3]; gcongr
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

end
end KeplerHand.Cons.Exposed
