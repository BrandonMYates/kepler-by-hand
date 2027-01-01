module

public import KeplerHand.MixedSquare
public import KeplerHand.Trig

/-! Chapter 12: the statements of the text as printed. Nothing depends on this file.
`c = 1 - K = 16/27`, `a = 1 - T`. The names in the text are repeated in each docstring. -/

@[expose] public section

namespace KeplerHand.MixedSquare.Printed
open Real KeplerHand KeplerHand.MixedSquare
set_option linter.all false

/-- `D = 1 - T² - a(t²+v²) - T(t-v)²` -/
theorem D_form (t v T : ℝ) : gramD t v T = 1 - T ^ 2 - (1 - T) * (t ^ 2 + v ^ 2) - T * (t - v) ^ 2 := by
  unfold gramD; ring
/-- the variance over the squared mean for the densities `1`, `X`, `s-X` on `[0,s]`: `1/3, 1/8, 1/2` -/
theorem variances {s : ℝ} (hs : 0 < s) :
    (∫ x in (0:ℝ)..s, x ^ 2) / (∫ x in (0:ℝ)..s, (1:ℝ)) - ((∫ x in (0:ℝ)..s, x) / ∫ x in (0:ℝ)..s, (1:ℝ)) ^ 2 =
      ((∫ x in (0:ℝ)..s, x) / ∫ x in (0:ℝ)..s, (1:ℝ)) ^ 2 / 3 ∧
    (∫ x in (0:ℝ)..s, x ^ 3) / (∫ x in (0:ℝ)..s, x) - ((∫ x in (0:ℝ)..s, x ^ 2) / ∫ x in (0:ℝ)..s, x) ^ 2 =
      ((∫ x in (0:ℝ)..s, x ^ 2) / ∫ x in (0:ℝ)..s, x) ^ 2 / 8 ∧
    (∫ x in (0:ℝ)..s, (s * x ^ 2 - x ^ 3)) / (∫ x in (0:ℝ)..s, (s - x)) -
        ((∫ x in (0:ℝ)..s, (s * x - x ^ 2)) / ∫ x in (0:ℝ)..s, (s - x)) ^ 2 =
      ((∫ x in (0:ℝ)..s, (s * x - x ^ 2)) / ∫ x in (0:ℝ)..s, (s - x)) ^ 2 / 2 := by
  have i0 : ∫ x in (0:ℝ)..s, (1:ℝ) = s := by simp
  have i1 : ∫ x in (0:ℝ)..s, x = s ^ 2 / 2 := by rw [integral_id]; ring
  have i2 : ∫ x in (0:ℝ)..s, x ^ 2 = s ^ 3 / 3 := by rw [integral_pow]; norm_num
  have i3 : ∫ x in (0:ℝ)..s, x ^ 3 = s ^ 4 / 4 := by rw [integral_pow]; norm_num
  have ii : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => x ^ n) MeasureTheory.volume 0 s := fun n =>
    (continuous_pow n).intervalIntegrable _ _
  have id1 : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 s := continuous_id.intervalIntegrable _ _
  have j1 : ∫ x in (0:ℝ)..s, (s * x ^ 2 - x ^ 3) = s ^ 4 / 12 := by
    rw [intervalIntegral.integral_sub ((ii 2).const_mul s) (ii 3), intervalIntegral.integral_const_mul, i2, i3]; ring
  have j2 : ∫ x in (0:ℝ)..s, (s * x - x ^ 2) = s ^ 3 / 6 := by
    rw [intervalIntegral.integral_sub (id1.const_mul s) (ii 2), intervalIntegral.integral_const_mul, i1, i2]; ring
  have j3 : ∫ x in (0:ℝ)..s, (s - x) = s ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (by simp) id1, i1]; simp; ring
  rw [i0, i1, i2, i3, j1, j2, j3]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
/-- completing the square in one mean: `a(K-μ)² + κμ² ≥ aK² κ/(κ+a)`; `κ = 1/8, 1/3` give the two fractions -/
theorem square {a K μ κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) : a * K ^ 2 * (κ / (κ + a)) ≤ a * (K - μ) ^ 2 + κ * μ ^ 2 := by
  have : a * (K - μ) ^ 2 + κ * μ ^ 2 - a * K ^ 2 * (κ / (κ + a)) = (a * K - (κ + a) * μ) ^ 2 / (κ + a) := by
    field_simp; ring
  have : 0 ≤ (a * K - (κ + a) * μ) ^ 2 / (κ + a) := by positivity
  linarith
/-- the two printed bounds for `𝔼D`, from the means `μ, ν` and the variances `σ ≥ μ²/8`, `τ = ν²/3` -/
theorem mean_D {a μ ν σ τ : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hσ : μ ^ 2 / 8 ≤ σ) (hτ : τ = ν ^ 2 / 3) :
    1 - (1 - a) ^ 2 - a * (((11/27 - μ) ^ 2 + σ) + ((11/27 - ν) ^ 2 + τ)) - (1 - a) * ((μ - ν) ^ 2 + σ + τ) ≤
      1 - (1 - a) ^ 2 - a * (11/27) ^ 2 * (1 / (1 + 8 * a) + 1 / (1 + 3 * a)) ∧
    1 - (1 - a) ^ 2 - a * (11/27) ^ 2 * (1 / (1 + 8 * a) + 1 / (1 + 3 * a)) ≤ a * (2 - 0.6 * (11/27) ^ 2 - a) := by
  constructor
  · have s1 := square (K := 11/27) (μ := μ) ha (by norm_num : (0:ℝ) < 1/8)
    have s2 := square (K := 11/27) (μ := ν) ha (by norm_num : (0:ℝ) < 1/3)
    have e1 : (1/8 : ℝ) / (1/8 + a) = 1 / (1 + 8 * a) := by field_simp
    have e2 : (1/3 : ℝ) / (1/3 + a) = 1 / (1 + 3 * a) := by field_simp
    rw [e1] at s1; rw [e2] at s2
    have := mul_nonneg (by linarith : 0 ≤ 1 - a) (sq_nonneg (μ - ν))
    rw [hτ]; nlinarith
  · have f1 : 1 / 5 ≤ 1 / (1 + 8 * a) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have f2 : 2 / 5 ≤ 1 / (1 + 3 * a) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left (add_le_add f1 f2) (by positivity : 0 ≤ a * (11/27) ^ 2)
    norm_num at this ⊢; nlinarith
/-- `D³/a² ≤ 27(2-.6K²)⁴/256 < .85⁻²` -/
theorem cube_bound {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (h : D ≤ a * (2 - 0.6 * (11/27) ^ 2 - a)) :
    D ^ 3 / a ^ 2 ≤ 27 * (2 - 0.6 * (11/27) ^ 2) ^ 4 / 256 ∧ 27 * (2 - 0.6 * (11/27 : ℝ) ^ 2) ^ 4 / 256 < (0.85 ^ 2)⁻¹ := by
  refine ⟨?_, by norm_num⟩
  generalize 2 - 0.6 * (11/27 : ℝ) ^ 2 = c at *
  have h3 : D ^ 3 ≤ (a * (c - a)) ^ 3 := pow_le_pow_left₀ hD h 3
  rw [div_le_iff₀ (by positivity)]
  have e : 27 * c ^ 4 / 256 * a ^ 2 - (a * (c - a)) ^ 3 =
      a ^ 2 * ((c - 4 * a) ^ 2 * (27 * c ^ 2 - 40 * a * c + 16 * a ^ 2)) / 256 := by ring
  have : 0 ≤ 27 * c ^ 2 - 40 * a * c + 16 * a ^ 2 := by nlinarith [sq_nonneg (5 * c - 4 * a), sq_nonneg c]
  have : 0 ≤ a ^ 2 * ((c - 4 * a) ^ 2 * (27 * c ^ 2 - 40 * a * c + 16 * a ^ 2)) / 256 := by positivity
  linarith
/-- equal corner dots `t = v`, `t² ≤ K²`: `Ω⁻² = D³/a² ≥ a(1+T-2K²)³`, with `Ω < 1.13` at both ends -/
theorem equal_dots {t T : ℝ} (hT : T < 1) (hT0 : 1/2 ≤ T) (ht : t ^ 2 ≤ (11/27) ^ 2) :
    (1 - T) * (1 + T - 2 * (11/27) ^ 2) ^ 3 ≤ gramD t t T ^ 3 / (1 - T) ^ 2 ∧
    1 < 1.13 ^ 2 * ((1 - 0.5) * (1 + 0.5 - 2 * (11/27) ^ 2) ^ 3 : ℝ) ∧
    1 < 1.13 ^ 2 * ((1 - 0.63) * (1 + 0.63 - 2 * (11/27) ^ 2) ^ 3 : ℝ) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have ha : 0 < 1 - T := by linarith
  have e : gramD t t T = (1 - T) * (1 + T - 2 * t ^ 2) := by unfold gramD; ring
  rw [e, mul_pow, show ((1 - T) ^ 3 * (1 + T - 2 * t ^ 2) ^ 3) / (1 - T) ^ 2 = (1 - T) * (1 + T - 2 * t ^ 2) ^ 3 by
    field_simp]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num at *; linarith) (by linarith) 3) ha.le
/-- unequal corners: the printed `D`, `3a(T+.207K) > D`, and `Ω < 2.4` at `T = .63` -/
theorem unequal_dots {T : ℝ} (h0 : 1/2 ≤ T) (h1 : T ≤ 0.63) :
    gramD (11/27) (-0.207) T = 1 - T ^ 2 - (11/27) ^ 2 - 0.207 ^ 2 - 2 * 0.207 * (11/27) * T ∧
    gramD (11/27) (-0.207) T < 3 * (1 - T) * (T + 0.207 * (11/27)) ∧
    0.37 ^ 2 < 2.4 ^ 2 * gramD (11/27) (-0.207) 0.63 ^ 3 := by
  refine ⟨by unfold gramD; ring, ?_, by norm_num [gramD]⟩
  unfold gramD; norm_num at *; nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]
/-- `Ω = aD^{-3/2}` increases with `T`: its square `a²/D³` has derivative `2a(3a(T+.207K) - D)/D⁴` -/
theorem omega_mono {T : ℝ} (hD : gramD (11/27) (-0.207) T ≠ 0) :
    HasDerivAt (fun T => (1 - T) ^ 2 / gramD (11/27) (-0.207) T ^ 3)
      (2 * (1 - T) * (3 * (1 - T) * (T + 0.207 * (11/27)) - gramD (11/27) (-0.207) T) / gramD (11/27) (-0.207) T ^ 4) T := by
  have i := hasDerivAt_id' T
  have dD : HasDerivAt (fun T => gramD (11/27) (-0.207) T) (-2 * (T + 0.207 * (11/27))) T := by
    refine ((((i.const_mul (2 * (11/27) * (-0.207))).const_add 1).sub_const ((11/27) ^ 2)).sub_const ((-0.207)^2)
      |>.sub (hasDerivAt_pow 2 T)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · norm_num; ring
    · exact Filter.Eventually.of_forall fun x => by simp [gramD]
  refine (((i.const_sub 1).pow 2).div (dD.pow 3) (pow_ne_zero 3 hD)).congr_deriv ?_
  simp only [Pi.pow_apply]; norm_num
  generalize gramD (11/27) (-(207/1000)) T = D at *
  field_simp; ring

/-- `L = W₁+2s₁+(w₂-w₁-s₁)/a`, `N = W₁+W₂-L` -/
theorem L_N {w₁ w₂ s₁ u : ℝ} (h : u < 1) :
    (w₂ - (1 + u) / 2 * (w₁ + s₁ * u)) / ((1 - u) / 2) = (w₁ + s₁ * u) + 2 * s₁ + (w₂ - w₁ - s₁) / ((1 - u) / 2) ∧
    ((w₁ + s₁ * u) - (1 + u) / 2 * w₂) / ((1 - u) / 2) =
      (w₁ + s₁ * u) + w₂ - (w₂ - (1 + u) / 2 * (w₁ + s₁ * u)) / ((1 - u) / 2) := by
  have : 1 - u ≠ 0 := by linarith
  constructor <;> field_simp <;> ring
/-- the chord of `1/a` between `a = .5` and `a = .37` exceeds it by at most `.13²/(4·.5·.37²) < .062` -/
theorem chord_a {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    (1 - l) * (1 / 0.5) + l * (1 / 0.37) - 1 / (0.5 - 0.13 * l) ≤ 0.13 ^ 2 / (4 * 0.5 * 0.37 ^ 2) ∧
      (0.13 ^ 2 / (4 * 0.5 * 0.37 ^ 2) : ℝ) < 0.062 := by
  refine ⟨?_, by norm_num⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 0.5 - 0.13 * l := ⟨_, rfl⟩
  have ha : 37/100 ≤ x := by rw [hx]; norm_num at *; linarith
  have ha0 : 0 < x := by linarith
  have hl : l = (0.5 - x) / 0.13 := by rw [hx]; norm_num
  rw [← hx]
  have e : (1 - l) * (1 / 0.5) + l * (1 / 0.37) - 1 / x = l * (1 - l) * 0.13 ^ 2 / (0.5 * 0.37 * x) := by
    rw [hl]; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : l * (1 - l) ≤ 1/4 := by nlinarith [sq_nonneg (l - 1/2)]
  norm_num; nlinarith

/-- the sign used for `H` increasing in `s` -/
theorem H_sign {a s r : ℝ} (ha : 0.37 ≤ a) (hs : 0 ≤ s) (hr : 0 ≤ r) (hr' : r ≤ mm) :
    16/27 + √(16/27 * (16/27 + r)) < 2 * (16/27) + a + s := by
  have : √(16/27 * (16/27 + r)) < 16/27 + 0.37 := by
    rw [sqrt_lt' (by norm_num)]; unfold mm at hr'; norm_num at *; nlinarith
  linarith
/-- `H(s,r)` with the printed root `√(c(c+r))` and the printed `M` -/
theorem H_print {l s r : ℝ} (hl : l ≤ 1) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    H l s r = (1 - ((1 - 0.26 * l) / 2 - s) / (16/27 + √(16/27 * (16/27 + r)))) / MM (0.26 * l) s r := by
  unfold H MM
  rw [sqrt_mul (by norm_num), sqrt_mul (by norm_num at *; nlinarith), sqrt_mul (by norm_num at *; linarith)]
  ring

/-- the lower bound for the angle part, as a function of `C, L, N` -/
noncomputable def low (s r C L N : ℝ) : ℝ :=
  0.85 * (C + (L * s + N * r) / 2) + 0.95 * min 0 (C - mm * (max (-L) 0 + max (-N) 0))
theorem mm_pos : 0 < mm := by unfold mm; norm_num
/-- nondecreasing in `C, L, N` -/
theorem low_mono {s r C L N C' L' N' : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hC : C ≤ C') (hL : L ≤ L') (hN : N ≤ N') :
    low s r C L N ≤ low s r C' L' N' := by
  unfold low
  have a1 : max (-L') 0 ≤ max (-L) 0 := max_le_max (by linarith) le_rfl
  have a2 : max (-N') 0 ≤ max (-N) 0 := max_le_max (by linarith) le_rfl
  have a3 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) mm_pos.le
  have a4 : min 0 (C - mm * (max (-L) 0 + max (-N) 0)) ≤ min 0 (C' - mm * (max (-L') 0 + max (-N') 0)) :=
    min_le_min le_rfl (by linarith)
  have a5 := mul_le_mul_of_nonneg_right hL hs
  have a6 := mul_le_mul_of_nonneg_right hN hr
  linarith
/-- jointly concave in `(C, L, N)` -/
theorem low_concave {s r θ C L N C' L' N' : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * low s r C L N + θ * low s r C' L' N' ≤
      low s r ((1 - θ) * C + θ * C') ((1 - θ) * L + θ * L') ((1 - θ) * N + θ * N') := by
  have h1' : 0 ≤ 1 - θ := by linarith
  have p : ∀ x y : ℝ, max (-((1 - θ) * x + θ * y)) 0 ≤ (1 - θ) * max (-x) 0 + θ * max (-y) 0 := fun x y => by
    have a := mul_le_mul_of_nonneg_left (le_max_left (-x) 0) h1'
    have b := mul_le_mul_of_nonneg_left (le_max_left (-y) 0) h0
    exact max_le (by linarith) (by have := le_max_right (-x) 0; have := le_max_right (-y) 0; positivity)
  have q := mul_le_mul_of_nonneg_left (add_le_add (p L L') (p N N')) mm_pos.le
  have m : (1 - θ) * min 0 (C - mm * (max (-L) 0 + max (-N) 0)) + θ * min 0 (C' - mm * (max (-L') 0 + max (-N') 0)) ≤
      min 0 ((1 - θ) * C + θ * C' - mm * (max (-((1 - θ) * L + θ * L')) 0 + max (-((1 - θ) * N + θ * N')) 0)) := by
    have a1 := mul_le_mul_of_nonneg_left (min_le_left 0 (C - mm * (max (-L) 0 + max (-N) 0))) h1'
    have a2 := mul_le_mul_of_nonneg_left (min_le_right 0 (C - mm * (max (-L) 0 + max (-N) 0))) h1'
    have b1 := mul_le_mul_of_nonneg_left (min_le_left 0 (C' - mm * (max (-L') 0 + max (-N') 0))) h0
    have b2 := mul_le_mul_of_nonneg_left (min_le_right 0 (C' - mm * (max (-L') 0 + max (-N') 0))) h0
    exact le_min (by linarith) (by linarith)
  unfold low; linarith
/-- `B(s,r,u)` is this bound with the reduced `L, N`, less the two edge terms -/
theorem B_eq (w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u s r : ℝ) : mB w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u s r =
    low s r (mC w₁ w₂ w₃ s₁ u) (mL w₁ w₂ s₁ s₂ u) (mN w₁ w₂ s₁ u) - A₁ * s * (J - I * r) - A₂ * r * (J - I * s) := rfl
/-- at either endpoint `B` is affine in each gap separately -/
theorem B_affine (w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u s s' r r' θ : ℝ) :
    mB w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u ((1 - θ) * s + θ * s') r =
      (1 - θ) * mB w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u s r + θ * mB w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u s' r ∧
    mB w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u s ((1 - θ) * r + θ * r') =
      (1 - θ) * mB w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u s r + θ * mB w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u s r' := by
  unfold mB; constructor <;> ring

end KeplerHand.MixedSquare.Printed
