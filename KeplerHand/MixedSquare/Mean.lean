module

public import KeplerHand.Contracts.MixedSquare
public import KeplerHand.Contracts.Trig

/-! Chapter 12 (`MixedSquare.tex`), "A weighted mean": pointwise material.

* `tangent`, `cube_convex`: convexity of `D^{-3/2}`; the first is Jensen's inequality before averaging.
* `Dg_concave`, `Dg_pos`: `D` is concave in each gap, `D > 0` by the corners.
* `equal_corner`, `corner00`, `corner11`: `Ω < 1.13` at equal corners, by log-concavity in `T`.
* `corner01`: `Ω < 2.4` at unequal corners, by monotonicity in `T`.
* `mean_core`: the display `𝔼 D ≤ … ≤ a(2 - .6K² - a)`, given the two variances.
* `kap_ge`: `(𝔼D)³/a² ≤ 27(2-.6K²)⁴/256 < .85⁻²`. -/

@[expose] public section

namespace KeplerHand.MixedSquare
open Real

theorem polyD (c0 c1 c2 c3 c4 y : ℝ) :
    HasDerivAt (fun y => c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4)
      (c1 + 2 * c2 * y + 3 * c3 * y ^ 2 + 4 * c4 * y ^ 3) y := by
  have : HasDerivAt (fun y => c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4) _ y :=
    ((((hasDerivAt_const y c0).add ((hasDerivAt_id' y).const_mul c1)).add
    ((hasDerivAt_pow 2 y).const_mul c2)).add ((hasDerivAt_pow 3 y).const_mul c3)).add
    ((hasDerivAt_pow 4 y).const_mul c4)
  convert this using 1
  · norm_num; ring

/-- tangent line of `x ↦ x^{-3/2}`, at `x = F²` against `F₀²` -/
theorem tangent {F F₀ : ℝ} (h : 0 < F) (h₀ : 0 < F₀) :
    (1 / F₀ ^ 3) * (2.5 - 1.5 * F ^ 2 / F₀ ^ 2) ≤ 1 / F ^ 3 := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : 1 * F₀ ^ 3 - 1 * (2.5 - 1.5 * F ^ 2 / F₀ ^ 2) * F ^ 3 =
      (F - F₀) ^ 2 * (1.5 * F ^ 3 + 3 * F ^ 2 * F₀ + 2 * F * F₀ ^ 2 + F₀ ^ 3) / F₀ ^ 2 := by
    field_simp; ring
  have : 0 ≤ (F - F₀) ^ 2 * (1.5 * F ^ 3 + 3 * F ^ 2 * F₀ + 2 * F * F₀ ^ 2 + F₀ ^ 3) / F₀ ^ 2 := by
    positivity
  linarith

/-- convexity: `D ≥ (1-θ)D₀ + θD₁` gives `D^{-3/2} ≤ (1-θ)D₀^{-3/2} + θD₁^{-3/2}` -/
theorem cube_convex {D D₀ D₁ θ : ℝ} (h₀ : 0 < D₀) (h₁ : 0 < D₁) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h : (1 - θ) * D₀ + θ * D₁ ≤ D) :
    1 / √D ^ 3 ≤ (1 - θ) * (1 / √D₀ ^ 3) + θ * (1 / √D₁ ^ 3) := by
  set C := (1 - θ) * D₀ + θ * D₁ with hC
  have hCp : 0 < C := by
    rcases eq_or_lt_of_le hθ with h | h
    · rw [hC, ← h]; simpa using h₀
    · have : 0 ≤ (1 - θ) * D₀ := mul_nonneg (by linarith) h₀.le
      have := mul_pos h h₁
      linarith
  have a : 1 / √D ^ 3 ≤ 1 / √C ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have t0 := tangent (sqrt_pos.2 h₀) (sqrt_pos.2 hCp)
  have t1 := tangent (sqrt_pos.2 h₁) (sqrt_pos.2 hCp)
  rw [sq_sqrt h₀.le, sq_sqrt hCp.le] at t0
  rw [sq_sqrt h₁.le, sq_sqrt hCp.le] at t1
  have t := add_le_add (mul_le_mul_of_nonneg_left t0 (sub_nonneg.2 hθ'))
    (mul_le_mul_of_nonneg_left t1 hθ)
  have e : (1 - θ) * (1 / √C ^ 3 * (2.5 - 1.5 * D₀ / C)) + θ * (1 / √C ^ 3 * (2.5 - 1.5 * D₁ / C))
      = 1 / √C ^ 3 := by
    have : (1 - θ) * (1 / √C ^ 3 * (2.5 - 1.5 * D₀ / C)) + θ * (1 / √C ^ 3 * (2.5 - 1.5 * D₁ / C))
      = 1 / √C ^ 3 * (2.5 - 1.5 * (((1 - θ) * D₀ + θ * D₁) / C)) := by ring
    rw [this, ← hC, div_self hCp.ne']; ring
  linarith

/-- `D` in the gaps -/
noncomputable def Dg (a X Y : ℝ) : ℝ := gramD (11 / 27 - X) (11 / 27 - Y) (1 - a)

theorem Dg_symm (a X Y : ℝ) : Dg a X Y = Dg a Y X := by unfold Dg gramD; ring

theorem Dg_concave (a X Y : ℝ) (h0 : 0 ≤ X) (h1 : X ≤ mm) :
    (1 - X / mm) * Dg a 0 Y + X / mm * Dg a mm Y ≤ Dg a X Y := by
  have hm : (mm : ℝ) = 11 / 27 + 0.207 := rfl
  have e : Dg a X Y - ((1 - X / mm) * Dg a 0 Y + X / mm * Dg a mm Y) = X * (mm - X) := by
    have : mm ≠ 0 := by rw [hm]; norm_num
    unfold Dg gramD; field_simp; ring
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- `D` is concave in the first gap, on any segment from `0` -/
theorem Dg_concave0 (a X Y θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * Dg a 0 Y + θ * Dg a X Y ≤ Dg a (θ * X) Y := by
  have e : Dg a (θ * X) Y - ((1 - θ) * Dg a 0 Y + θ * Dg a X Y) = θ * (1 - θ) * X ^ 2 := by
    unfold Dg gramD; ring
  have := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg X)
  linarith

/-- `x (x + b)³`-type products of positive affine functions are log-concave: on a segment they are
at least the smaller end value. Here `x, y` run over the segment with parameter `θ`. -/
theorem logconcave_ends {x₀ x₁ y₀ y₁ θ c : ℝ} (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hy₀ : 0 < y₀)
    (hy₁ : 0 < y₁) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hc : 0 < c) (e0 : c < x₀ * y₀ ^ 3)
    (e1 : c < x₁ * y₁ ^ 3) :
    c < ((1 - θ) * x₀ + θ * x₁) * ((1 - θ) * y₀ + θ * y₁) ^ 3 := by
  have t0 : 0 ≤ 1 - θ := by linarith
  have pos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < (1 - θ) * x + θ * y := by
    intro x y hx hy
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; simpa using hx
    · have := mul_pos h hy; have := mul_nonneg t0 hx.le; linarith
  have lc : ∀ {x y : ℝ}, 0 < x → 0 < y → (1 - θ) * log x + θ * log y ≤ log ((1 - θ) * x + θ * y) := by
    intro x y hx hy
    simpa using strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) t0 h0
      (by ring)
  have lm : ∀ {x y : ℝ}, 0 < x → 0 < y → log (x * y ^ 3) = log x + 3 * log y := by
    intro x y hx hy; rw [log_mul hx.ne' (by positivity), log_pow]; norm_num
  have l0 := log_lt_log hc e0
  have l1 := log_lt_log hc e1
  rw [lm hx₀ hy₀] at l0; rw [lm hx₁ hy₁] at l1
  have p1 := pos hx₀ hx₁
  have p2 := pos hy₀ hy₁
  rw [← log_lt_log_iff hc (by positivity), lm p1 p2]
  have a1 := lc hx₀ hx₁
  have a2 := lc hy₀ hy₁
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h] at a1 a2 ⊢; norm_num at a1 a2 ⊢; linarith
  · nlinarith [mul_lt_mul_of_pos_left l1 h, mul_le_mul_of_nonneg_left l0.le t0]

section corners
variable {a : ℝ} (ha : 0.37 ≤ a) (ha' : a ≤ 0.5)
include ha ha'

omit ha ha' in
theorem corner_aux {a D c : ℝ} (hD : 0 < D) (hc : 0 ≤ c) (h : a ^ 2 ≤ c ^ 2 * D ^ 3) :
    a * (1 / √D ^ 3) ≤ c := by
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul √D, sq_sqrt hD.le]
  exact h

omit ha ha' in
theorem corner_lt {a D c : ℝ} (ha : 0 < a) (hD : 0 < D) (hc : 0 < c) (h : 1 / c ^ 2 < D ^ 3 / a ^ 2) :
    a * (1 / √D ^ 3) < c := by
  rw [mul_one_div, div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul √D, sq_sqrt hD.le]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
  linarith

/-- equal corners, dot `κ`: `Ω⁻² = a (1 + T - 2κ²)³`, log-concave in `T`, compared at the two ends -/
theorem equal_corner {κ : ℝ} (hκ : κ ^ 2 ≤ (11 / 27) ^ 2) :
    1 / 1.13 ^ 2 < (a * (2 - a - 2 * κ ^ 2)) ^ 3 / a ^ 2 := by
  have ap : 0 < a := by linarith
  have e : (a * (2 - a - 2 * κ ^ 2)) ^ 3 / a ^ 2 = a * (2 - a - 2 * κ ^ 2) ^ 3 := by
    field_simp
  rw [e]
  have h := logconcave_ends (x₀ := 0.37) (x₁ := 0.5) (y₀ := 1.63 - 2 * (11 / 27) ^ 2)
    (y₁ := 1.5 - 2 * (11 / 27) ^ 2) (θ := (a - 0.37) / 0.13) (c := 1 / 1.13 ^ 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by apply div_nonneg <;> linarith)
    (by rw [div_le_one (by norm_num)]; linarith) (by norm_num) (by norm_num) (by norm_num)
  refine h.trans_le ?_
  have e1 : (1 - (a - 0.37) / 0.13) * 0.37 + (a - 0.37) / 0.13 * 0.5 = a := by ring
  have e2 : (1 - (a - 0.37) / 0.13) * (1.63 - 2 * (11 / 27) ^ 2)
      + (a - 0.37) / 0.13 * (1.5 - 2 * (11 / 27) ^ 2) = 2 - a - 2 * (11 / 27) ^ 2 := by ring
  rw [e1, e2]
  have : 0 ≤ 2 - a - 2 * (11 / 27) ^ 2 := by norm_num; linarith
  gcongr

theorem corner00 : 0.4 < Dg a 0 0 ∧ a * (1 / √(Dg a 0 0) ^ 3) < 1.13 := by
  have e : Dg a 0 0 = a * (2 - a - 2 * (11 / 27) ^ 2) := by unfold Dg gramD; ring
  have hD : 0.4 < Dg a 0 0 := by rw [e]; nlinarith
  refine ⟨hD, corner_lt (by linarith) (by linarith) (by norm_num) ?_⟩
  rw [e]; exact equal_corner ha ha' le_rfl

theorem corner11 : 0.4 < Dg a mm mm ∧ a * (1 / √(Dg a mm mm) ^ 3) < 1.13 := by
  have e : Dg a mm mm = a * (2 - a - 2 * 0.207 ^ 2) := by unfold Dg gramD mm; ring
  have hD : 0.4 < Dg a mm mm := by rw [e]; nlinarith
  refine ⟨hD, corner_lt (by linarith) (by linarith) (by norm_num) ?_⟩
  rw [e]; exact equal_corner ha ha' (by norm_num)

omit ha ha' in
/-- unequal corners: `D = 1 - T² - K² - .207² - 2(.207)KT` -/
theorem Dg01 (a : ℝ) : Dg a 0 mm =
    1 - (1 - a) ^ 2 - (11 / 27) ^ 2 - 0.207 ^ 2 - 2 * 0.207 * (11 / 27) * (1 - a) := by
  unfold Dg gramD mm; ring

/-- unequal corners: `Ω` increases with `T` since `3a(T + .207K) > D`; at `T = .63` it is below `2.4` -/
theorem corner01 : 0.28 < Dg a 0 mm ∧ a * (1 / √(Dg a 0 mm) ^ 3) < 2.4 := by
  have hD : ∀ x, 0.37 ≤ x → x ≤ 0.5 → 0.28 < Dg x 0 mm := fun x h h' => by
    rw [Dg01]; nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  refine ⟨hD a ha ha', ?_⟩
  have der : ∀ x ∈ Set.Icc 0.37 a, HasDerivAt (fun x => x * (1 / √(Dg x 0 mm) ^ 3))
      ((Dg x 0 mm - 3 * x * ((1 - x) + 0.207 * (11 / 27))) / √(Dg x 0 mm) ^ 5) x := by
    intro x hx
    have hp : 0 < Dg x 0 mm := by have := hD x hx.1 (hx.2.trans ha'); linarith
    have dD : HasDerivAt (fun x => Dg x 0 mm) (2 * ((1 - x) + 0.207 * (11 / 27))) x := by
      have := polyD (Dg 0 0 mm) (2 + 2 * 0.207 * (11 / 27)) (-1) 0 0 x
      convert this using 1
      · funext x; rw [Dg01, Dg01]; ring
      · ring
    have hF := sqrt_pos.2 hp
    have := (hasDerivAt_id' x).mul (((dD.sqrt hp.ne').pow 3).fun_inv (pow_ne_zero 3 hF.ne'))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [Pi.pow_apply]
      have hs : √(Dg x 0 mm) ^ 2 = Dg x 0 mm := sq_sqrt hp.le
      generalize √(Dg x 0 mm) = F at *
      rw [← hs]; have := hF.ne'
      norm_num
      field_simp; ring
    · simp [one_div]
  have mono : AntitoneOn (fun x => x * (1 / √(Dg x 0 mm) ^ 3)) (Set.Icc 0.37 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (der x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hx' := Set.Ioo_subset_Icc_self hx
      have hp : 0 < Dg x 0 mm := by have := hD x hx'.1 (hx'.2.trans ha'); linarith
      rw [(der x hx').deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      -- a concave quadratic in `T`, positive at both ends
      rw [Dg01]
      nlinarith [mul_nonneg (sub_nonneg.2 hx'.1) (sub_nonneg.2 (hx'.2.trans ha'))]
  refine (mono ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha).trans_lt ?_
  have h0 : 0.28 < Dg 0.37 0 mm := hD _ le_rfl (by norm_num)
  apply corner_lt (by norm_num) (by linarith) (by norm_num)
  rw [Dg01]; norm_num

/-- `D` stays above its corner values. -/
theorem Dg_ge {X Y : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ mm) (k0 : 0 ≤ Y) (k1 : Y ≤ mm) :
    0.28 ≤ Dg a X Y := by
  have hm : (0 : ℝ) < mm := by unfold mm; norm_num
  have c0 := (corner00 ha ha').1
  have c1 := (corner11 ha ha').1
  have c2 := (corner01 ha ha').1
  have x0 : 0 ≤ X / mm := by positivity
  have x1 : X / mm ≤ 1 := (div_le_one hm).2 h1
  have y0 : 0 ≤ Y / mm := by positivity
  have y1 : Y / mm ≤ 1 := (div_le_one hm).2 k1
  have e0 := Dg_concave a Y 0 k0 k1
  have e1 := Dg_concave a Y mm k0 k1
  rw [Dg_symm a Y, Dg_symm a mm 0] at e0
  rw [Dg_symm a Y] at e1
  have e2 := Dg_concave a X Y h0 h1
  have p0 : 0.28 ≤ Dg a 0 Y := by nlinarith
  have p1 : 0.28 ≤ Dg a mm Y := by nlinarith
  nlinarith

theorem Dg_pos {X Y : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ mm) (k0 : 0 ≤ Y) (k1 : Y ≤ mm) : 0 < Dg a X Y := by
  have := Dg_ge ha ha' h0 h1 k0 k1; linarith

end corners

/-- `D₀ = a (2 - .6K² - a)`, the bound for all weighted means of `D`. -/
noncomputable def D0 (a : ℝ) : ℝ := a * (2 - 0.6 * (11 / 27) ^ 2 - a)
noncomputable def kap (a : ℝ) : ℝ := a * (1 / √(D0 a) ^ 3)

theorem D0_pos {a : ℝ} (ha : 0.37 ≤ a) (ha' : a ≤ 0.5) : 0 < D0 a := by
  unfold D0; apply mul_pos <;> norm_num <;> linarith

theorem kap_ge {a : ℝ} (ha : 0.37 ≤ a) (ha' : a ≤ 0.5) : 0.85 ≤ kap a := by
  have hD := D0_pos ha ha'
  unfold kap
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by linarith)
  rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul √_, sq_sqrt hD.le]
  unfold D0
  -- `a (c - a)³ ≤ 27 c⁴/256`, `c = 2 - .6 K²`
  set c : ℝ := 2 - 0.6 * (11 / 27) ^ 2 with hc
  have amgm : a * (c - a) ^ 3 ≤ 27 * c ^ 4 / 256 := by
    have : 27 * c ^ 4 / 256 - a * (c - a) ^ 3 =
        (4 * a - c) ^ 2 * (16 * (a - 5 / 4 * c) ^ 2 + 2 * c ^ 2) / 256 := by ring
    have : 0 ≤ (4 * a - c) ^ 2 * (16 * (a - 5 / 4 * c) ^ 2 + 2 * c ^ 2) / 256 := by positivity
    linarith
  have h1 : 0.85 ^ 2 * (a * (c - a) ^ 3) ≤ 1 := by
    have : 0.85 ^ 2 * (27 * c ^ 4 / 256) ≤ 1 := by rw [hc]; norm_num
    linarith
  nlinarith [sq_nonneg a]

/-- the variance step: means `μ, ν`, second moments `p, q` -/
theorem mean_core {a μ ν p q : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.5)
    (hp : 9 / 8 * μ ^ 2 ≤ p) (hq : 4 / 3 * ν ^ 2 ≤ q) :
    1 - (1 - a) ^ 2 - a * ((11 / 27) ^ 2 - 2 * (11 / 27) * μ + p + ((11 / 27) ^ 2 - 2 * (11 / 27) * ν + q))
      - (1 - a) * (p - 2 * μ * ν + q) ≤ D0 a := by
  unfold D0
  have h1 : 0 ≤ (μ - ν) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ a * ((5 / 4 * μ - 11 / 27) ^ 2 * (4 / 5) + (5 / 3 * ν - 11 / 27) ^ 2 * (3 / 5)) := by
    positivity
  nlinarith [mul_nonneg (sub_nonneg.2 ha') (sq_nonneg μ), mul_nonneg (sub_nonneg.2 ha') (sq_nonneg ν),
    mul_nonneg (by linarith : 0 ≤ 1 - a) h1]

end KeplerHand.MixedSquare
