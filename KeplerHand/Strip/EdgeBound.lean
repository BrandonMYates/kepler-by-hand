module

public import KeplerHand.Strip.SpeedBound

/-! Chapter 16, "The edge", as in the text: the factor increases with `y`, at `y = k` it is
`(a-s)/√a V(s)`, the first factor is below its tangent `L` in `a`, `L V` is convex in `s`, and the
table bounds it at the nodes. -/

@[expose] public section

namespace KeplerHand.Strip
open Real

/-! ### `L V` is convex. With `r = √(c+s)`, `V = κ W`, `W = 4c/r + c²/r³ - r`. -/
noncomputable def W (c r : ℝ) : ℝ := 4 * c / r + c ^ 2 / r ^ 3 - r
/-- `s W`, `s = r² - c` -/
theorem sW {c r : ℝ} (hr : 0 < r) :
    (r ^ 2 - c) * W c r = 5 * c * r - 3 * c ^ 2 / r - c ^ 3 / r ^ 3 - r ^ 3 := by
  unfold W; field_simp; ring

/-- tangents, in the variable `r²`, of the four powers -/
theorem tg1 {x y : ℝ} (hx : 0 < x) : y ≤ x + (y ^ 2 - x ^ 2) * (1 / (2 * x)) := by
  have : x + (y ^ 2 - x ^ 2) * (1 / (2 * x)) - y = (y - x) ^ 2 / (2 * x) := by field_simp; ring
  have : 0 ≤ (y - x) ^ 2 / (2 * x) := by positivity
  linarith
theorem tg2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1 / x - (y ^ 2 - x ^ 2) * (1 / (2 * x ^ 3)) ≤ 1 / y := by
  have : 1 / y - (1 / x - (y ^ 2 - x ^ 2) * (1 / (2 * x ^ 3))) =
    (y - x) ^ 2 * (y + 2 * x) / (2 * x ^ 3 * y) := by field_simp; ring
  have : 0 ≤ (y - x) ^ 2 * (y + 2 * x) / (2 * x ^ 3 * y) := by positivity
  linarith
theorem tg3 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / x ^ 3 - (y ^ 2 - x ^ 2) * (3 / (2 * x ^ 5)) ≤ 1 / y ^ 3 := by
  have : 1 / y ^ 3 - (1 / x ^ 3 - (y ^ 2 - x ^ 2) * (3 / (2 * x ^ 5))) =
    (y - x) ^ 2 * (3 * y ^ 3 + 6 * x * y ^ 2 + 4 * x ^ 2 * y + 2 * x ^ 3) / (2 * x ^ 5 * y ^ 3) := by
    field_simp; ring
  have : 0 ≤ (y - x) ^ 2 * (3 * y ^ 3 + 6 * x * y ^ 2 + 4 * x ^ 2 * y + 2 * x ^ 3) / (2 * x ^ 5 * y ^ 3) := by
    positivity
  linarith
theorem tg4 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x ^ 3 + (y ^ 2 - x ^ 2) * (3 / 2 * x) ≤ y ^ 3 := by
  have : 0 ≤ (y - x) ^ 2 * (y + x / 2) := by positivity
  nlinarith

/-- `W` lies above and `s W` below its tangents, so `(α - β s) W` lies above, for `α, β ≥ 0` -/
theorem LW_tan {c α β x : ℝ} (hc : 0 < c) (ha : 0 ≤ α) (hb : 0 ≤ β) (hx : 0 < x) :
    ∃ m, ∀ y, 0 < y → (α - β * (x ^ 2 - c)) * W c x + (y ^ 2 - x ^ 2) * m ≤ (α - β * (y ^ 2 - c)) * W c y := by
  refine ⟨α * (-(4 * c * (1 / (2 * x ^ 3))) - c ^ 2 * (3 / (2 * x ^ 5)) - 1 / (2 * x))
    - β * (5 * c * (1 / (2 * x)) + 3 * c ^ 2 * (1 / (2 * x ^ 3)) + c ^ 3 * (3 / (2 * x ^ 5)) - 3 / 2 * x),
    fun y hy => ?_⟩
  have t1 := tg1 (y := y) hx
  have t2 := tg2 hx hy
  have t3 := tg3 hx hy
  have t4 := tg4 hx hy
  have e : ∀ r, 0 < r → (α - β * (r ^ 2 - c)) * W c r = α * (4 * c * (1 / r) + c ^ 2 * (1 / r ^ 3) - r)
      - β * (5 * c * r - 3 * c ^ 2 * (1 / r) - c ^ 3 * (1 / r ^ 3) - r ^ 3) := fun r hr => by
    rw [sub_mul, mul_assoc β, sW hr]; unfold W; ring
  rw [e x hx, e y hy]
  have h2 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ α * (4 * c) + β * (3 * c ^ 2))
  have h3 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ α * c ^ 2 + β * c ^ 3)
  have h1 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ α + β * (5 * c))
  have h4 := mul_le_mul_of_nonneg_left t4 hb
  linarith

/-- the chord: `s = (1-z) s₀ + z s₁` -/
theorem LW_chord {c α β s₀ s₁ z : ℝ} (hc : 0 < c) (ha : 0 ≤ α) (hb : 0 ≤ β) (h0 : 0 ≤ s₀) (h1 : 0 ≤ s₁)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (α - β * ((1 - z) * s₀ + z * s₁)) * W c √(c + ((1 - z) * s₀ + z * s₁)) ≤
      (1 - z) * ((α - β * s₀) * W c √(c + s₀)) + z * ((α - β * s₁) * W c √(c + s₁)) := by
  have hz' : 0 ≤ 1 - z := by linarith
  have hs : 0 ≤ (1 - z) * s₀ + z * s₁ := by positivity
  obtain ⟨m, hm⟩ := LW_tan hc ha hb (sqrt_pos.2 (show 0 < c + ((1 - z) * s₀ + z * s₁) by linarith))
  have a := hm _ (sqrt_pos.2 (show 0 < c + s₀ by linarith))
  have b := hm _ (sqrt_pos.2 (show 0 < c + s₁ by linarith))
  rw [sq_sqrt (by linarith), sq_sqrt (by linarith)] at a b
  have a' := mul_le_mul_of_nonneg_left a hz'
  have b' := mul_le_mul_of_nonneg_left b hz
  rw [show β * (c + s₀ - c) = β * s₀ by ring, show β * (c + ((1 - z) * s₀ + z * s₁) - c) =
    β * ((1 - z) * s₀ + z * s₁) by ring] at a'
  rw [show β * (c + s₁ - c) = β * s₁ by ring, show β * (c + ((1 - z) * s₀ + z * s₁) - c) =
    β * ((1 - z) * s₀ + z * s₁) by ring] at b'
  linarith

/-! ### `V`, the tangent `L`, and the table -/
/-- `V(s)`, `c = 16/27` -/
noncomputable def V (s : ℝ) : ℝ := (2 - s / 2 * (1 / (16/27) + 1 / (16/27 + s))) / √(2 * (16/27) * (16/27 + s))
theorem V_eq {s : ℝ} (hs : 0 ≤ s) : V s = 1 / (2 * (16/27) * √(2 * (16/27))) * W (16/27) √(16/27 + s) := by
  have h1 : 0 < 16/27 + s := by linarith
  have hr := sqrt_pos.2 h1
  have hk : 0 < √(2 * (16/27) : ℝ) := sqrt_pos.2 (by norm_num)
  have e := sq_sqrt h1.le
  unfold V W
  rw [sqrt_mul (by norm_num)]
  generalize √(16/27 + s) = r at *
  generalize √(2 * (16/27) : ℝ) = k at *
  have : s = r ^ 2 - 16/27 := by linarith
  subst this
  rw [show 16/27 + (r ^ 2 - 16/27) = r ^ 2 by ring]
  field_simp
  ring
theorem V_nn {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ V s := by
  unfold V
  apply div_nonneg _ (sqrt_nonneg _)
  have : 1 / (16/27 + s) ≤ 1 / (16/27) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  norm_num at *
  nlinarith

/-- `(a-s)/√a` below its tangent at `a = .37` -/
noncomputable def L (s u : ℝ) : ℝ :=
  (0.37 - s) / √0.37 + (0.26 - u) * (0.37 + s) / (4 * √0.37 ^ 3)
theorem tan_L {s u : ℝ} (hs : 0 ≤ s) (hu : u < 1) : ((1 - u) / 2 - s) / √((1 - u) / 2) ≤ L s u := by
  have ha : 0 < (1 - u) / 2 := by linarith
  have h0 : 0 < √(0.37 : ℝ) := sqrt_pos.2 (by norm_num)
  have h1 := sqrt_pos.2 ha
  have e0 : √(0.37 : ℝ) ^ 2 = 0.37 := sq_sqrt (by norm_num)
  have e1 := sq_sqrt ha.le
  have t1 := tg1 (y := √((1 - u) / 2)) h0
  have t2 := mul_le_mul_of_nonneg_left (tg2 h0 h1) hs
  unfold L
  have e2 : ((1 - u) / 2 - s) / √((1 - u) / 2) = √((1 - u) / 2) - s * (1 / √((1 - u) / 2)) := by
    rw [sub_div]; nth_rewrite 1 [← e1]; field_simp
  have e3 : (0.37 - s) / √0.37 + (0.26 - u) * (0.37 + s) / (4 * √0.37 ^ 3) =
      √0.37 + ((1 - u) / 2 - 0.37) * (1 / (2 * √0.37))
        - s * (1 / √0.37 - ((1 - u) / 2 - 0.37) * (1 / (2 * √0.37 ^ 3))) := by
    have : (0.37 : ℝ) = √0.37 ^ 2 := e0.symm
    have k : (0.26 - u) = 2 * ((1 - u) / 2 - 0.37) := by ring
    rw [k]
    generalize (1 - u) / 2 - 0.37 = δ
    generalize √(0.37 : ℝ) = r at *
    rw [this]; field_simp; ring
  rw [e1, e0] at t1 t2
  rw [e2, e3]; linarith

theorem frac_le {N M B : ℝ} (hM : 0 < M) (h : (0 ≤ B ∧ N ^ 2 ≤ B ^ 2 * M) ∨ (B ≤ 0 ∧ N ≤ 0 ∧ B ^ 2 * M ≤ N ^ 2)) :
    N / √M ≤ B := by
  have hs := sqrt_pos.2 hM
  have e := sq_sqrt hM.le
  rw [div_le_iff₀ hs]
  rcases h with ⟨h0, h⟩ | ⟨h0, h1, h⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, e]; exact h
  · have : (-B) * √M ≤ -N := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [mul_pow, e]; linarith
    linarith

/-- the entry of the table at `(s,u)` as one fraction -/
theorem LV_eq (s u : ℝ) : L s u * V s =
    (0.37 - s + (0.26 - u) * (0.37 + s) / (4 * 0.37)) * (2 - s / 2 * (1 / (16/27) + 1 / (16/27 + s))) /
      √(0.37 * (2 * (16/27) * (16/27 + s))) := by
  have h0 : 0 < √(0.37 : ℝ) := sqrt_pos.2 (by norm_num)
  have e0 : √(0.37 : ℝ) ^ 2 = 0.37 := sq_sqrt (by norm_num)
  have : L s u = (0.37 - s + (0.26 - u) * (0.37 + s) / (4 * 0.37)) / √0.37 := by
    unfold L
    rw [show √(0.37:ℝ) ^ 3 = 0.37 * √0.37 by rw [pow_succ, e0]]
    field_simp
  rw [this, sqrt_mul (by norm_num)]; unfold V
  rw [div_mul_div_comm]

/-- the table, in thousandths -/
theorem tab : L 0 0 * V 0 ≤ 1.707 ∧ L 0.19 0 * V 0.19 ≤ 0.817 ∧ L 0.615 0 * V 0.615 ≤ -0.121 ∧
    L 0 0.26 * V 0 ≤ 1.452 ∧ L 0.19 0.26 * V 0.19 ≤ 0.528 ∧ L 0.615 0.26 * V 0.615 ≤ -0.412 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [LV_eq] <;> apply frac_le (by norm_num) <;> norm_num

/-- convexity in `s` on an interval, linearity in `u` -/
theorem LV_le {s₀ s₁ z u b₀ b₁ b₀' b₁' : ℝ} (h0 : 0 ≤ s₀) (h1 : 0 ≤ s₁) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hu : 0 ≤ u)
    (hu1 : u ≤ 0.26) (t1 : L s₀ 0 * V s₀ ≤ b₀) (t2 : L s₁ 0 * V s₁ ≤ b₁) (t3 : L s₀ 0.26 * V s₀ ≤ b₀')
    (t4 : L s₁ 0.26 * V s₁ ≤ b₁') :
    L ((1 - z) * s₀ + z * s₁) u * V ((1 - z) * s₀ + z * s₁) ≤
      (1 - z) * ((1 - u / 0.26) * b₀ + u / 0.26 * b₀') + z * ((1 - u / 0.26) * b₁ + u / 0.26 * b₁') := by
  have r0 : 0 < √(0.37 : ℝ) := sqrt_pos.2 (by norm_num)
  have e0 : √(0.37 : ℝ) ^ 2 = 0.37 := sq_sqrt (by norm_num)
  have hz' : 0 ≤ 1 - z := by linarith
  have hs : 0 ≤ (1 - z) * s₀ + z * s₁ := by positivity
  set k := 1 / (2 * (16/27) * √(2 * (16/27)) : ℝ) with hk
  have hk0 : 0 < k := by positivity
  -- `L = α - β s`
  set α := 0.37 / √0.37 + (0.26 - u) * 0.37 / (4 * √0.37 ^ 3) with hα
  set β := 1 / √0.37 - (0.26 - u) / (4 * √0.37 ^ 3) with hβ
  have eL : ∀ s, L s u = α - β * s := fun s => by unfold L; rw [hα, hβ]; field_simp; ring
  have ha : 0 ≤ α := by have : 0 ≤ 0.26 - u := by linarith
                        rw [hα]; positivity
  have hb : 0 ≤ β := by
    have : β = (4 * 0.37 - (0.26 - u)) / (4 * √0.37 ^ 3) := by
      rw [hβ]; nth_rewrite 3 [← e0]; field_simp
    rw [this]; apply div_nonneg <;> [linarith; positivity]
  have ch := mul_le_mul_of_nonneg_left (LW_chord (c := 16/27) (by norm_num) ha hb h0 h1 hz hz1) hk0.le
  have c1 : L ((1 - z) * s₀ + z * s₁) u * V ((1 - z) * s₀ + z * s₁) ≤
      (1 - z) * (L s₀ u * V s₀) + z * (L s₁ u * V s₁) := by
    rw [V_eq hs, V_eq h0, V_eq h1, eL, eL, eL, ← hk]; linarith
  have lin : ∀ s, L s u * V s = (1 - u / 0.26) * (L s 0 * V s) + u / 0.26 * (L s 0.26 * V s) := fun s => by
    unfold L; ring
  have l0 : 0 ≤ u / 0.26 := by positivity
  have l1 : 0 ≤ 1 - u / 0.26 := by rw [sub_nonneg, div_le_one (by norm_num)]; exact hu1
  refine c1.trans ?_
  rw [lin s₀, lin s₁]
  gcongr

/-! ### The factor increases with `y` -/
/-- With `b = 1/2 + y`, `j = 1/2 + x`, `e = j - a` the factor is `(b-e) C/√b` times a constant.
The sign of its derivative is that of `C(2b-a+d) + (a-d)s/b`, `a - d = b - e`. -/
theorem mono_b {s j e b₀ b₁ : ℝ} (hb : b₀ ≤ b₁) (hb0 : 1/2 ≤ b₀) (hs : 0 ≤ s) (hs1 : s ≤ 0.615) (hj : s + 16/27 ≤ j)
    (he : 0 ≤ e) (he' : e ≤ b₀ + 0.4) :
    (b₀ - e) * (2 - s / (2 * j) - s / 2 * (1 / b₀)) / √b₀ ≤
      (b₁ - e) * (2 - s / (2 * j) - s / 2 * (1 / b₁)) / √b₁ := by
  have hj0 : 0 < j := by linarith
  have cj : s / (2 * j) ≤ 0.26 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine mono_of (f := fun b => (b - e) * (2 - s / (2 * j) - s / 2 * (1 / b)) / √b)
    (f' := fun b => ((2 - s / (2 * j) - s / 2 * (1 / b)) * (2 * b - (b - e)) + (b - e) * (s / b)) / (2 * b * √b))
    hb (fun b k0 k1 => ?_) (fun b k0 k1 => ?_)
  · have b0 : 0 < b := by linarith
    have q0 := sqrt_pos.2 b0
    have e1 := sq_sqrt b0.le
    have d1 : HasDerivAt (fun b => 2 - s / (2 * j) - s / 2 * (1 / b)) (s / 2 * (1 / b ^ 2)) b := by
      have := ((hasDerivAt_inv b0.ne').const_mul (s / 2)).const_sub (2 - s / (2 * j))
      simp only [one_div]
      refine this.congr_deriv ?_
      ring
    have := ((((hasDerivAt_id b).sub_const e).mul d1).div (hasDerivAt_sqrt b0.ne') q0.ne')
    refine this.congr_deriv ?_
    simp only [id, Pi.mul_apply]
    generalize 2 - s / (2 * j) = C at *
    generalize √b = q at *
    subst e1
    field_simp
    ring
  · have b0 : 0 < b := by linarith
    apply div_nonneg _ (by positivity)
    have sb : s / b ≤ 1.23 := by rw [div_le_iff₀ b0]; linarith
    have sb0 : 0 ≤ s / b := by positivity
    have C1 : 1 ≤ 2 - s / (2 * j) - s / 2 * (1 / b) := by
      have : s / 2 * (1 / b) = s / b / 2 := by ring
      linarith
    rcases le_total e b with g | g
    · have : 0 ≤ (b - e) * (s / b) := mul_nonneg (by linarith) sb0
      have : 0 ≤ (2 - s / (2 * j) - s / 2 * (1 / b)) * (2 * b - (b - e)) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have k2 : (e - b) * (s / b) ≤ 0.4 * 1.23 := mul_le_mul (by linarith) sb sb0 (by norm_num)
      have k3 : 1 * (2 * b - (b - e)) ≤ (2 - s / (2 * j) - s / 2 * (1 / b)) * (2 * b - (b - e)) :=
        mul_le_mul_of_nonneg_right C1 (by linarith)
      linarith

end KeplerHand.Strip
