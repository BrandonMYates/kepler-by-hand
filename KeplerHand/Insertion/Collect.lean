module

public import KeplerHand.Numerics
public import KeplerHand.Trig.Angles
public import KeplerHand.Insertion.DispDefs
public import KeplerHand.Ch2B.Ref
public import KeplerHand.Ch2B.Angles

/-! Chapter 7 (`Insertion.tex`), section 2, "Collecting terms": from (I2) to the interior estimate,
in the order of the text. Everything is stated for real numbers, with the angles at the reference
entering through (13) of Chapter 2.

* `F0_lo`, `F0_hi`, `cbrt_lo`, `cbrt_hi` : the bounds for `F₀` and `(1+v)^{1/3}`
* `R0_ge` : the lower bound for `R₀`
* `up_ge`, `down_ge` : `R₀ + σ L` for `L ≥ 0` and `L = -u ≤ 0`
* `cosine_rule` : the formula for `v - t - F₀ L`
* `up_pos`, `down_pos` : the final minima
* `collect` : (I2) implies `R > 0`, for real numbers
* `Ins.collected` : the same for the score `insScoreIn`, using (9) and (13) of Chapter 2

The chord and tangent bounds are checked after squaring or cubing. -/

@[expose] public section

open Real
namespace KeplerHand.Ins.Collect

/-! ### `F₀` and the cube root -/

/-- `F₀ = (1-v) √((1+v)/2) √(1-q_*²)` -/
noncomputable def F0 (v q : ℝ) : ℝ := (1 - v) * √((1 + v) / 2) * √(1 - q ^ 2)

variable {a b c v q : ℝ}

theorem base_lo (h0 : 0 ≤ v) (h1 : v ≤ 0.26) : 0.7071 - 0.4606 * v ≤ (1 - v) * √((1 + v) / 2) := by
  have hs := sq_sqrt (by linarith : 0 ≤ (1 + v) / 2)
  refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (sqrt_nonneg _))
  rw [mul_pow, hs]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h0 (mul_nonneg h0 (sub_nonneg.2 h1))]

theorem base_hi (h0 : 0 ≤ v) (h1 : v ≤ 0.26) :
    (1 - v) * √((1 + v) / 2) ≤ 0.70711 - 0.3535 * v := by
  have hs := sq_sqrt (by linarith : 0 ≤ (1 + v) / 2)
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [mul_pow, hs]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h0 (mul_nonneg h0 (sub_nonneg.2 h1))]

theorem skew_lo (hq : q ^ 2 ≤ 0.0225) : 1 - 0.504 * q ^ 2 ≤ √(1 - q ^ 2) := by
  refine le_sqrt_of_sq_le ?_
  nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.2 hq)]

theorem F0_lo (h0 : 0 ≤ v) (h1 : v ≤ 0.26) (hq : q ^ 2 ≤ 0.0225) :
    0.7071 - 0.48 * v - 0.36 * q ^ 2 ≤ F0 v q ∧ 0.578 ≤ F0 v q := by
  have g1 := base_lo h0 h1
  have g2 := base_hi h0 h1
  have k := mul_le_mul_of_nonneg_left (skew_lo hq) (by linarith : 0 ≤ (1 - v) * √((1 + v) / 2))
  have k2 := mul_le_mul_of_nonneg_right g2 (sq_nonneg q)
  have k3 := mul_nonneg h0 (sq_nonneg q)
  unfold F0
  constructor <;> nlinarith

theorem F0_hi (h0 : 0 ≤ v) (h1 : v ≤ 0.26) : F0 v q ≤ 0.70711 - 0.3535 * v := by
  have g := base_lo h0 h1
  refine le_trans (mul_le_of_le_one_right (by linarith) ?_) (base_hi h0 h1)
  exact sqrt_le_one.2 (by nlinarith [sq_nonneg q])

theorem cbrt_pow (h0 : 0 ≤ v) : ((1 + v) ^ (1 / 3 : ℝ)) ^ 3 = 1 + v := by
  rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num

theorem cbrt_lo (h0 : 0 ≤ v) (h1 : v ≤ 0.26) : 1 + 0.308 * v ≤ (1 + v) ^ (1 / 3 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [cbrt_pow h0]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h0 (mul_nonneg h0 (sub_nonneg.2 h1))]

theorem cbrt_hi (h0 : 0 ≤ v) : (1 + v) ^ (1 / 3 : ℝ) ≤ 1 + v / 3 := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [cbrt_pow h0]
  nlinarith [pow_nonneg h0 3, sq_nonneg v]

/-! ### The terms -/

/-- What the text has established about the reference: `y = (b+c)/2`, `v = X+Y-1`, `q = q_*`,
`δ = .23 (b-c)`. -/
structure Ref (a b c v q : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  sum : a + b + c ≤ 0.26
  lo : a + (b + c) / 2 - 3 * a * ((b + c) / 2) ≤ v
  hi : v ≤ a + (b + c) / 2 - 2.2 * a * ((b + c) / 2)
  max₁ : a ≤ v
  sq : a ^ 2 + ((b + c) / 2) ^ 2 ≤ v ^ 2
  skew : |q| ≤ 1.15 * ((b + c) / 2)
  dq : 0.46 * (1 - (b + c) / 2) * q ^ 2 ≤ 0.23 * (b - c) * q

noncomputable def Mm (a b c : ℝ) : ℝ := 1.26 + 0.87 * a + 0.46 * ((b + c) / 2)
/-- `σ` of (I2) -/
noncomputable def sig (a b c v q : ℝ) : ℝ :=
  Mm a b c - 1.79 * (1 + v) ^ (1 / 3 : ℝ) - 0.23 * (b - c) * q + 0.78 * F0 v q
/-- `R₀ = R(v)`, where `b_i = 0`; `Z` is `Z₀` and `e` is `α_j^* - α_k^*` -/
noncomputable def R0 (a b c v Z e : ℝ) : ℝ :=
  Mm a b c * Z - (0.26 + 0.87 * a + (2 + 0.46 * (b + c))) * Astar + 0.23 * (b - c) * e
    + 0.916 * a + 2.12 * ((b + c) / 2) + 0.78 * (0.5 - v)

namespace Ref
variable (h : Ref a b c v q)
include h
theorem v0 : 0 ≤ v := h.a0.trans h.max₁
theorem v1 : v ≤ a + (b + c) / 2 := by
  have := mul_nonneg h.a0 (add_nonneg h.b0 h.c0); linarith [h.hi]
theorem v2 : v ≤ 0.26 := by linarith [h.v1, h.sum, h.b0, h.c0]
theorem qq : q ^ 2 ≤ 1.3225 * ((b + c) / 2) ^ 2 := by
  have := sq_le_sq' (abs_le.1 h.skew).1 (abs_le.1 h.skew).2
  nlinarith
theorem q2 : q ^ 2 ≤ 0.0225 := by
  have := h.qq; have := h.a0; have := h.sum
  nlinarith [add_nonneg h.b0 h.c0]
end Ref

/-- the lower bound for `R₀`, from (13) -/
theorem R0_ge {Z e J : ℝ} (h : Ref a b c v q)
    (hZ : π - Astar - Z ≤ √2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3 + 0.16 * q ^ 2)
    (he : e = J * q) (hJ : 0.9428 ≤ J) :
    0.01542 + 0.132 * a - 0.198 * a ^ 2 + 0.492 * ((b + c) / 2) - 0.004 * ((b + c) / 2) ^ 2
      - 0.16 * Mm a b c * q ^ 2 + 0.9428 * (0.23 * (b - c)) * q ≤ R0 a b c v Z e := by
  have v0 := h.v0; have v1 := h.v1; have v2 := h.v2; have vh := h.hi; have vs := h.sq
  have a0 := h.a0; have hs := h.sum
  have dq : 0 ≤ 0.23 * (b - c) * q := by
    refine le_trans (mul_nonneg ?_ (sq_nonneg q)) h.dq
    linarith [h.b0, h.c0]
  have y0 : 0 ≤ (b + c) / 2 := by linarith [h.b0, h.c0]
  have hs' : a + 2 * ((b + c) / 2) ≤ 0.26 := by linarith
  unfold R0 Mm
  rw [show 0.46 * (b + c) = 0.92 * ((b + c) / 2) by ring]
  generalize (b + c) / 2 = y at *
  have hde : 0.9428 * (0.23 * (b - c)) * q ≤ 0.23 * (b - c) * e := by
    rw [he]; nlinarith [mul_le_mul_of_nonneg_right hJ dq]
  -- `f(v) ≤ .471405 v - .169 v²`
  have h2 : √2 / 3 ≤ 0.471405 := by
    have : √2 ≤ 1.414215 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have hf : √2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3 ≤ 0.471405 * v - 0.169 * v ^ 2 := by
    have k1 := mul_le_mul_of_nonneg_right h2 v0
    have k2 := mul_nonneg (sq_nonneg v) (sub_nonneg.2 v2)
    nlinarith
  have hM : 0 ≤ 1.26 + 0.87 * a + 0.46 * y := by positivity
  have hMZ := mul_le_mul_of_nonneg_left (hZ.trans (add_le_add_left hf _)) hM
  -- the constants
  have c1 : (0.67967 : ℝ) ≤ π - 2 * Astar := by unfold Astar; num_bound
  have c2 : 3 * Astar - π ≤ (0.55129 : ℝ) := by unfold Astar; num_bound
  have c3 : (0.01542 : ℝ) ≤ 0.39 + 1.26 * π - 3.52 * Astar := by unfold Astar; num_bound
  have k1 := mul_le_mul_of_nonneg_left c1 a0
  have k2 := mul_le_mul_of_nonneg_left c2 y0
  have m0 := mul_nonneg a0 y0
  -- the terms in `v`
  have t1 : (0.87 * a + 0.46 * y) * v ≤ (0.87 * a + 0.46 * y) * (a + y) :=
    mul_le_mul_of_nonneg_left v1 (by positivity)
  have t2 : 0 ≤ (0.87 * a + 0.46 * y) * v ^ 2 := by positivity
  nlinarith

/-- `L ≥ 0` -/
theorem up_ge {Z e J L : ℝ} (h : Ref a b c v q)
    (hZ : π - Astar - Z ≤ √2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3 + 0.16 * q ^ 2)
    (he : e = J * q) (hJ : 0.9428 ≤ J) (hL : 0 ≤ L) (hL' : L ≤ 0.572) :
    0.01542 + 0.132 * a - 0.198 * a ^ 2 + 0.44 * ((b + c) / 2)
      + (0.0215 - 0.102 * a - 0.512 * ((b + c) / 2)) * L ≤ R0 a b c v Z e + sig a b c v q * L := by
  have r := R0_ge h hZ he hJ
  have v0 := h.v0; have v1 := h.v1; have v2 := h.v2
  have a0 := h.a0; have hs := h.sum; have dq := h.dq; have qq := h.qq; have q2 := h.q2
  have f := (F0_lo v0 v2 q2).1
  have w := cbrt_hi v0
  have y0 : 0 ≤ (b + c) / 2 := by linarith [h.b0, h.c0]
  have hs' : a + 2 * ((b + c) / 2) ≤ 0.26 := by linarith
  unfold sig
  unfold Mm at *
  generalize (b + c) / 2 = y at *
  generalize 0.23 * (b - c) = d at *
  have s : 0.0215 - 0.102 * a - 0.512 * y - d * q - 0.2808 * q ^ 2 ≤
      1.26 + 0.87 * a + 0.46 * y - 1.79 * (1 + v) ^ (1 / 3 : ℝ) - d * q + 0.78 * F0 v q := by
    linarith
  have s' := mul_le_mul_of_nonneg_right s hL
  -- the total cost proportional to `q²` is below `.252 q²`
  have y1 : y ≤ 0.13 := by linarith
  have Q0 := sq_nonneg q
  have k1 : 0.4002 * q ^ 2 ≤ d * q := by nlinarith
  have k2 := mul_le_mul_of_nonneg_right k1 (by linarith : 0 ≤ 0.9428 - L)
  have k3 := mul_nonneg Q0 (sub_nonneg.2 hL')
  have k4 : 0.16 * (1.26 + 0.87 * a + 0.46 * y) * q ^ 2 ≤ 0.16 * 1.487 * q ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) Q0
  have cost : 0.16 * (1.26 + 0.87 * a + 0.46 * y) * q ^ 2 + 0.2808 * q ^ 2 * L
      - (0.9428 - L) * (d * q) ≤ 0.252 * q ^ 2 := by nlinarith
  have k5 : 0.337 * 1 * y ^ 2 + 0.001 * y ^ 2 ≤ 0.052 * y := by nlinarith
  nlinarith

/-- `L = -u ≤ 0` -/
theorem down_ge {Z e J u : ℝ} (h : Ref a b c v q)
    (hZ : π - Astar - Z ≤ √2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3 + 0.16 * q ^ 2)
    (he : e = J * q) (hJ : 0.9428 ≤ J) (hu : 0 ≤ u) :
    0.01542 + 0.080 * a + 0.44 * ((b + c) / 2)
      - (0.0216 + 0.044 * a + 0.46 * ((b + c) / 2)) * u ≤
      R0 a b c v Z e + sig a b c v q * (-u) := by
  have r := R0_ge h hZ he hJ
  have v0 := h.v0; have v2 := h.v2; have va := h.max₁
  have a0 := h.a0; have hs := h.sum; have dq := h.dq
  have f := F0_hi (q := q) v0 v2
  have w := cbrt_lo v0 v2
  have y0 : 0 ≤ (b + c) / 2 := by linarith [h.b0, h.c0]
  have hs' : a + 2 * ((b + c) / 2) ≤ 0.26 := by linarith
  unfold sig
  unfold Mm at *
  generalize (b + c) / 2 = y at *
  generalize 0.23 * (b - c) = d at *
  have Q0 := sq_nonneg q
  have k1 : 0.4002 * q ^ 2 ≤ d * q := by nlinarith
  have k4 : 0.16 * (1.26 + 0.87 * a + 0.46 * y) * q ^ 2 ≤ 0.16 * 1.487 * q ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) Q0
  have s : 1.26 + 0.87 * a + 0.46 * y - 1.79 * (1 + v) ^ (1 / 3 : ℝ) - d * q + 0.78 * F0 v q ≤
      0.0216 + 0.044 * a + 0.46 * y := by linarith
  have s' := mul_le_mul_of_nonneg_right s hu
  have k5 : 0.198 * a ^ 2 ≤ 0.052 * a := by nlinarith
  have k6 : 0.004 * y ^ 2 ≤ 0.052 * y := by nlinarith
  nlinarith

/-! ### The cosine rule and the final minima -/

/-- `v - t - F₀ L = -(1-X)(1-Y)(1-cos L) + F₀ (sin L - L)` -/
theorem cosine_rule {X Y t S Z F L : ℝ} (hv : v = X + Y - 1) (h0 : v = X * Y + S * cos Z)
    (ht : t = X * Y + S * cos (Z + L)) (hF : F = S * sin Z) :
    v - t - F * L = -((1 - X) * (1 - Y) * (1 - cos L)) + F * (sin L - L) := by
  have e : S * cos Z = -((1 - X) * (1 - Y)) := by linear_combination hv - h0
  rw [cos_add] at ht
  rw [hF, ht]
  linear_combination h0 + (cos L - 1) * (-1 : ℝ) * e

theorem prod_le {X Y : ℝ} (hv : v = X + Y - 1) : (1 - X) * (1 - Y) ≤ (1 - v) ^ 2 / 4 := by
  subst hv; nlinarith [sq_nonneg (X - Y)]

/-- the last minimum for `L ≥ 0`: concave in `L`, then the two ends -/
theorem min_up {L : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 0.26) (hL : 0 ≤ L) (hL' : L ≤ 0.26 + 1.2 * v) :
    0 < 0.01542 + 0.065 * v + 0.0215 * L - 0.107 * L ^ 2 := by
  have k1 := mul_nonneg hL (sub_nonneg.2 hL')
  have k2 := mul_nonneg v0 (sub_nonneg.2 v1)
  have k3 := mul_nonneg hL (sub_nonneg.2 v1)
  nlinarith

/-- the last minimum for `L = -u` -/
theorem min_down {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.56) :
    0 < 0.01542 - 0.0216 * u - 0.0335 * u ^ 2 + 0.073 * u ^ 3 := by
  -- quadratic loss less cubic gain is below `.0011`
  have : 0.0335 * u ^ 2 - 0.073 * u ^ 3 < 0.0011 := by
    nlinarith [mul_nonneg hu (sq_nonneg (u - 0.306)), sq_nonneg (u - 0.306)]
  linarith

theorem up_pos {X Y t F L : ℝ} (h : Ref a b c v q) (hv : v = X + Y - 1) (hF : F = F0 v q)
    (hr : v - t - F * L = -((1 - X) * (1 - Y) * (1 - cos L)) + F * (sin L - L))
    (hL : 0 ≤ L) (hL' : L ≤ 0.26 + 1.2 * v) :
    0 < 0.01542 + 0.132 * a - 0.198 * a ^ 2 + 0.44 * ((b + c) / 2)
      + (0.0215 - 0.102 * a - 0.512 * ((b + c) / 2)) * L + 0.044 * L ^ 2
      + 0.78 * (v - t - F * L) := by
  have v0 := h.v0; have v1 := h.v1; have v2 := h.v2; have va := h.max₁
  have a0 := h.a0; have hs := h.sum
  have L1 : L ≤ 0.572 := by linarith
  have F1 : F ≤ 0.70711 := by rw [hF]; linarith [F0_hi (q := q) v0 v2]
  have F2 : 0 ≤ F := by rw [hF]; linarith [(F0_lo v0 v2 h.q2).2]
  have y0 : 0 ≤ (b + c) / 2 := by linarith [h.b0, h.c0]
  have hs' : a + 2 * ((b + c) / 2) ≤ 0.26 := by linarith
  have m := min_up v0 v2 hL hL'
  generalize (b + c) / 2 = y at *
  have q1 : (1 - v) ^ 2 ≤ 1 - 1.74 * a := by nlinarith
  have cc : 0 ≤ 1 - cos L := by linarith [cos_le_one L]
  have p1 : (1 - X) * (1 - Y) * (1 - cos L) ≤ (1 - 1.74 * a) / 8 * L ^ 2 := by
    have e1 : 1 - cos L ≤ L ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := L)]
    calc _ ≤ (1 - 1.74 * a) / 4 * (1 - cos L) :=
          mul_le_mul_of_nonneg_right ((prod_le hv).trans (by linarith)) cc
      _ ≤ (1 - 1.74 * a) / 4 * (L ^ 2 / 2) := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ = _ := by ring
  have p2 : -(0.0675 * L ^ 2) ≤ F * (sin L - L) := by
    have e2 : L - sin L ≤ 0.572 / 6 * L ^ 2 := by
      nlinarith [sin_ge_sub_cube hL, mul_nonneg (sq_nonneg L) (sub_nonneg.2 L1)]
    have e3 : F * (L - sin L) ≤ 0.70711 * (0.572 / 6 * L ^ 2) :=
      mul_le_mul F1 e2 (by linarith [sin_le hL]) (by norm_num)
    nlinarith [sq_nonneg L]
  have quad : (-0.107 + 0.169 * a) * L ^ 2 ≤ 0.044 * L ^ 2 + 0.78 * (v - t - F * L) := by
    rw [hr]; nlinarith [sq_nonneg L, mul_nonneg a0 (sq_nonneg L)]
  have ca : 0.065 ≤ 0.132 - 0.198 * a - 0.102 * L + 0.169 * L ^ 2 := by
    nlinarith [sq_nonneg (L - 0.3018)]
  have k1 := mul_le_mul_of_nonneg_left ca a0
  have k2 : 0.065 * y ≤ (0.44 - 0.512 * L) * y := mul_le_mul_of_nonneg_right (by linarith) y0
  nlinarith

theorem down_pos {X Y t F u : ℝ} (h : Ref a b c v q) (hv : v = X + Y - 1) (hF : F = F0 v q)
    (hr : v - t - F * (-u) = -((1 - X) * (1 - Y) * (1 - cos (-u))) + F * (sin (-u) - (-u)))
    (hu : 0 ≤ u) (hu' : u ≤ 0.56) :
    0 < 0.01542 + 0.080 * a + 0.44 * ((b + c) / 2)
      - (0.0216 + 0.044 * a + 0.46 * ((b + c) / 2)) * u + 0.064 * u ^ 2
      + 0.78 * (v - t - F * (-u)) := by
  have v0 := h.v0; have v2 := h.v2
  have a0 := h.a0
  have F2 : 0.578 ≤ F := by rw [hF]; exact (F0_lo v0 v2 h.q2).2
  have y0 : 0 ≤ (b + c) / 2 := by linarith [h.b0, h.c0]
  have m := min_down hu hu'
  generalize (b + c) / 2 = y at *
  rw [hr, cos_neg, sin_neg]
  have cc : 0 ≤ 1 - cos u := by linarith [cos_le_one u]
  have p1 : (1 - X) * (1 - Y) * (1 - cos u) ≤ u ^ 2 / 8 := by
    have e1 : 1 - cos u ≤ u ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := u)]
    calc _ ≤ 1 / 4 * (1 - cos u) :=
          mul_le_mul_of_nonneg_right ((prod_le hv).trans (by nlinarith)) cc
      _ ≤ 1 / 4 * (u ^ 2 / 2) := mul_le_mul_of_nonneg_left e1 (by norm_num)
      _ = _ := by ring
  have p2 : 0.073 / 0.78 * u ^ 3 ≤ F * (-sin u - (-u)) := by
    have e2 : (1 / 6 - 0.56 ^ 2 / 120) * u ^ 3 ≤ u - sin u := by
      have k : u ^ 5 ≤ 0.56 ^ 2 * u ^ 3 := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hu' 2) (pow_nonneg hu 3)
        nlinarith
      nlinarith [sin_le_sub_cube_add_pow_five hu]
    have e3 : 0.578 * ((1 / 6 - 0.56 ^ 2 / 120) * u ^ 3) ≤ F * (u - sin u) :=
      mul_le_mul F2 e2 (by have := pow_nonneg hu 3; positivity) (by linarith)
    nlinarith [pow_nonneg hu 3]
  have k1 : 0 ≤ (0.080 - 0.044 * u) * a := mul_nonneg (by linarith) a0
  have k2 : 0 ≤ (0.44 - 0.46 * u) * y := mul_nonneg (by linarith) y0
  nlinarith

/-- **Collecting terms**: (I2) implies that the score is positive. -/
theorem collect {X Y t S F Z e J L R : ℝ} (h : Ref a b c v q)
    (hv : v = X + Y - 1) (h0 : v = X * Y + S * cos Z) (ht : t = X * Y + S * cos (Z + L))
    (hF : F = S * sin Z) (hF' : F = F0 v q)
    -- (13) of Chapter 2
    (hZ : π - Astar - Z ≤ √2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3 + 0.16 * q ^ 2)
    (he : e = J * q) (hJ : 0.9428 ≤ J)
    -- the range of the displacement
    (hL : -0.56 ≤ L) (hL' : L ≤ 0.26 + 1.2 * v)
    -- (I2)
    (up : 0 ≤ L → R0 a b c v Z e + sig a b c v q * L + 0.044 * L ^ 2 + 0.78 * (v - t - F * L) ≤ R)
    (down : L < 0 → R0 a b c v Z e + sig a b c v q * L + 0.064 * L ^ 2 + 0.78 * (v - t - F * L) ≤ R) :
    0 < R := by
  have hr := cosine_rule hv h0 ht hF
  rcases le_or_gt 0 L with l | l
  · have p := up_pos h hv hF' hr l hL'
    have g := up_ge h hZ he hJ l (by linarith [h.v2])
    linarith [up l]
  · obtain ⟨u, rfl⟩ : ∃ u, L = -u := ⟨-L, by ring⟩
    have p := down_pos h hv hF' hr (by linarith) (by linarith)
    have g := down_ge h hZ he hJ (u := u) (by linarith)
    have := down l
    rw [neg_sq] at this
    linarith

/-! ### The score of the face -/

open Ch2 in
theorem ref_of {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hs : a + b + c ≤ 0.26) :
    Ref a b c (vv a b c) (qst a b c) := by
  have hl : Lifts a b c := ⟨a0, by linarith, b0, by linarith, c0, by linarith, by linarith⟩
  obtain ⟨-, v2, -, -, -, -, q1, -, q3, q4, q5⟩ := Ch2B.refBounds a b c hl
  have e1 := Ch2B.ct_lo a0 b0
  have e2 := Ch2B.ct_lo c0 a0
  have y0 : 0 ≤ (b + c) / 2 := by linarith
  have lo : a + (b + c) / 2 - 3 * a * ((b + c) / 2) ≤ vv a b c := by unfold vv; linarith
  have ay := mul_nonneg a0 y0
  have h1 : a ^ 2 + ((b + c) / 2) ^ 2 ≤ (a + (b + c) / 2 - 3 * a * ((b + c) / 2)) ^ 2 := by
    nlinarith [mul_nonneg ay (by linarith : 0 ≤ 0.26 - a - (b + c) / 2)]
  have h2 : 0 ≤ a + (b + c) / 2 - 3 * a * ((b + c) / 2) := by nlinarith
  refine ⟨a0, b0, c0, hs, lo, v2, by nlinarith, h1.trans (pow_le_pow_left₀ h2 lo 2), q1.trans q3, ?_⟩
  -- `q_*` has the sign of `q` and `|q_*| ≤ |q|`
  have e : b - c = 2 * (1 - (b + c) / 2) * qq b c := by
    unfold qq; rw [mul_div_cancel₀]; linarith
  have k : qst a b c ^ 2 ≤ qq b c * qst a b c := by
    have hy : 0 < 2 * (1 - (b + c) / 2) := by linarith
    rcases le_total c b with hcb | hcb
    · have p := (q4 hcb).1
      have p' : 0 ≤ qq b c := div_nonneg (by linarith) hy.le
      rw [abs_of_nonneg p, abs_of_nonneg p'] at q1
      nlinarith
    · have p := q5 hcb
      have p' : qq b c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hy.le
      rw [abs_of_nonpos p, abs_of_nonpos p'] at q1
      nlinarith
  rw [e]
  have := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ 0.46 * (1 - (b + c) / 2))
  linarith

end KeplerHand.Ins.Collect

namespace KeplerHand.Ins
open Ch2

/-- the root of the Gram determinant at the reference -/
theorem F0_eq {a b c : ℝ} (h : Collect.Ref a b c (vv a b c) (qst a b c)) :
    F0 a b c = Collect.F0 (vv a b c) (qst a b c) := by
  have v0 := h.v0; have v2 := h.v2
  have e : ct a b - ct c a = qst a b c * (1 - vv a b c) := by
    unfold qst; rw [div_mul_cancel₀]; linarith
  have eX : ct c a = (1 + vv a b c - qst a b c * (1 - vv a b c)) / 2 := by
    rw [← e]; unfold vv; ring
  have eY : ct a b = (1 + vv a b c + qst a b c * (1 - vv a b c)) / 2 := by
    rw [← e]; unfold vv; ring
  have q2 := h.q2
  unfold F0 Collect.F0
  rw [eX, eY]
  generalize vv a b c = v at *
  generalize qst a b c = q at *
  have : gramD v ((1 + v - q * (1 - v)) / 2) ((1 + v + q * (1 - v)) / 2) =
      (1 - v) ^ 2 * ((1 + v) / 2) * (1 - q ^ 2) := by unfold gramD; ring
  rw [this, sqrt_mul (by have : 0 ≤ (1 + v) / 2 := by linarith
                         positivity), sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]

/-- **"Collecting terms"**: the interior estimate at two contacts, from (I2). -/
theorem collected : Collected := by
  intro hI a b c t h
  obtain ⟨l0, l1, i2⟩ := hI a b c t h
  have r := Collect.ref_of h.a0 h.b0 h.c0 h.sum
  have hT := h.tri
  have hv : vv a b c = ct c a + ct a b - 1 := rfl
  have hq15 : |(ct a b - ct c a) / (1 - (ct c a + ct a b - 1))| ≤ 0.15 :=
    r.skew.trans (by linarith [r.sum, r.a0])
  obtain ⟨T0, g0, z0, J, J0, -, eJ⟩ := Ch2B.refAngles sgnArctan hT.lo₂ hT.hi₂ hT.lo₃ hT.hi₃
    (hv ▸ r.v0) (by linarith [r.v2]) hq15
  rw [← hv] at T0 g0 z0 eJ
  have eq : (ct a b - ct c a) / (1 - vv a b c) = qst a b c := rfl
  rw [eq] at z0 eJ
  have hX := hT.lo₂; have hX' := hT.hi₂; have hY := hT.lo₃; have hY' := hT.hi₃
  have sX := sqrt_pos.2 (by nlinarith : 0 < 1 - ct c a ^ 2)
  have sY := sqrt_pos.2 (by nlinarith : 0 < 1 - ct a b ^ 2)
  have key : ∀ s, TriDots s (ct c a) (ct a b) →
      s = ct c a * ct a b + √(1 - ct c a ^ 2) * √(1 - ct a b ^ 2) * cos (ang s (ct c a) (ct a b)) := by
    intro s hs
    rw [cosAng _ _ _ hs]; field_simp; ring
  have hF : F0 a b c = √(1 - ct c a ^ 2) * √(1 - ct a b ^ 2) *
      sin (ang (vv a b c) (ct c a) (ct a b)) := by
    rw [sinAng _ _ _ T0]; unfold F0; field_simp
  have p := Collect.collect (t := t) (L := Ldis a b c t) r hv (key _ T0)
    (by have := key t hT
        rw [show ang t (ct c a) (ct a b) = ang (vv a b c) (ct c a) (ct a b) + Ldis a b c t by
          unfold Ldis; ring] at this
        exact this)
    hF (F0_eq r) (by linarith) eJ J0 l0 l1 (R := insScoreIn a b c t (ct c a) (ct a b)) ?_ ?_
  · exact p.le
  all_goals
    intro hl
    have e0 : insScoreIn a b c (vv a b c) (ct c a) (ct a b) = Collect.R0 a b c (vv a b c)
        (ang (vv a b c) (ct c a) (ct a b))
        (ang (ct c a) (ct a b) (vv a b c) - ang (ct a b) (vv a b c) (ct c a)) := by
      unfold insScoreIn Collect.R0 Collect.Mm insD
      rw [g0]; unfold sgnAng at g0; linear_combination (2 + 0.46 * (b + c)) * g0
    have e1 : sig a b c = Collect.sig a b c (vv a b c) (qst a b c) := by
      unfold sig Collect.sig Mi Collect.Mm; rw [F0_eq r]
    rw [e0, e1] at i2
  · rwa [ite_eq_left hl] at i2
  · rwa [ite_eq_right (not_le.2 hl)] at i2

end KeplerHand.Ins
