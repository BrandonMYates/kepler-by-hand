module

public import KeplerHand.Ch8A.Below5

/-! Chapter 8, Section 2, "Below the switch on HM, HX": the three rows of the last table, and
`hexBelow : HexBelow`. In each row `a` is the lift at the opposite vertex, `b` the lift at `H`,
`c` the lift at the other endpoint, `y = (b+c)/2`. -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Supported

/-- comparison of coefficients: the difference of the two sides is a polynomial in `a, b, c` all of
whose coefficients are nonnegative -/
local macro "coeffs " ha:term:max hb:term:max hc:term:max : tactic => `(tactic|
  linarith [mul_nonneg $ha $ha, mul_nonneg $ha $hb, mul_nonneg $ha $hc, mul_nonneg $hb $hb,
    mul_nonneg $hb $hc, mul_nonneg $hc $hc, $ha, $hb, $hc])

/-- "absorb squares using `a + b + c ≤ .26`" -/
theorem absorb {a b c l m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (l * a + m * b + n * c) * (a + b + c) ≤ (l * a + m * b + n * c) * 0.26 :=
  mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### The table (polynomial bounds) -/
section
variable {a b c : ℝ}

theorem tabM_R (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    0.097 ≤ (0.98 + 0.72 * a) * 0.67967381889 - (2.05 + 0.26 * b + 0.95 * c) * 0.5512855985 / 2
      + (0.965 * a + 0.89 * b + 0.94 * c)
      - (2.005 * 0.4714045209 + 0) * (a + (b + c) / 2 - 1.1 * a * (b + c))
      - 0.4714045209 * (0.72 * a + 0.13 * b + 0.475 * c) * (a + (b + c) / 2)
      + 0.169 * 2.005 * (a ^ 2 + ((b + c) / 2) ^ 2)
      - 0.16 * 2.1922 * (0.575 * (b - c)) ^ 2 - 0.99 * ((0.2175 - 0.12875 * c) * c) := by
  -- the printed form `R ≥ .101 - .010c - .016c²`
  have q : 0.101 - 0.010 * c - 0.016 * c ^ 2 ≤ (0.98 + 0.72 * a) * 0.67967381889
      - (2.05 + 0.26 * b + 0.95 * c) * 0.5512855985 / 2
      + (0.965 * a + 0.89 * b + 0.94 * c)
      - (2.005 * 0.4714045209 + 0) * (a + (b + c) / 2 - 1.1 * a * (b + c))
      - 0.4714045209 * (0.72 * a + 0.13 * b + 0.475 * c) * (a + (b + c) / 2)
      + 0.169 * 2.005 * (a ^ 2 + ((b + c) / 2) ^ 2)
      - 0.16 * 2.1922 * (0.575 * (b - c)) ^ 2 - 0.99 * ((0.2175 - 0.12875 * c) * c) := by
    have := absorb ha hb hc he (l := 0.001) (m := 0.062) (n := 0) (by norm_num) (by norm_num) le_rfl
    coeffs ha hb hc
  have c2 : c ^ 2 ≤ 0.26 ^ 2 := pow_le_pow_left₀ hc (by linarith) 2
  linarith
theorem tabM_Dp (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    -0.035 ≤ (0.98 + 0.72 * a) + (2.05 + 0.26 * b + 0.95 * c) / 2
      - (2.05 + 0.26 * b + 0.95 * c) * 0.921009 * (1 + (a + (b + c) / 2) / 3)
      + (0.2175 - 0.12875 * c) * c := by
  -- the printed form `D₊ ≥ .116 - .50(b+c) - .30(a+b+c)²`
  have q : 0.116 - 0.50 * (b + c) - 0.30 * (a + b + c) ^ 2 ≤
      (0.98 + 0.72 * a) + (2.05 + 0.26 * b + 0.95 * c) / 2
      - (2.05 + 0.26 * b + 0.95 * c) * 0.921009 * (1 + (a + (b + c) / 2) / 3)
      + (0.2175 - 0.12875 * c) * c := by coeffs ha hb hc
  have s2 : (a + b + c) ^ 2 ≤ 0.26 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith
theorem tabM_Dm (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    (0.98 + 0.72 * a) + (2.05 + 0.26 * b + 0.95 * c) / 2
      - (2.05 + 0.26 * b + 0.95 * c) * 0.921006 * (1 + 0.308 * a)
      + (0.2175 - 0.12875 * c) * c ≤ 0.154 := by
  -- the printed form `D₋ ≤ .117 + .139a`
  have q : (0.98 + 0.72 * a) + (2.05 + 0.26 * b + 0.95 * c) / 2
      - (2.05 + 0.26 * b + 0.95 * c) * 0.921006 * (1 + 0.308 * a)
      + (0.2175 - 0.12875 * c) * c ≤ 0.117 + 0.139 * a := by coeffs ha hb hc
  linarith

theorem tabH_R (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    0.0252 + 0.377 * a + 0.154 * b + 0.051 * c ≤
      (1.46 + 0.26 * a) * 0.67967381889 - (2.44 + 0.26 * b + 0.72 * c) * 0.5512855985 / 2
      + (0.875 * a + 0.875 * b + 1 * c)
      - (2.68 * 0.4714045209 + -0.589) * (a + (b + c) / 2 - 1.1 * a * (b + c))
      - 0.4714045209 * (0.26 * a + 0.13 * b + 0.36 * c) * (a + (b + c) / 2)
      + 0.169 * 2.68 * (a ^ 2 + ((b + c) / 2) ^ 2)
      - 0.16 * 2.7736 * (0.575 * (b - c)) ^ 2 - 0.99 * ((0.12 - 0.12 * c) * c)
      + -0.589 * (0.5 + (b + c) / 2) := by
  have := absorb ha hb hc he (l := 0) (m := 0.0642) (n := 0) (by norm_num) (by norm_num) (by norm_num)
  coeffs ha hb hc
theorem tabH_Dp (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    0.0135 - 0.324 * a - 0.434 * b - 0.313 * c ≤
      (1.46 + 0.26 * a) + (2.44 + 0.26 * b + 0.72 * c) / 2
      - (2.25 + 0.25 * b + 0.45 * c) * (1 + (a + (b + c) / 2) / 3)
      + -0.589 * (0.70711 - 0.2828 * (a + (b + c) / 2)) + (0.12 - 0.12 * c) * c := by
  -- the quadratic part is at least `-(.084b + .195c)(a+b+c)`
  have := absorb ha hb hc he (l := 0) (m := 0.084) (n := 0.195) (by norm_num) (by norm_num) (by norm_num)
  coeffs ha hb hc
theorem tabH_Dm (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    (1.46 + 0.26 * a) + (2.44 + 0.26 * b + 0.72 * c) / 2
      - (2.25 + 0.25 * b + 0.45 * c) * (1 + 0.308 * a)
      + -0.589 * (0.7071 - 0.462 * (a + (b + c) / 2) - 0.36 * (0.575 * (b - c)) ^ 2)
      + (0.12 - 0.12 * c) * c ≤ 0.0136 + 0.035 * b + 0.167 * c := by
  have := absorb ha hb hc he (l := 0) (m := 0.0702) (n := 0) (by norm_num) (by norm_num) (by norm_num)
  coeffs ha hb hc
/-- "check at the origin and the three axis vertices and use convexity": the square of an affine
function is convex, so on `a, b, c ≥ 0`, `a + b + c ≤ .26` it stays below an affine function if it does
at the four vertices. -/
theorem sq_vertices {p₀ p₁ p₂ p₃ r₀ r₁ r₂ r₃ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ 0.26 - a - b - c) (h₀ : p₀ ^ 2 ≤ r₀) (h₁ : (p₀ + p₁ * 0.26) ^ 2 ≤ r₀ + r₁ * 0.26)
    (h₂ : (p₀ + p₂ * 0.26) ^ 2 ≤ r₀ + r₂ * 0.26) (h₃ : (p₀ + p₃ * 0.26) ^ 2 ≤ r₀ + r₃ * 0.26) :
    (p₀ + p₁ * a + p₂ * b + p₃ * c) ^ 2 ≤ r₀ + r₁ * a + r₂ * b + r₃ * c := by
  -- the weights of the four vertices
  obtain ⟨u, rfl⟩ : ∃ u, a = 0.26 * u := ⟨a / 0.26, by field_simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = 0.26 * v := ⟨b / 0.26, by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ w, c = 0.26 * w := ⟨c / 0.26, by field_simp⟩
  have u0 : 0 ≤ u := by linarith
  have v0 : 0 ≤ v := by linarith
  have w0 : 0 ≤ w := by linarith
  have o0 : 0 ≤ 1 - u - v - w := by linarith
  have convex : (p₀ + p₁ * (0.26 * u) + p₂ * (0.26 * v) + p₃ * (0.26 * w)) ^ 2 ≤
      (1 - u - v - w) * p₀ ^ 2 + u * (p₀ + p₁ * 0.26) ^ 2 + v * (p₀ + p₂ * 0.26) ^ 2
        + w * (p₀ + p₃ * 0.26) ^ 2 := by
    rw [← sub_nonneg]
    have : 0 ≤ (1 - u - v - w) * u * (p₁ * 0.26) ^ 2 + (1 - u - v - w) * v * (p₂ * 0.26) ^ 2
        + (1 - u - v - w) * w * (p₃ * 0.26) ^ 2 + u * v * (p₁ * 0.26 - p₂ * 0.26) ^ 2
        + u * w * (p₁ * 0.26 - p₃ * 0.26) ^ 2 + v * w * (p₂ * 0.26 - p₃ * 0.26) ^ 2 := by positivity
    refine this.trans (le_of_eq ?_)
    ring
  have := mul_le_mul_of_nonneg_left h₀ o0
  have := mul_le_mul_of_nonneg_left h₁ u0
  have := mul_le_mul_of_nonneg_left h₂ v0
  have := mul_le_mul_of_nonneg_left h₃ w0
  linarith
theorem tabH_p (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    (0.0135 - 0.324 * a - 0.434 * b - 0.313 * c) ^ 2 ≤
      0.18 * (0.0252 + 0.377 * a + 0.154 * b + 0.051 * c) := by
  have := sq_vertices (p₀ := 0.0135) (p₁ := -0.324) (p₂ := -0.434) (p₃ := -0.313)
    (r₀ := 0.18 * 0.0252) (r₁ := 0.18 * 0.377) (r₂ := 0.18 * 0.154) (r₃ := 0.18 * 0.051) ha hb hc he
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith
theorem tabH_m (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    (0.0136 + 0.035 * b + 0.167 * c) ^ 2 ≤
      0.18 * (0.0252 + 0.377 * a + 0.154 * b + 0.051 * c) := by
  have := sq_vertices (p₀ := 0.0136) (p₁ := 0) (p₂ := 0.035) (p₃ := 0.167)
    (r₀ := 0.18 * 0.0252) (r₁ := 0.18 * 0.377) (r₂ := 0.18 * 0.154) (r₃ := 0.18 * 0.051) ha hb hc he
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `R_X` -/
def RX (a b c : ℝ) : ℝ := 0.0229 + 0.143 * a + 0.391 * b + 0.221 * c - 0.142 * a ^ 2
  - 0.063 * b ^ 2 - 0.629 * (b * c) + 1.19 * a * (b + c)
theorem tabX_R (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    RX a b c ≤
      (0.59 + 0.95 * a) * 0.67967381889 - (2.44 + 0.26 * b + 0.72 * c) * 0.5512855985 / 2
      + (0.94 * a + 0.89 * b + 0.965 * c)
      - (1.81 * 0.4714045209 + 0.589) * (a + (b + c) / 2 - 1.1 * a * (b + c))
      - 0.4714045209 * (0.95 * a + 0.13 * b + 0.36 * c) * (a + (b + c) / 2)
      + 0.169 * 1.81 * (a ^ 2 + ((b + c) / 2) ^ 2)
      - 0.16 * 2.057 * (0.575 * (b - c)) ^ 2 - 0.99 * ((0.12 - 0.12 * c) * c)
      + 0.589 * (0.5 + 0.5 * (b + c) - 1.5 * (b * c)) := by
  unfold RX; coeffs ha hb hc
theorem tabX_Dp (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    -0.0236 - 0.073 * a - 0.661 * b - 0.551 * c ≤
      (0.59 + 0.95 * a) + (2.44 + 0.26 * b + 0.72 * c) / 2
      - (2.25 + 0.25 * b + 0.45 * c) * (1 + (a + (b + c) / 2) / 3)
      + 0.589 * (0.7071 - 0.462 * (a + (b + c) / 2) - 0.36 * (0.575 * (b - c)) ^ 2)
      + (0.12 - 0.12 * c) * c := by
  -- the quadratic part is at least `-(.112b + .266c)(a+b+c)`
  have := absorb ha hb hc he (l := 0) (m := 0.112) (n := 0.266) (by norm_num) (by norm_num) (by norm_num)
  coeffs ha hb hc
theorem tabX_Dm (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    (0.59 + 0.95 * a) + (2.44 + 0.26 * b + 0.72 * c) / 2
      - (2.25 + 0.25 * b + 0.45 * c) * (1 + 0.308 * a)
      + 0.589 * (0.70711 - 0.3535 * a) + (0.12 - 0.12 * c) * c ≤ 0 := by
  linarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hc hc]
theorem tabX_R0 (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    0.0229 ≤ RX a b c := by
  unfold RX
  have := absorb ha hb hc he (l := 0.142) (m := 0.063) (n := 0.566) (by norm_num) (by norm_num) (by norm_num)
  coeffs ha hb hc
/-- the expansion at `L = P` -/
theorem tabX_exp (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    0.0135 + 0.066 * a + 0.190 * b + 0.048 * c - 0.298 * a ^ 2 - 0.477 * b ^ 2 - 0.348 * c ^ 2
      - 1.391 * (b * c) ≤ RX a b c
        + (-0.0236 - 0.073 * a - 0.661 * b - 0.551 * c) * (0.26 + 1.2 * (a + (b + c) / 2))
        - 0.047 * (0.26 + 1.2 * (a + (b + c) / 2)) ^ 2 := by
  unfold RX; coeffs ha hb hc
/-- the last polynomial of row `X` -/
def PX (a b c : ℝ) : ℝ := 0.0135 + 0.066 * a + 0.190 * b + 0.048 * c - 0.298 * a ^ 2
  - 0.477 * b ^ 2 - 0.348 * c ^ 2 - 1.391 * (b * c)

/-- `PX` is concave on every segment along which `b` and `c` do not move in opposite directions, so
it is at least the smaller of its values at the ends. -/
theorem PX_segment {a b c a' b' c' l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (hs : 0 ≤ (b - b') * (c - c')) (e : 0 < PX a b c) (e' : 0 < PX a' b' c') :
    0 < PX (l * a + (1 - l) * a') (l * b + (1 - l) * b') (l * c + (1 - l) * c') := by
  have l' : 0 ≤ 1 - l := by linarith
  have k : PX (l * a + (1 - l) * a') (l * b + (1 - l) * b') (l * c + (1 - l) * c') =
      l * PX a b c + (1 - l) * PX a' b' c' + l * (1 - l) * (0.298 * (a - a') ^ 2
        + 0.477 * (b - b') ^ 2 + 0.348 * (c - c') ^ 2 + 1.391 * ((b - b') * (c - c'))) := by
    unfold PX; ring
  have q : 0 ≤ l * (1 - l) * (0.298 * (a - a') ^ 2 + 0.477 * (b - b') ^ 2 + 0.348 * (c - c') ^ 2
      + 1.391 * ((b - b') * (c - c'))) := by positivity
  rw [k]
  rcases h0.eq_or_lt with rfl | h0
  · simp only [zero_mul, sub_zero, one_mul, zero_add, add_zero]; exact e'
  · have := mul_pos h0 e
    have := mul_nonneg l' e'.le
    linarith

theorem PX_origin : 0 < PX 0 0 0 := by unfold PX; norm_num
theorem PX_top : 0 < PX 0.26 0 0 := by unfold PX; norm_num
/-- the edge `a = 0`, `c = .26 - b` -/
theorem PX_edge (b : ℝ) : 0 < PX 0 b (0.26 - b) := by
  have e : PX 0 b (0.26 - b) = 0.0024552 - 0.0387 * b + 0.566 * b ^ 2 := by unfold PX; ring
  rw [e]
  have : 0.0024552 - 0.0387 * b + 0.566 * b ^ 2 =
      0.566 * (b - 0.0387 / (2 * 0.566)) ^ 2 + (0.0024552 - 0.0387 ^ 2 / (4 * 0.566)) := by ring
  rw [this]
  have : (0 : ℝ) < 0.0024552 - 0.0387 ^ 2 / (4 * 0.566) := by norm_num
  positivity

/-- the final polynomial of row `X`: "at fixed `b : c` this is concave on each line parallel to the
`a` axis, on `a = 0` and on `a + b + c = .26`. Thus check the origin, `a = .26` and the edge `a = 0`,
`c = .26 - b`." -/
theorem tabX_fin (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ 0.26 - a - b - c) :
    0 < 0.0135 + 0.066 * a + 0.190 * b + 0.048 * c - 0.298 * a ^ 2 - 0.477 * b ^ 2 - 0.348 * c ^ 2
      - 1.391 * (b * c) := by
  change 0 < PX a b c
  -- the part `τ = (b+c)/.26` and the point `(0, b₀, .26 - b₀)` of the edge with the same `b : c`
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (b + c) / 0.26 := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have τ1 : τ ≤ 1 := by rw [hτ, div_le_one (by norm_num)]; linarith
  have τe : b + c = 0.26 * τ := by rw [hτ]; field_simp
  obtain ⟨b₀, hb₀, hc₀, eb, ec⟩ : ∃ b₀, 0 ≤ b₀ ∧ 0 ≤ 0.26 - b₀ ∧ b = τ * b₀ ∧ c = τ * (0.26 - b₀) := by
    rcases τ0.eq_or_lt with h | h
    · exact ⟨0, le_rfl, by norm_num, by rw [← h] at τe ⊢; linarith, by rw [← h] at τe ⊢; linarith⟩
    · refine ⟨b / τ, by positivity, ?_, by field_simp, by field_simp; linarith⟩
      rw [sub_nonneg, div_le_iff₀ h]; linarith
  have bc := mul_nonneg hb₀ hc₀
  -- on `a = 0`
  have low : 0 < PX 0 b c := by
    have := PX_segment τ0 τ1 (by simpa using bc) (PX_edge b₀) PX_origin
    simpa [eb, ec] using this
  -- on `a + b + c = .26`
  have top : 0 < PX (0.26 - b - c) b c := by
    have := PX_segment τ0 τ1 (by simpa using bc) (PX_edge b₀) PX_top
    rw [show τ * 0 + (1 - τ) * 0.26 = 0.26 - b - c by linarith,
      show τ * b₀ + (1 - τ) * 0 = b by linarith,
      show τ * (0.26 - b₀) + (1 - τ) * 0 = c by linarith] at this
    exact this
  -- parallel to the `a` axis
  rcases ha.eq_or_lt with h | h
  · rw [← h]; exact low
  · have p : 0 < 0.26 - b - c := by linarith
    have := PX_segment (l := a / (0.26 - b - c)) (by positivity)
      ((div_le_one p).2 (by linarith)) (by simp) top low
    rw [show a / (0.26 - b - c) * (0.26 - b - c) + (1 - a / (0.26 - b - c)) * 0 = a by field_simp; ring,
      show a / (0.26 - b - c) * b + (1 - a / (0.26 - b - c)) * b = b by ring,
      show a / (0.26 - b - c) * c + (1 - a / (0.26 - b - c)) * c = c by ring] at this
    exact this
end
end KeplerHand.Hex
