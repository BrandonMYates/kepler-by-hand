module

public import KeplerHand.Strip.Expr
public import KeplerHand.Strip.SpeedBound

/-! Chapter 16: the two angular speeds (1), and the rows of the clipping table.
Dots `t = 11/27 - s`, `v = 1/2 - y`, `T = (1+u)/2`. -/

@[expose] public section

namespace KeplerHand.Strip
open StripBern Real

/-- the strip in the variables `s = x - k, y, u` -/
structure Box (s y u : ℝ) : Prop where
  s0 : 0 ≤ s
  s1 : s ≤ 615/1000
  y0 : 0 ≤ y
  y1 : y ≤ 5/54
  u0 : 0 ≤ u
  u1 : u ≤ 26/100

noncomputable def dD (s y u : ℝ) : ℝ := gramD (11/27 - s) (1/2 - y) ((1 + u) / 2)
/-- `P = ∂α₁`, `Q = ∂α₂` -/
noncomputable def spP (s y u : ℝ) : ℝ :=
  (1 - (1 + u) / 2 - (1/2 - y - (11/27 - s)) * (1/2 - y)) / ((1 - (1/2 - y) ^ 2) * √(dD s y u))
noncomputable def spQ (s y u : ℝ) : ℝ :=
  (1 - (1 + u) / 2 + (1/2 - y - (11/27 - s)) * (11/27 - s)) / ((1 - (11/27 - s) ^ 2) * √(dD s y u))
noncomputable def lowP (s u : ℝ) : ℝ := 71/100 - 94/100 * (5/54 + s) + 1/2 * (26/100 - u)
noncomputable def lowQ (s u : ℝ) : ℝ :=
  664/1000 - 276/1000 * (5/54 + s) + (531/1000 - 3/4 * (5/54 + s)) * (26/100 - u)

variable {s y u : ℝ}

theorem rg (h : Box s y u) : Rg (11/27 - s) (1/2 - y) ((1 + u) / 2) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  constructor <;> linarith
theorem dD_pos (h : Box s y u) : 0 < dD s y u := det_pos (rg h)

theorem triDots (h : Box s y u) : TriDots (11/27 - s) (1/2 - y) ((1 + u) / 2) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, dD_pos ⟨a, b, c, d, e, f⟩⟩

theorem v_pos (h : Box s y u) : 0 < 1 - (1/2 - y) ^ 2 := by nlinarith [h.y0, h.y1]
theorem t_pos (h : Box s y u) : 0 < 1 - (11/27 - s) ^ 2 := by nlinarith [h.s0, h.s1]

theorem lowP_nn (h : Box s y u) : 0 ≤ lowP s u := by
  unfold lowP; linarith [h.s1, h.u1]
theorem lowQ_nn (h : Box s y u) : 0 ≤ lowQ s u := by
  have : 0 ≤ (531/1000 - 3/4 * (5/54 + s)) * (26/100 - u) :=
    mul_nonneg (by linarith [h.s1]) (by linarith [h.u1])
  unfold lowQ; linarith [h.s1]

/-- (1) -/
theorem P_lo (h : Box s y u) : lowP s u ≤ spP s y u := by
  have := P_ge (rg h) (by linarith [h.s1])
  unfold sp at this; unfold lowP spP dD; norm_num at this ⊢; linarith
theorem Q_lo (h : Box s y u) : lowQ s u ≤ spQ s y u := by
  have := Q_ge (rg h) (by linarith [h.s1])
  unfold sp at this
  rw [det_swap] at this
  have e : 1 - (1 + u) / 2 - (11/27 - s - (1/2 - y)) * (11/27 - s) =
    1 - (1 + u) / 2 + (1/2 - y - (11/27 - s)) * (11/27 - s) := by ring
  rw [e] at this
  refine le_trans (le_of_eq ?_) this
  unfold lowQ; ring
theorem P_hi (h : Box s y u) : spP s y u ≤ 12/10 := by
  have := P_le (rg h)
  unfold sp at this; unfold spP dD; norm_num at this ⊢; linarith
theorem Q_hi (h : Box s y u) : spQ s y u ≤ 12/10 := by
  have := Q_le (rg h)
  unfold sp at this
  rw [det_swap] at this
  have e : 1 - (1 + u) / 2 - (11/27 - s - (1/2 - y)) * (11/27 - s) =
    1 - (1 + u) / 2 + (1/2 - y - (11/27 - s)) * (11/27 - s) := by ring
  rw [e] at this
  refine le_trans this (by norm_num)

/-! ### Clipping -/

theorem Astar_bounds : π / 4 < Astar ∧ Astar < π / 2 := by
  constructor
  · unfold Astar
    rw [show π / 4 = arccos (√2 / 2) by
      rw [← cos_pi_div_four, arccos_cos (by positivity) (by linarith [pi_pos])]]
    apply arccos_lt_arccos (by norm_num) _ (by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg 2])
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  · unfold Astar; rw [arccos_lt_pi_div_two]; norm_num
theorem Ggap_pos : 0 < Ggap := by
  have h5 := sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h0 := sqrt_nonneg 5
  have hc : cos (2 * (π / 5)) = 2 * ((1 + √5) / 4) ^ 2 - 1 := by rw [cos_two_mul, cos_pi_div_five]
  have : Astar < 2 * (π / 5) := by
    unfold Astar
    rw [← arccos_cos (show 0 ≤ 2 * (π / 5) by positivity) (by linarith [pi_pos]), hc]
    apply arccos_lt_arccos (by nlinarith) _ (by norm_num)
    have : √5 < 7/3 := by rw [sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  unfold Ggap; linarith
theorem AG : Astar + Ggap = arccos (17/81) := by
  have hc : cos Astar = 1/3 := cos_arccos (by norm_num) (by norm_num)
  have h2 : cos (2 * Astar) = -7/9 := by rw [cos_two_mul, hc]; norm_num
  have : cos (Astar + Ggap) = 17/81 := by
    rw [show Astar + Ggap = 2 * π - 2 * (2 * Astar) by unfold Ggap; ring, cos_two_pi_sub, cos_two_mul, h2]
    norm_num
  rw [← this, arccos_cos] <;> unfold Ggap <;> linarith [Astar_bounds.1, Astar_bounds.2]

theorem ang_arg {a b c : ℝ} (h : TriDots a b c) :
    0 < √((1 - b ^ 2) * (1 - c ^ 2)) ∧ ang a b c = arccos ((a - b * c) / √((1 - b ^ 2) * (1 - c ^ 2))) ∧
      -√((1 - b ^ 2) * (1 - c ^ 2)) ≤ a - b * c ∧ a - b * c ≤ √((1 - b ^ 2) * (1 - c ^ 2)) := by
  have hb : 0 < 1 - b ^ 2 := by nlinarith [h.lo₂, h.hi₂]
  have hc : 0 < 1 - c ^ 2 := by nlinarith [h.lo₃, h.hi₃]
  have := h.pos
  rw [gramD_eq] at this
  refine ⟨sqrt_pos.2 (mul_pos hb hc), by unfold ang; rw [sqrt_mul hb.le], ?_⟩
  exact abs_le.1 (abs_le_sqrt (by linarith))
theorem of_ang_le {a b c q : ℝ} (hq : -1 ≤ q) (hq1 : q ≤ 1)
    (h : TriDots a b c) (hle : ang a b c ≤ arccos q) : q * √((1 - b ^ 2) * (1 - c ^ 2)) ≤ a - b * c := by
  obtain ⟨hr, he, h1, h2⟩ := ang_arg h
  by_contra hn
  push Not at hn
  rw [he] at hle
  exact absurd (arccos_lt_arccos (by rw [le_div_iff₀ hr]; linarith) ((div_lt_iff₀ hr).2 hn) hq1) (not_lt.2 hle)
theorem of_le_ang {a b c q : ℝ} (hq : -1 ≤ q) (hq1 : q ≤ 1)
    (h : TriDots a b c) (hle : arccos q ≤ ang a b c) : a - b * c ≤ q * √((1 - b ^ 2) * (1 - c ^ 2)) := by
  obtain ⟨hr, he, h1, h2⟩ := ang_arg h
  by_contra hn
  push Not at hn
  rw [he] at hle
  exact absurd (arccos_lt_arccos hq ((lt_div_iff₀ hr).2 hn) (by rw [div_le_iff₀ hr]; linarith)) (not_lt.2 hle)

/-- `√(1-w²)` is concave: the chord -/
theorem circ {p q z : ℝ} (hp : p ^ 2 ≤ 1) (hq : q ^ 2 ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 - z) * √(1 - p ^ 2) + z * √(1 - q ^ 2) ≤ √(1 - ((1 - z) * p + z * q) ^ 2) := by
  apply le_sqrt_of_sq_le
  have a := sq_sqrt (sub_nonneg.2 hp)
  have b := sq_sqrt (sub_nonneg.2 hq)
  have c : √(1 - p ^ 2) * √(1 - q ^ 2) ≤ 1 - p * q := by
    have : 0 ≤ (√(1 - p ^ 2) - √(1 - q ^ 2)) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (p - q)]
  have := mul_le_mul_of_nonneg_left c (mul_nonneg hz (sub_nonneg.2 hz1))
  linear_combination 2 * this + (1 - z) ^ 2 * a + z ^ 2 * b

/-- the bound in the first row, by separate concavity and the corners -/
theorem row1_aux {v T : ℝ} (h : 11/27 ≤ v) (h' : v ≤ 1/2) (hT : 1/2 ≤ T) (hT' : T ≤ 63/100) :
    11/27 + 0.137 * (2 * T - 1) - 0.408 * (1/2 - v) ≤ T * v + 17/81 * (√(1 - T ^ 2) * √(1 - v ^ 2)) := by
  -- the corners
  have corner : ∀ T v m : ℝ, 0 ≤ m → 0 ≤ 1 - T ^ 2 → m ^ 2 ≤ (1 - T ^ 2) * (1 - v ^ 2) →
      m ≤ √(1 - T ^ 2) * √(1 - v ^ 2) := fun T v m h0 h1 h2 => by
    rw [← sqrt_mul h1]; exact le_sqrt_of_sq_le h2
  have c1 := corner (1/2) (11/27) 0.7908 (by norm_num) (by norm_num) (by norm_num)
  have c2 := corner (1/2) (1/2) 0.75 (by norm_num) (by norm_num) (by norm_num)
  have c3 := corner (63/100) (11/27) 0.709 (by norm_num) (by norm_num) (by norm_num)
  have c4 := corner (63/100) (1/2) 0.669 (by norm_num) (by norm_num) (by norm_num)
  -- concave in `T` at both ends in `v`, then in `v`
  obtain ⟨z, hz, hz1, rfl⟩ : ∃ z, 0 ≤ z ∧ z ≤ 1 ∧ T = (1 - z) * (1/2) + z * (63/100) :=
    ⟨(T - 1/2) / 0.13, by apply div_nonneg <;> linarith, by rw [div_le_one (by norm_num)]; linarith, by ring⟩
  obtain ⟨r, hr, hr1, rfl⟩ : ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ v = (1 - r) * (11/27) + r * (1/2) :=
    ⟨(v - 11/27) / (5/54), by apply div_nonneg <;> linarith, by rw [div_le_one (by norm_num)]; linarith, by ring⟩
  have kT := circ (p := 1/2) (q := 63/100) (by norm_num) (by norm_num) hz hz1
  have kv := circ (p := 11/27) (q := 1/2) (by norm_num) (by norm_num) hr hr1
  have z' : 0 ≤ 1 - z := by linarith
  have r' : 0 ≤ 1 - r := by linarith
  have k := mul_le_mul kT kv (by positivity) (sqrt_nonneg _)
  have d1 := mul_le_mul_of_nonneg_left c1 (mul_nonneg z' r')
  have d2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg z' hr)
  have d3 := mul_le_mul_of_nonneg_left c3 (mul_nonneg hz r')
  have d4 := mul_le_mul_of_nonneg_left c4 (mul_nonneg hz hr)
  have e1 := mul_nonneg z' r'
  have e2 := mul_nonneg z' hr
  have e3 := mul_nonneg hz r'
  have e4 := mul_nonneg hz hr
  linarith

/-- first row: where `α₁ ≤ A_* + G` -/
theorem row1 (h : Box s y u) (ha : ang (11/27 - s) (1/2 - y) ((1 + u) / 2) ≤ Astar + Ggap) :
    1000/408 * (s + 137/1000 * u) ≤ y := by
  rw [AG] at ha
  have h1 := of_ang_le (by norm_num) (by norm_num) (triDots h) ha
  rw [sqrt_mul (v_pos h).le] at h1
  have := row1_aux (v := 1/2 - y) (T := (1 + u) / 2) (by linarith [h.y1]) (by linarith [h.y0])
    (by linarith [h.u0]) (by linarith [h.u1])
  linarith

/-- second row: where `α₂ ≥ A_*` -/
theorem row2 (h : Box s y u) (ha : Astar ≤ ang (1/2 - y) ((1 + u) / 2) (11/27 - s)) :
    63/100 * (5/54 + s) - 74/1000 ≤ y := by
  have h1 := of_le_ang (by norm_num) (by norm_num) (triDots h).rot ha
  have hT0 : 1/2 ≤ (1 + u) / 2 := by linarith [h.u0]
  have hT1 : (1 + u) / 2 ≤ 63/100 := by linarith [h.u1]
  have hv : 11/27 ≤ 1/2 - y := by linarith [h.y1]
  have ht : -(2076/10000) ≤ 11/27 - s := by linarith [h.s1]
  have ht1 : 11/27 - s ≤ 11/27 := by linarith [h.s0]
  suffices 1/2 - y ≤ 63/100 * (11/27 - s) + 259/1000 by linarith
  generalize (1 + u) / 2 = T at *
  generalize 11/27 - s = t at *
  generalize 1/2 - y = v at *
  have hT : 0 ≤ 1 - T ^ 2 := by nlinarith
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  rw [sqrt_mul hT] at h1
  have a := sq_sqrt hT
  have b := sq_sqrt ht2
  have a0 := sqrt_nonneg (1 - T ^ 2)
  have b0 := sqrt_nonneg (1 - t ^ 2)
  generalize √(1 - T ^ 2) = A at *
  generalize √(1 - t ^ 2) = B at *
  -- the case `t ≤ .24` is impossible by Cauchy's inequality
  have t24 : 24/100 < t := by
    by_contra hn
    push Not at hn
    have c : (T * t + A * (B / 3)) ^ 2 ≤ (T ^ 2 + A ^ 2) * (t ^ 2 + (B / 3) ^ 2) := by
      nlinarith [sq_nonneg (T * (B / 3) - A * t)]
    rw [a, show T ^ 2 + (1 - T ^ 2) = 1 by ring, one_mul, div_pow, b] at c
    have : t ^ 2 ≤ (24/100) ^ 2 := by nlinarith
    nlinarith
  -- tangent to `√(1-T²)/3` and `√(1-t²) ≤ 1 - t²/2`
  have k1 : A / 3 ≤ 259/1000 + 271/1000 * (63/100 - T) := by
    have : A ≤ 3 * (259/1000 + 271/1000 * (63/100 - T)) := by
      apply le_of_sq_le_sq _ (by nlinarith)
      rw [a]; nlinarith [sq_nonneg (63/100 - T)]
    linarith
  have k2 : B ≤ 1 - t ^ 2 / 2 := by
    apply le_of_sq_le_sq _ (by nlinarith)
    rw [b]; nlinarith [sq_nonneg (t ^ 2)]
  have k3 : A / 3 * B ≤ (259/1000 + 271/1000 * (63/100 - T)) * (1 - t ^ 2 / 2) :=
    mul_le_mul k1 k2 b0 (by nlinarith)
  have k4 : 0 ≤ (63/100 - T) * (t - 24/100) := mul_nonneg (by linarith) (by linarith)
  have k5 : 0 ≤ (63/100 - T) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
  nlinarith

/-- the third credit vanishes: `cos α₃ ≥ (1/2 - tv)/(1 - tv) ≥ 1/3` -/
theorem ang3_le (h : Box s y u) : ang ((1 + u) / 2) (11/27 - s) (1/2 - y) ≤ Astar := by
  obtain ⟨hr, he, h1, h2⟩ := ang_arg (triDots h).rot.rot
  have hv := v_pos h
  have ht := t_pos h
  have tv : (11/27 - s) * (1/2 - y) ≤ 1/4 := by
    nlinarith [h.s0, h.s1, h.y0, h.y1, mul_nonneg h.s0 (by linarith [h.y1] : 0 ≤ 1/2 - y)]
  have hu := h.u0
  have : √((1 - (11/27 - s) ^ 2) * (1 - (1/2 - y) ^ 2)) ≤ 1 - (11/27 - s) * (1/2 - y) := by
    rw [sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (11/27 - s - (1/2 - y))]
  rw [he]; unfold Astar
  apply arccos_le_arccos
  rw [le_div_iff₀ hr]
  linarith

end KeplerHand.Strip
