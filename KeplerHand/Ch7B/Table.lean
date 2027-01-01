module

public import KeplerHand.Ch7B.Defs
public import KeplerHand.Circle

/-! Chapter 7, Section 3: the bound (I3) and its table of six rectangles.

* `cost`: the left side of (I3) in `(h, X)`; `bang h X` is `β(φ)` there.
* `rect`: the monotonicity rule printed after (I3) for a rectangle `[l,u] × [m,n]`.
* `r11` ... `r32`: the six entries `.838 .864 / .802 .796 / .913 .851`.
* `I3`: the bound `.925`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

/-- `β(φ) = arccos (h √((1-X)/((1-h²)(1+X))))` -/
noncomputable def bang (h X : ℝ) : ℝ := arccos (h * √((1 - X) / ((1 - h ^ 2) * (1 + X))))

/-- the left side of (I3) -/
noncomputable def cost (h X : ℝ) : ℝ :=
  0.46 * (Astar - bang h X) + (2.22 * (2 / h) ^ (1 / 3 : ℝ) - 4.92 * h / (1 + X)) /
    (4 * √((1 - X) * (1 + X - 2 * h ^ 2)))

/-- "use `u, m` in `β(φ)`, `l, n` in the numerator, `u` and the worse of `m, n` in the
denominator by concavity" -/
theorem rect {l u m n T e h X : ℝ} (l0 : 0 < l) (u1 : u < 1) (m0 : 0 < m) (n1 : n < 1)
    (h0 : l ≤ h) (h1 : h ≤ u) (X0 : m ≤ X) (X1 : X ≤ n) (e0 : 0 < e)
    (em : e ≤ (1 - m) * (1 + m - 2 * u ^ 2)) (en : e ≤ (1 - n) * (1 + n - 2 * u ^ 2))
    (N0 : 0 ≤ 2.22 * (2 / l) ^ (1 / 3 : ℝ) - 4.92 * l / (1 + n))
    (hT : 0.46 * (Astar - bang u m) + (2.22 * (2 / l) ^ (1 / 3 : ℝ) - 4.92 * l / (1 + n)) /
      (4 * √e) ≤ T) : cost h X ≤ T := by
  have hh : 0 < h := by linarith
  have sq : h ^ 2 ≤ u ^ 2 := by gcongr
  have pu : 0 < 1 - u ^ 2 := by nlinarith
  have b : bang u m ≤ bang h X := by
    refine arccos_le_arccos (mul_le_mul h1 (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by linarith))
    exact div_le_div₀ (by linarith) (by linarith) (by nlinarith)
      (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  have N : 2.22 * (2 / h) ^ (1 / 3 : ℝ) - 4.92 * h / (1 + X) ≤
      2.22 * (2 / l) ^ (1 / 3 : ℝ) - 4.92 * l / (1 + n) := by
    have a1 : (2 / h) ^ (1 / 3 : ℝ) ≤ (2 / l) ^ (1 / 3 : ℝ) :=
      rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) l0 h0) (by norm_num)
    have a2 : 4.92 * l / (1 + n) ≤ 4.92 * h / (1 + X) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have E : e ≤ (1 - X) * (1 + X - 2 * h ^ 2) := by
    -- concave in `X`
    have c1 : e ≤ (1 - X) * (1 + X - 2 * u ^ 2) := by
      rcases le_total (X + m) (2 * u ^ 2) with q | q
      · have := mul_nonneg (sub_nonneg.2 X0) (sub_nonneg.2 q); nlinarith
      · rcases le_total (X + n) (2 * u ^ 2) with q' | q'
        · have := mul_nonneg (sub_nonneg.2 X0) (sub_nonneg.2 (show X + m ≤ 2 * u ^ 2 by linarith))
          nlinarith
        · have := mul_nonneg (sub_nonneg.2 X1) (sub_nonneg.2 q'); nlinarith
    have := mul_nonneg (show 0 ≤ 1 - X by linarith) (sub_nonneg.2 sq)
    linarith
  have F : 4 * √e ≤ 4 * √((1 - X) * (1 + X - 2 * h ^ 2)) := by
    have := Real.sqrt_le_sqrt E; linarith
  have := div_le_div₀ N0 N (by positivity) F
  unfold cost; linarith

variable {h X : ℝ}
theorem r11 (h0 : 0.63 ≤ h) (h1 : h ≤ 0.73) (X0 : 0.5 ≤ X) (X1 : X ≤ 0.565) : cost h X ≤ 0.838 :=
  rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1 X0 X1
    (e := 0.2171) (by norm_num) (by norm_num) (by norm_num) (by num_bound) (by unfold bang; num_bound)
theorem r12 (h0 : 0.63 ≤ h) (h1 : h ≤ 0.73) (X0 : 0.565 ≤ X) (X1 : X ≤ 0.63) : cost h X ≤ 0.864 :=
  rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1 X0 X1
    (e := 0.208754) (by norm_num) (by norm_num) (by norm_num) (by num_bound) (by unfold bang; num_bound)
theorem r21 (h0 : 0.73 ≤ h) (h1 : h ≤ 0.79) (X0 : 0.5 ≤ X) (X1 : X ≤ 0.565) : cost h X ≤ 0.802 :=
  rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1 X0 X1
    (e := 0.1259) (by norm_num) (by norm_num) (by norm_num) (by num_bound) (by unfold bang; num_bound)
theorem r22 (h0 : 0.73 ≤ h) (h1 : h ≤ 0.79) (X0 : 0.565 ≤ X) (X1 : X ≤ 0.63) : cost h X ≤ 0.796 :=
  rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1 X0 X1
    (e := 0.137808) (by norm_num) (by norm_num) (by norm_num) (by num_bound) (by unfold bang; num_bound)
theorem r31 (h0 : 0.79 ≤ h) (h1 : h ≤ 0.834) (X0 : 0.5 ≤ X) (X1 : X ≤ 0.565) : cost h X ≤ 0.913 :=
  rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1 X0 X1
    (e := 0.054444) (by norm_num) (by norm_num) (by norm_num) (by num_bound) (by unfold bang; num_bound)
theorem r32 (h0 : 0.79 ≤ h) (h1 : h ≤ 0.834) (X0 : 0.565 ≤ X) (X1 : X ≤ 0.63) : cost h X ≤ 0.851 :=
  rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1 X0 X1
    (e := 0.07564128) (by norm_num) (by norm_num) (by norm_num) (by num_bound) (by unfold bang; num_bound)

/-- (I3) -/
theorem I3 (h0 : 0.63 ≤ h) (h1 : h ≤ 0.834) (X0 : 0.5 ≤ X) (X1 : X ≤ 0.63) : cost h X < 0.925 := by
  rcases le_total X 0.565 with x | x
  · rcases le_total h 0.73 with y | y
    · linarith [r11 h0 y X0 x]
    · rcases le_total h 0.79 with z | z
      · linarith [r21 y z X0 x]
      · linarith [r31 z h1 X0 x]
  · rcases le_total h 0.73 with y | y
    · linarith [r12 h0 y x X1]
    · rcases le_total h 0.79 with z | z
      · linarith [r22 y z x X1]
      · linarith [r32 z h1 x X1]

/-- `β(φ)` in terms of the dot, for a positive complement -/
theorem circB_eq_bang {h s : ℝ} (h0 : 0 < h) (h1 : h < 1) (s0 : 0 ≤ s) (s1 : s < π / 2) :
    circB h s = bang h (circT h s) := by
  have c : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], s1⟩
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have S := circS_pos h0 h1 s
  have b0 : 0 ≤ circB h s :=
    arctan_nonneg.2 (div_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two s0 s1.le) h0.le)
  have b1 : circB h s ≤ π := (arctan_lt_pi_div_two _).le.trans (by linarith [pi_pos])
  rw [← arccos_cos b0 b1, cos_circB h0 h1 c, bang]
  congr 1
  rw [mul_div_assoc]; congr 1
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by
    have : 0 ≤ 1 - circT h s := by unfold circT; nlinarith [mul_nonneg p0.le (sq_nonneg (cos s))]
    have : 0 < 1 + circT h s := by linarith [circT_gt h0 h1 s]
    positivity) (by positivity), div_mul_div_comm, Real.mul_self_sqrt S.le,
    show 1 - circT h s = 2 * (1 - h ^ 2) * cos s ^ 2 by unfold circT; ring,
    show 1 + circT h s = 2 * circS h s by rw [circT_eq]; ring]
  field_simp

end KeplerHand.Ch7B
