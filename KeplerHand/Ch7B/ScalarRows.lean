module

public import KeplerHand.Ch7B.ScalarTheta
public import KeplerHand.Ch7B.ScalarTable

/-! Chapter 7 ("The insertion"), Section 4 "A scalar inequality": the row bounds
`16, 24, 38, 49` (thousandths), from the table and the interpolation criterion with
`K = 3.120 p` on the first two spans and `.65 (3.120 p)` on the last, as `cos .88 < .65`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

theorem row {h A v₁ v₂ v₃ v₄ : ℝ} (h0 : 0.63 ≤ h) (h1 : h ≤ 0.834)
    (e1 : v₁ < insV h (-0.4)) (e2 : v₂ < insV h 0.20) (e3 : v₃ < insV h 0.44) (e4 : v₄ < insV h 0.78)
    (a1 : A < v₁) (a2 : A < v₂) (a3 : A < v₃) (a4 : A < v₄)
    (c1 : 0.6 * √(3.12 * (1 - h ^ 2) / 2) < √(v₁ - A) + √(v₂ - A))
    (c2 : 0.24 * √(3.12 * (1 - h ^ 2) / 2) < √(v₂ - A) + √(v₃ - A))
    (c3 : 0.34 * √(0.65 * (3.12 * (1 - h ^ 2)) / 2) < √(v₃ - A) + √(v₄ - A))
    {θ : ℝ} (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) : A < insV h θ := by
  have p0 : 0 < 3.12 * (1 - h ^ 2) := by nlinarith
  have k1 : ∀ θ : ℝ, 3.12 * (1 - h ^ 2) * cos (2 * θ) ≤ 3.12 * (1 - h ^ 2) :=
    fun θ => mul_le_of_le_one_right p0.le (cos_le_one _)
  rcases le_total θ 0.20 with a | a
  · exact interp (by norm_num) p0.le (insV_theta h0 h1 le_rfl (by norm_num) fun θ _ _ => k1 θ) t0 a
      e1.le e2.le a1 a2 (by norm_num at c1 ⊢; exact c1)
  rcases le_total θ 0.44 with b | b
  · exact interp (by norm_num) p0.le (insV_theta h0 h1 (by norm_num) (by norm_num) fun θ _ _ => k1 θ)
      a b e2.le e3.le a2 a3 (by norm_num at c2 ⊢; exact c2)
  · refine interp (K := 0.65 * (3.12 * (1 - h ^ 2))) (by norm_num) (by positivity)
      (insV_theta h0 h1 (by norm_num) le_rfl ?_)
      b t1 e3.le e4.le a3 a4 (by norm_num at c3 ⊢; exact c3)
    intro θ i j
    have pp := pi_gt_d2
    have : cos (2 * θ) ≤ cos 0.88 :=
      cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
    have k : cos 0.88 < 0.65 := by num_bound
    nlinarith

theorem row1 {θ : ℝ} (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) : 16 / 1000 < insV 0.63 θ :=
  row (by norm_num) (by norm_num) tab_1_1 tab_1_2 tab_1_3 tab_1_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by num_bound) (by num_bound) (by num_bound) t0 t1
theorem row2 {θ : ℝ} (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) : 24 / 1000 < insV 0.70 θ :=
  row (by norm_num) (by norm_num) tab_2_1 tab_2_2 tab_2_3 tab_2_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by num_bound) (by num_bound) (by num_bound) t0 t1
theorem row3 {θ : ℝ} (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) : 38 / 1000 < insV 0.77 θ :=
  row (by norm_num) (by norm_num) tab_3_1 tab_3_2 tab_3_3 tab_3_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by num_bound) (by num_bound) (by num_bound) t0 t1
theorem row4 {θ : ℝ} (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) : 49 / 1000 < insV 0.834 θ :=
  row (by norm_num) (by norm_num) tab_4_1 tab_4_2 tab_4_3 tab_4_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by num_bound) (by num_bound) (by num_bound) t0 t1

/-- one height interval -/
theorem height_step {a b K A : ℝ} (ab : a < b) (hK : 0 ≤ K) {θ h : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) (fun h => K / 2 * h ^ 2 - insV h θ)) (x0 : a ≤ h) (x1 : h ≤ b)
    (hu : A < insV a θ) (hv : A < insV b θ) (cost : K * (b - a) ^ 2 / 8 < A) : 0 < insV h θ := by
  have := interp_eighth ab hK hf x0 x1 hu.le hv.le
  linarith

/-- the scalar inequality from the three bounds `V_hh ≤ 25, 34, 68`; the interpolation costs are
`15.32, 20.83, 34.82` thousandths -/
theorem scalarPos_of
    (H1 : ∀ θ : ℝ, -0.4 ≤ θ → θ ≤ 0.78 →
      ConvexOn ℝ (Set.Icc 0.63 0.70) (fun h => 25 / 2 * h ^ 2 - insV h θ))
    (H2 : ∀ θ : ℝ, -0.4 ≤ θ → θ ≤ 0.78 →
      ConvexOn ℝ (Set.Icc 0.70 0.77) (fun h => 34 / 2 * h ^ 2 - insV h θ))
    (H3 : ∀ θ : ℝ, -0.4 ≤ θ → θ ≤ 0.78 →
      ConvexOn ℝ (Set.Icc 0.77 0.834) (fun h => 68 / 2 * h ^ 2 - insV h θ)) : ScalarPos := by
  intro h θ h0 h1 t0 t1
  have r1 := row1 t0 t1
  have r2 := row2 t0 t1
  have r3 := row3 t0 t1
  have r4 := row4 t0 t1
  rcases le_total h 0.70 with a | a
  · exact height_step (A := 16 / 1000) (by norm_num) (by norm_num) (H1 θ t0 t1) h0 a r1
      (by linarith) (by norm_num)
  rcases le_total h 0.77 with b | b
  · exact height_step (A := 24 / 1000) (by norm_num) (by norm_num) (H2 θ t0 t1) a b r2
      (by linarith) (by norm_num)
  · exact height_step (A := 38 / 1000) (by norm_num) (by norm_num) (H3 θ t0 t1) b h1 r3
      (by linarith) (by norm_num)

end KeplerHand.Ch7B
