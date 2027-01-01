module

public import KeplerHand.Cons.ShellAreaF

/-! Theorem 24.1, "Seven long edges: the regions": the table after (eq:shellpent), `x, y > .12`, and the
ranges of the angles of the pentagon. -/

@[expose] public section

open Real
namespace KeplerHand.Shell

/-- the boxes `x ∈ [x₀, x₁]`, `y ∈ [-.125, m]` of the small table -/
lemma pent_mid {x₀ x₁ v x y : ℝ} (b : -1 < x₀ ∧ x₁ < 1) (hx : x₀ ≤ x ∧ x ≤ x₁) (hy : -0.125 ≤ y ∧ y ≤ 0.207)
    (a : At v x₀ (-0.125) (1 / 2)) (a' : At v x₀ 0.207 (1 / 2)) (c : At v x₁ (-0.125) (1 / 2))
    (c' : At v x₁ 0.207 (1 / 2)) : v ≤ F x y (1 / 2) :=
  (F_box b (by norm_num) (by norm_num) hx hy ⟨le_rfl, le_rfl⟩ a a a' a' c c c' c').2

/-- first row, `[-1/3, -.25]`: `0` and `.418` -/
theorem pent_row1 {x y : ℝ} (hx : -(1 / 3) ≤ x ∧ x ≤ -0.25) (hy : -0.125 ≤ y ∧ y ≤ 0.207) :
    0 ≤ F x (1 / 2) (1 / 2) ∧ 0.418 < F x y (1 / 2) := by
  refine ⟨(tNNV hx.1 (by linarith [hx.2])).2, lt_of_lt_of_le (by norm_num : (0.418:ℝ) < 0.4181)
    (pent_mid (by norm_num) hx hy ?_ ?_ ?_ ?_)⟩ <;> corner
/-- second row, `[-.25, -.125]`: `.060` and `.400` -/
theorem pent_row2 {x y : ℝ} (hx : -0.25 ≤ x ∧ x ≤ -0.125) (hy : -0.125 ≤ y ∧ y ≤ 0.207) :
    0.060 ≤ F x (1 / 2) (1 / 2) ∧ 0.400 < F x y (1 / 2) := by
  constructor
  · have a : At 0.060 (-0.25) (1 / 2) (1 / 2) := by corner
    have b : At 0.060 (-0.125) (1 / 2) (1 / 2) := by corner
    exact (F_box (by norm_num) (by norm_num) (by norm_num) hx ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      a a a a b b b b).2
  · refine lt_of_lt_of_le (by norm_num : (0.400:ℝ) < 0.4001) (pent_mid (by norm_num) hx hy ?_ ?_ ?_ ?_) <;> corner
/-- third row, `[-.125, .12]`: `.1025` and `.315` -/
theorem pent_row3 {x y : ℝ} (hx : -0.125 ≤ x ∧ x ≤ 0.12) (hy : -0.125 ≤ y ∧ y ≤ 0.207) :
    0.1025 ≤ F x (1 / 2) (1 / 2) ∧ 0.315 < F x y (1 / 2) := by
  refine ⟨(by norm_num : (0.1025 : ℝ) ≤ 0.1028).trans (tNNS hx.1 (by linarith [hx.2])).2,
    lt_of_lt_of_le (by norm_num : (0.315:ℝ) < 0.3151) (pent_mid (by norm_num) hx hy ?_ ?_ ?_ ?_)⟩ <;> corner

/-- "Then `x, y > .12`." -/
theorem pentDots : PentDots := by
  intro x y hx hxy hy _ hF
  by_contra hc
  push Not at hc
  rcases lt_or_ge y (-0.125) with h | h
  · have h1 := (tNNV hx.le (by linarith : x ≤ -0.125)).2
    have h2 := (tNNV (by linarith : -(1 / 3) ≤ y) h.le).2
    have h3 := (tNVV (by linarith : -(1 / 2) ≤ x) (by linarith : x ≤ -0.125) (by linarith : -(1 / 2) ≤ y) h.le).2
    linarith
  · have h2 := (tNNS h hy).2
    rcases le_total x (-0.25) with k | k
    · have := pent_row1 ⟨hx.le, k⟩ ⟨h, hy⟩; linarith [this.1, this.2]
    rcases le_total x (-0.125) with k' | k'
    · have := pent_row2 ⟨k, k'⟩ ⟨h, hy⟩; linarith [this.1, this.2]
    · have := pent_row3 ⟨k', hc⟩ ⟨h, hy⟩; linarith [this.1, this.2]

/-- `X(x,y,z)` decreases in `z` -/
theorem angX_anti (x y : ℝ) {z z' : ℝ} (h : z ≤ z') : angX x y z' ≤ angX x y z := by
  unfold angX
  exact arccos_le_arccos (div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _))

/-- the derivative of `X(x,y,z)` in `x`; it has the sign of `y - xz` -/
theorem angX_deriv {x y z : ℝ} (h : TriDots z x y) :
    HasDerivAt (fun x => angX x y z) ((y - x * z) / ((1 - x ^ 2) * √(gramD z x y))) x := by
  have d := angDeriv₂ z x y h
  rw [mul_comm z x] at d
  refine d.congr_of_eventuallyEq ?_
  have ev : ∀ᶠ t in nhds x, |t| < 1 :=
    (continuous_abs.tendsto x).eventually_lt_const (abs_lt.2 ⟨h.lo₂, h.hi₂⟩)
  filter_upwards [ev] with t ht
  exact angX_eq (by have := (sq_lt_one_iff_abs_lt_one t).2 ht; linarith) z

theorem angX_mono {x x' y z : ℝ} (h : x ≤ x') (hT : ∀ t, x ≤ t → t ≤ x' → TriDots z t y)
    (hs : ∀ t, x ≤ t → t ≤ x' → 0 ≤ y - t * z) : angX x y z ≤ angX x' y z := by
  refine monotoneOn_of_deriv_nonneg (f := fun t => angX t y z) (convex_Icc x x')
    (fun t ht => (angX_deriv (hT t ht.1 ht.2)).continuousAt.continuousWithinAt) ?_ ?_
    (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
  · intro t ht; rw [interior_Icc] at ht
    exact (angX_deriv (hT t ht.1.le ht.2.le)).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    have k := hT t ht.1.le ht.2.le
    rw [(angX_deriv k).deriv]
    exact div_nonneg (hs t ht.1.le ht.2.le) (mul_nonneg k.sq₂.le (sqrt_nonneg _))

/-- dots between `.12` and `1/2` belong to a triangle -/
lemma tri12 {x y z : ℝ} (hx : 0.12 ≤ x) (hx1 : x ≤ 1 / 2) (hy : 0.12 ≤ y) (hy1 : y ≤ 1 / 2)
    (hz : 0.12 ≤ z) (hz1 : z ≤ 1 / 2) : TriDots x y z := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  unfold gramD
  nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ y)) (by linarith : 0 ≤ z)]

theorem pentAngles : PentAngles := by
  intro x y x0 x1 y0 y1
  have hx : x ≤ 1 / 2 := by linarith
  have hy : y ≤ 1 / 2 := by linarith
  refine ⟨⟨g_m.trans_le (g_anti x1), (g_anti x0).trans_lt (by rw [g_eq]; num_bound)⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine lt_of_lt_of_le ?_ (angX_mono x0 (fun t t0 t1 => tri12 (by norm_num) le_rfl t0 (t1.trans hx) (by norm_num) le_rfl)
      (fun t t0 t1 => by linarith))
    num_bound
  · refine lt_of_le_of_lt (angX_mono x1 (fun t t0 t1 => tri12 (by norm_num) le_rfl (x0.trans t0) (by linarith) (by norm_num) le_rfl)
      (fun t t0 t1 => by linarith)) ?_
    num_bound
  · rw [angX_swap]
    refine lt_of_lt_of_le ?_ ((angX_anti 0.12 (1 / 2) y1).trans
      (angX_mono x0 (fun t t0 t1 => tri12 y0 hy t0 (t1.trans hx) (by norm_num) le_rfl) (fun t t0 t1 => by nlinarith)))
    num_bound
  · rw [angX_swap]
    refine lt_of_le_of_lt ((angX_anti x (1 / 2) y0).trans
      (angX_mono x1 (fun t t0 t1 => tri12 (by norm_num) (by norm_num) (x0.trans t0) (by linarith) (by norm_num) le_rfl)
        (fun t t0 t1 => by nlinarith))) ?_
    num_bound
  · refine lt_of_lt_of_le (b := angX 0.12 0.12 (1 / 2)) (by num_bound) ((angX_mono (y := 0.12) x0
      (fun t t0 t1 => tri12 (by norm_num) le_rfl t0 (t1.trans hx) (by norm_num) (by norm_num)) (fun t t0 t1 => by linarith)).trans ?_)
    · rw [angX_swap x 0.12, angX_swap x y]
      exact angX_mono y0 (fun t t0 t1 => tri12 (by norm_num) le_rfl t0 (t1.trans hy) x0 hx) (fun t t0 t1 => by linarith)
  · refine lt_of_le_of_lt ((angX_mono (y := y) x1
      (fun t t0 t1 => tri12 (by norm_num) le_rfl (x0.trans t0) (by linarith) y0 hy) (fun t t0 t1 => by linarith)).trans ?_)
      (?_ : angX 0.207 0.207 (1 / 2) < 1.08)
    · rw [angX_swap 0.207 y]
      exact angX_mono y1 (fun t t0 t1 => tri12 (by norm_num) le_rfl (y0.trans t0) (by linarith) (by norm_num) (by norm_num))
        (fun t t0 t1 => by linarith)
    · num_bound

/-- the angles of the pentagon at `b`, `c` and `o` -/
theorem pent_sums {x y : ℝ} (x0 : 0.12 ≤ x) (x1 : x ≤ 0.207) (y0 : 0.12 ≤ y) (y1 : y ≤ 0.207) :
    (2.42 < angX x (1 / 2) (1 / 2) + angX (1 / 2) x y ∧ angX x (1 / 2) (1 / 2) + angX (1 / 2) x y < 2.65) ∧
    (3.10 < angX x (1 / 2) (1 / 2) + angX x y (1 / 2) + angX y (1 / 2) (1 / 2) ∧
      angX x (1 / 2) (1 / 2) + angX x y (1 / 2) + angX y (1 / 2) (1 / 2) < 3.26) := by
  obtain ⟨_, ⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ := pentAngles x y x0 x1 y0 y1
  obtain ⟨_, ⟨d, d'⟩, _⟩ := pentAngles y x y0 y1 x0 x1
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end KeplerHand.Shell
