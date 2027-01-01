module

public import KeplerHand.Contracts.ShellRegions
public import KeplerHand.Cons.ShellPoint
public import KeplerHand.Trig
public import KeplerHand.Numerics

/-! Theorem 24.1, (eq:shellarea): the derivative of the area excess `F`, the minimum on a box of dot
products at a corner, and the nine-entry table of "The area budget". -/

@[expose] public section

open Real
namespace KeplerHand.Shell

lemma angX_eq {x y : ℝ} (hx : 0 ≤ 1 - x ^ 2) (z : ℝ) : angX x y z = ang z x y := by
  unfold angX ang; rw [Real.sqrt_mul hx]
lemma angX_swap (x y z : ℝ) : angX x y z = angX y x z := by
  unfold angX; rw [mul_comm x y, mul_comm (1 - x ^ 2)]
lemma F_rot (x y z : ℝ) : F y z x = F x y z := by unfold F; ring
lemma F_swap (x y z : ℝ) : F y x z = F x y z := by
  unfold F; rw [angX_swap y x z, angX_swap x z y, angX_swap z y x]; ring

/-- `F` through the angles `ang` of `Defs` -/
lemma F_eq {x y z : ℝ} (h : TriDots x y z) :
    F x y z = ang x y z + ang y z x + ang z x y - π - sig := by
  unfold F; rw [angX_eq h.sq₁.le, angX_eq h.sq₂.le, angX_eq h.sq₃.le]; ring

/-- **(eq:shellarea)** -/
theorem shellarea {x y z : ℝ} (h : TriDots x y z) :
    HasDerivAt (fun x => F x y z) ((y + z - 1 - x) / ((1 + x) * √(gramD x y z))) x := by
  have hs := h.sqrt_pos
  have p1 : 0 < 1 + x := by linarith [h.lo₁]
  have p2 : 0 < 1 - x := by linarith [h.hi₁]
  have d1 := angDeriv₁ x y z h
  have d2 := angDeriv₃ y z x h.rot
  have d3 := angDeriv₂ z x y h.rot.rot
  have e2 : gramD y z x = gramD x y z := gramD_rot x y z
  have e3 : gramD z x y = gramD x y z := by rw [gramD_rot, gramD_rot]
  rw [e2] at d2; rw [e3] at d3
  have d := (((d1.add d2).add d3).sub_const π).sub_const sig
  refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [this]; field_simp; ring
  · have ev : ∀ᶠ t in nhds x, |t| < 1 :=
      (continuous_abs.tendsto x).eventually_lt_const (abs_lt.2 ⟨h.lo₁, h.hi₁⟩)
    filter_upwards [ev] with t ht
    have ht' : 0 ≤ 1 - t ^ 2 := by have := (sq_lt_one_iff_abs_lt_one t).2 ht; linarith
    unfold F; rw [angX_eq ht', angX_eq h.sq₂.le, angX_eq h.sq₃.le]; simp only [Pi.add_apply]; ring

/-- as `x` increases the derivative changes sign only from positive to negative: the minimum over an
interval is at one of its ends -/
theorem F_edge {x₀ x₁ x y z v : ℝ} (h0 : x₀ ≤ x) (h1 : x ≤ x₁)
    (hD : ∀ t, x₀ ≤ t → t ≤ x₁ → TriDots t y z) (k0 : v ≤ F x₀ y z) (k1 : v ≤ F x₁ y z) :
    v ≤ F x y z := by
  have hc : ContinuousOn (fun t => F t y z) (Set.Icc x₀ x₁) := fun t ht =>
    (shellarea (hD t ht.1 ht.2)).continuousAt.continuousWithinAt
  rcases le_total x (y + z - 1) with hx | hx
  · refine k0.trans ?_
    refine monotoneOn_of_deriv_nonneg (convex_Icc x₀ x) (hc.mono (Set.Icc_subset_Icc_right h1)) ?_ ?_
      (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0) h0
    · intro t ht; rw [interior_Icc] at ht
      exact (shellarea (hD t ht.1.le (ht.2.le.trans h1))).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hT := hD t ht.1.le (ht.2.le.trans h1)
      rw [(shellarea hT).deriv]
      exact div_nonneg (by linarith [ht.2]) (mul_nonneg (by linarith [hT.lo₁]) (sqrt_nonneg _))
  · refine k1.trans ?_
    refine antitoneOn_of_deriv_nonpos (convex_Icc x x₁) (hc.mono (Set.Icc_subset_Icc_left h0)) ?_ ?_
      (Set.left_mem_Icc.2 h1) (Set.right_mem_Icc.2 h1) h1
    · intro t ht; rw [interior_Icc] at ht
      exact (shellarea (hD t (h0.trans ht.1.le) ht.2.le)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hT := hD t (h0.trans ht.1.le) ht.2.le
      rw [(shellarea hT).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1])
        (mul_nonneg (by linarith [hT.lo₁]) (sqrt_nonneg _))

/-- `v ≤ F` and `D > .19` at one point -/
def At (v x y z : ℝ) : Prop := 0.19 < gramD x y z ∧ v ≤ F x y z

/-- **The minimum of `F` on a box is attained at a corner**, and `D > .19` on the box if this holds at
the corners. -/
theorem F_box {x₀ x₁ y₀ y₁ z₀ z₁ v x y z : ℝ}
    (bx : -1 < x₀ ∧ x₁ < 1) (bY : -1 < y₀ ∧ y₁ < 1) (bz : -1 < z₀ ∧ z₁ < 1)
    (hx : x₀ ≤ x ∧ x ≤ x₁) (hy : y₀ ≤ y ∧ y ≤ y₁) (hz : z₀ ≤ z ∧ z ≤ z₁)
    (c000 : At v x₀ y₀ z₀) (c001 : At v x₀ y₀ z₁) (c010 : At v x₀ y₁ z₀) (c011 : At v x₀ y₁ z₁)
    (c100 : At v x₁ y₀ z₀) (c101 : At v x₁ y₀ z₁) (c110 : At v x₁ y₁ z₀) (c111 : At v x₁ y₁ z₁) :
    At v x y z := by
  obtain ⟨m, hm, h1, h2, h3, h4, h5, h6, h7, h8⟩ : ∃ m, 0.19 < m ∧ m ≤ gramD x₀ y₀ z₀ ∧
      m ≤ gramD x₀ y₀ z₁ ∧ m ≤ gramD x₀ y₁ z₀ ∧ m ≤ gramD x₀ y₁ z₁ ∧ m ≤ gramD x₁ y₀ z₀ ∧
      m ≤ gramD x₁ y₀ z₁ ∧ m ≤ gramD x₁ y₁ z₀ ∧ m ≤ gramD x₁ y₁ z₁ := by
    refine ⟨min (min (min (gramD x₀ y₀ z₀) (gramD x₀ y₀ z₁)) (min (gramD x₀ y₁ z₀) (gramD x₀ y₁ z₁)))
      (min (min (gramD x₁ y₀ z₀) (gramD x₁ y₀ z₁)) (min (gramD x₁ y₁ z₀) (gramD x₁ y₁ z₁))),
      by simp only [lt_min_iff]; exact ⟨⟨⟨c000.1, c001.1⟩, c010.1, c011.1⟩, ⟨c100.1, c101.1⟩, c110.1, c111.1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [min_le_iff]
  have D : ∀ x y z, x₀ ≤ x → x ≤ x₁ → y₀ ≤ y → y ≤ y₁ → z₀ ≤ z → z ≤ z₁ → 0.19 < gramD x y z :=
    fun x y z a0 a1 b0 b1 c0 c1 =>
      hm.trans_le (gramBox m _ _ _ _ _ _ x y z a0 a1 b0 b1 c0 c1 h1 h2 h3 h4 h5 h6 h7 h8)
  have T : ∀ x y z, x₀ ≤ x → x ≤ x₁ → y₀ ≤ y → y ≤ y₁ → z₀ ≤ z → z ≤ z₁ → TriDots x y z :=
    fun x y z a0 a1 b0 b1 c0 c1 => ⟨bx.1.trans_le a0, a1.trans_lt bx.2, bY.1.trans_le b0,
      b1.trans_lt bY.2, bz.1.trans_le c0, c1.trans_lt bz.2, by linarith [D x y z a0 a1 b0 b1 c0 c1]⟩
  have x01 := hx.1.trans hx.2
  have y01 := hy.1.trans hy.2
  refine ⟨D x y z hx.1 hx.2 hy.1 hy.2 hz.1 hz.2, ?_⟩
  have ez : ∀ x' y', x₀ ≤ x' → x' ≤ x₁ → y₀ ≤ y' → y' ≤ y₁ → v ≤ F x' y' z₀ → v ≤ F x' y' z₁ →
      v ≤ F x' y' z := by
    intro x' y' a0 a1 b0 b1 k0 k1
    rw [← F_rot, ← F_rot] at k0 k1 ⊢
    exact F_edge hz.1 hz.2 (fun t t0 t1 => (T x' y' t a0 a1 b0 b1 t0 t1).rot.rot) k0 k1
  have ey : ∀ x', x₀ ≤ x' → x' ≤ x₁ → v ≤ F x' y₀ z → v ≤ F x' y₁ z → v ≤ F x' y z := by
    intro x' a0 a1 k0 k1
    rw [← F_rot] at k0 k1 ⊢
    exact F_edge hy.1 hy.2 (fun t t0 t1 => (T x' t z a0 a1 t0 t1 hz.1 hz.2).rot) k0 k1
  refine F_edge hx.1 hx.2 (fun t t0 t1 => T t y z t0 t1 hy.1 hy.2 hz.1 hz.2) ?_ ?_
  · exact ey x₀ le_rfl x01 (ez _ _ le_rfl x01 le_rfl y01 c000.2 c001.2) (ez _ _ le_rfl x01 y01 le_rfl c010.2 c011.2)
  · exact ey x₁ x01 le_rfl (ez _ _ x01 le_rfl le_rfl y01 c100.2 c101.2) (ez _ _ x01 le_rfl y01 le_rfl c110.2 c111.2)

/-! ### The values printed after the theorem -/

theorem consts : Consts := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> num_bound

theorem quadRange : QuadRange := by
  intro x h0 h1
  refine ⟨g_m.trans_le (g_anti h1), (g_anti h0).trans_lt ?_⟩
  rw [g_eq]; num_bound

/-! ### The table. Types `N` (contact), `S` (`[-.125, m]`), `V` (`(-1/2, -.125)`). -/

/-- `F(1/2,1/2,1/2) = 0` -/
theorem F_NNN : F (1 / 2) (1 / 2) (1 / 2) = 0 := by
  have : angX (1 / 2) (1 / 2) (1 / 2) = Astar := g_half
  unfold F sig; rw [this]; ring
/-- the triangle at `x = -1/3` is half of a tetragon formed by two equilateral triangles -/
theorem F_third : F (-(1 / 3)) (1 / 2) (1 / 2) = 0 := by
  have hc : cos Astar = 1 / 3 := cos_Astar
  have h0 : 0 < Astar := by linarith [Astar_gt]
  have h2 : 2 * Astar < π := by linarith [Astar_lt, pi_gt]
  have e1 : angX (1 / 2) (1 / 2) (-(1 / 3)) = 2 * Astar := by
    have := g_eq (-(1 / 3)); unfold g at this; rw [this]
    rw [show (4 * (-(1 / 3)) - 1) / 3 = cos (2 * Astar) by rw [cos_two_mul, hc]; norm_num]
    exact arccos_cos (by linarith) h2.le
  have e2 : angX (-(1 / 3)) (1 / 2) (1 / 2) = Astar / 2 := by
    have p : 0 < cos (Astar / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have s : cos (Astar / 2) ^ 2 = 2 / 3 := by rw [cos_sq, show 2 * (Astar / 2) = Astar by ring, hc]; norm_num
    have : ((1 / 2 : ℝ) - -(1 / 3) * (1 / 2)) / √((1 - (-(1 / 3)) ^ 2) * (1 - (1 / 2) ^ 2)) = cos (Astar / 2) := by
      have q : (1 - (-(1 / 3 : ℝ)) ^ 2) * (1 - (1 / 2) ^ 2) = cos (Astar / 2) ^ 2 := by rw [s]; norm_num
      rw [q, Real.sqrt_sq p.le, div_eq_iff p.ne', ← sq, s]; norm_num
    unfold angX; rw [this]; exact arccos_cos (by linarith) (by linarith)
  unfold F sig; rw [e1, angX_swap (1 / 2) (-(1 / 3)), e2]; ring

/-- a corner, by evaluation -/
macro "corner" : tactic => `(tactic| exact ⟨by norm_num [gramD], by num_bound⟩)

theorem tNNV {x : ℝ} (h0 : -(1 / 3) ≤ x) (h1 : x ≤ -0.125) : At 0 x (1 / 2) (1 / 2) := by
  have a : At 0 (-(1 / 3)) (1 / 2) (1 / 2) := ⟨by norm_num [gramD], F_third.ge⟩
  have b : At 0 (-0.125) (1 / 2) (1 / 2) := by corner
  exact F_box (by norm_num) (by norm_num) (by norm_num) ⟨h0, h1⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    a a a a b b b b
theorem tNNS {x : ℝ} (h0 : -0.125 ≤ x) (h1 : x ≤ 0.207) : At 0.1028 x (1 / 2) (1 / 2) := by
  have a : At 0.1028 (-0.125) (1 / 2) (1 / 2) := by corner
  have b : At 0.1028 0.207 (1 / 2) (1 / 2) := by corner
  exact F_box (by norm_num) (by norm_num) (by norm_num) ⟨h0, h1⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    a a a a b b b b
theorem tNSS {x y : ℝ} (h0 : -0.125 ≤ x) (h1 : x ≤ 0.207) (k0 : -0.125 ≤ y) (k1 : y ≤ 0.207) :
    At 0.2766 x y (1 / 2) := by
  have a : At 0.2766 (-0.125) (-0.125) (1 / 2) := by corner
  have b : At 0.2766 (-0.125) 0.207 (1 / 2) := by corner
  have c : At 0.2766 0.207 (-0.125) (1 / 2) := by corner
  have d : At 0.2766 0.207 0.207 (1 / 2) := by corner
  exact F_box (by norm_num) (by norm_num) (by norm_num) ⟨h0, h1⟩ ⟨k0, k1⟩ ⟨le_rfl, le_rfl⟩
    a a b b c c d d
theorem tNSV {x y : ℝ} (h0 : -0.125 ≤ x) (h1 : x ≤ 0.207) (k0 : -(1 / 2) ≤ y) (k1 : y ≤ -0.125) :
    At 0.3642 x y (1 / 2) := by
  have a : At 0.3642 (-0.125) (-(1 / 2)) (1 / 2) := by corner
  have b : At 0.3642 (-0.125) (-0.125) (1 / 2) := by corner
  have c : At 0.3642 0.207 (-(1 / 2)) (1 / 2) := by corner
  have d : At 0.3642 0.207 (-0.125) (1 / 2) := by corner
  exact F_box (by norm_num) (by norm_num) (by norm_num) ⟨h0, h1⟩ ⟨k0, k1⟩ ⟨le_rfl, le_rfl⟩
    a a b b c c d d
theorem tNVV {x y : ℝ} (h0 : -(1 / 2) ≤ x) (h1 : x ≤ -0.125) (k0 : -(1 / 2) ≤ y) (k1 : y ≤ -0.125) :
    At 0.6506 x y (1 / 2) := by
  have a : At 0.6506 (-(1 / 2)) (-(1 / 2)) (1 / 2) := by corner
  have b : At 0.6506 (-(1 / 2)) (-0.125) (1 / 2) := by corner
  have c : At 0.6506 (-0.125) (-(1 / 2)) (1 / 2) := by corner
  have d : At 0.6506 (-0.125) (-0.125) (1 / 2) := by corner
  exact F_box (by norm_num) (by norm_num) (by norm_num) ⟨h0, h1⟩ ⟨k0, k1⟩ ⟨le_rfl, le_rfl⟩
    a a b b c c d d
theorem tSSS {x y z : ℝ} (hx : -0.125 ≤ x ∧ x ≤ 0.207) (hy : -0.125 ≤ y ∧ y ≤ 0.207)
    (hz : -0.125 ≤ z ∧ z ≤ 0.207) : At 0.5024 x y z := by
  refine F_box (by norm_num) (by norm_num) (by norm_num) hx hy hz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> corner
theorem tSSV {x y z : ℝ} (hx : -0.125 ≤ x ∧ x ≤ 0.207) (hy : -0.125 ≤ y ∧ y ≤ 0.207)
    (hz : -(1 / 2) ≤ z ∧ z ≤ -0.125) : At 0.7112 x y z := by
  refine F_box (by norm_num) (by norm_num) (by norm_num) hx hy hz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> corner
theorem tSVV {x y z : ℝ} (hx : -0.125 ≤ x ∧ x ≤ 0.207) (hy : -(1 / 2) ≤ y ∧ y ≤ -0.125)
    (hz : -(1 / 2) ≤ z ∧ z ≤ -0.125) : At 1.0284 x y z := by
  refine F_box (by norm_num) (by norm_num) (by norm_num) hx hy hz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> corner

/-- The entries are the least corner values, rounded down at the fourth decimal. -/
theorem table_sharp : F 0.207 (1 / 2) (1 / 2) < 0.1029 ∧ F 0.207 0.207 (1 / 2) < 0.2767 ∧
    F 0.207 (-(1 / 2)) (1 / 2) < 0.3643 ∧ F (-0.125) (-0.125) (1 / 2) < 0.6507 ∧
    F 0.207 0.207 0.207 < 0.5025 ∧ F 0.207 0.207 (-0.125) < 0.7113 ∧
    F 0.207 (-0.125) (-0.125) < 1.0285 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> num_bound

theorem areaNNS : AreaNNS := fun x h0 h1 =>
  (by norm_num : (0.1025 : ℝ) ≤ 0.1028).trans (tNNS (by linarith) h1).2

end KeplerHand.Shell
