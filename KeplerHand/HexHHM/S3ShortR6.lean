module

public import KeplerHand.Trig
public import KeplerHand.Contracts.HexHHM

/-! Chapter 8, formula (R6): the first two derivatives of the score in the dot `X` of a bare `HM`
edge, the other two dots `t, Y` being fixed. `K` is the coefficient of `b_x` and `Jz, Jy` are the
(fixed) coefficients of `b_z, b_y`. Used in Sections 3 and 4. -/

@[expose] public section

open Real Filter Topology
namespace KeplerHand.HexHHM

/-- the score as a function of `X`, with fixed coefficients and constant `k` -/
noncomputable def bareX (k K Jy Jz t Y X : ℝ) : ℝ :=
  k + Jz * sgnAng t X Y + K * sgnAng X Y t + Jy * sgnAng Y t X + 0.589 * X

/-- `G_X` of (R6) -/
noncomputable def GX (K Jy Jz t Y X : ℝ) : ℝ :=
  K / 2 * (1 + (t + Y) / (1 + X)) - (Jz + Jy) / 2 + (Jz - Jy) * (t - Y) / (2 * (1 - X))
    + 0.589 * √(gramD t X Y)

/-- `∂_X G_X` of (R6) -/
noncomputable def dGX (K Jy Jz t Y X : ℝ) : ℝ :=
  -(K * (t + Y) / (2 * (1 + X) ^ 2)) + (Jz - Jy) * (t - Y) / (2 * (1 - X) ^ 2)
    - 0.589 * ((X - t * Y) / √(gramD t X Y))

/-- (R6), first line: `F ∂_X R = G_X`. -/
theorem R6_first (k K Jy Jz : ℝ) {t X Y : ℝ} (hT : TriDots t X Y) :
    HasDerivAt (bareX k K Jy Jz t Y) (GX K Jy Jz t Y X / √(gramD t X Y)) X := by
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 hT.pos
  have x0 : 0 < 1 + X := by linarith [hT.lo₂]
  have x1 : 0 < 1 - X := by linarith [hT.hi₂]
  have d1 := sgnDeriv (fun _ => t) (fun x => x) (fun _ => Y) 0 1 0 X (hasDerivAt_const _ _)
    (hasDerivAt_id X) (hasDerivAt_const _ _) hT
  have d2 := sgnDeriv (fun x => x) (fun _ => Y) (fun _ => t) 1 0 0 X (hasDerivAt_id X)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) hT.rot
  have d3 := sgnDeriv (fun _ => Y) (fun _ => t) (fun x => x) 0 0 1 X (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) (hasDerivAt_id X) hT.rot.rot
  have e2 : √(gramD X Y t) = √(gramD t X Y) := by rw [gramD_rot]
  have e3 : √(gramD Y t X) = √(gramD t X Y) := by rw [gramD_rot, gramD_rot]
  have := ((((d1.const_mul Jz).const_add k).add (d2.const_mul K)).add (d3.const_mul Jy)).add
    ((hasDerivAt_id X).const_mul 0.589)
  refine this.congr_deriv ?_
  rw [e2, e3]
  unfold GX
  generalize √(gramD t X Y) = F at *
  field_simp
  ring

/-- (R6), second line. -/
theorem R6_second (K Jy Jz : ℝ) {t X Y : ℝ} (hT : TriDots t X Y) :
    HasDerivAt (GX K Jy Jz t Y) (dGX K Jy Jz t Y X) X := by
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 hT.pos
  have x0 : 0 < 1 + X := by linarith [hT.lo₂]
  have x1 : 0 < 1 - X := by linarith [hT.hi₂]
  have d := sqrtGramDeriv (fun _ => t) (fun x => x) (fun _ => Y) 0 1 0 X (hasDerivAt_const _ _)
    (hasDerivAt_id X) (hasDerivAt_const _ _) hT.pos
  have a1 := ((hasDerivAt_const X (t + Y)).div ((hasDerivAt_id X).const_add 1) x0.ne').const_add 1
  have a2 := (hasDerivAt_const X ((Jz - Jy) * (t - Y))).div
    (((hasDerivAt_id X).const_sub 1).const_mul 2) (by simpa using x1.ne')
  have := (((a1.const_mul (K / 2)).sub_const ((Jz + Jy) / 2)).add a2).add (d.const_mul 0.589)
  refine this.congr_deriv ?_
  unfold dGX
  simp only [id]
  generalize √(gramD t X Y) = F at *
  field_simp
  ring

/-- At a stationary point `∂_X G_X` has the sign of the second derivative of the score. -/
theorem R6_stationary (K Jy Jz : ℝ) {t X Y : ℝ} (hT : TriDots t X Y) (h0 : GX K Jy Jz t Y X = 0) :
    HasDerivAt (fun x => GX K Jy Jz t Y x / √(gramD t x Y)) (dGX K Jy Jz t Y X / √(gramD t X Y)) X := by
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 hT.pos
  have d := sqrtGramDeriv (fun _ => t) (fun x => x) (fun _ => Y) 0 1 0 X (hasDerivAt_const _ _)
    (hasDerivAt_id X) (hasDerivAt_const _ _) hT.pos
  refine ((R6_second K Jy Jz hT).div d hF.ne').congr_deriv ?_
  rw [h0]; field_simp; ring

/-- `TriDots` persists near `X`. -/
theorem triDots_near {t X Y : ℝ} (hT : TriDots t X Y) : ∀ᶠ x in 𝓝 X, TriDots t x Y := by
  have c : Continuous fun x => gramD t x Y := by unfold gramD; fun_prop
  filter_upwards [lt_mem_nhds hT.lo₂, gt_mem_nhds hT.hi₂,
    c.continuousAt.eventually (lt_mem_nhds hT.pos)] with x h1 h2 h3
  exact ⟨hT.lo₁, hT.hi₁, h1, h2, hT.lo₃, hT.hi₃, h3⟩

end KeplerHand.HexHHM
