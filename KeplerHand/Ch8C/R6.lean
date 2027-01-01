module

public import KeplerHand.Contracts.Hexagon
public import KeplerHand.Circle
public import KeplerHand.Trig

/-! Chapter 8 (Hexagon.tex), formula (R6), Section 3 "The short bare interval", used again in
Section 4. One `HM` dot `X` varies on its bare branch, the other two dots `t`, `Y` are fixed.

* `r6G`, `r6dG`: the two displayed right sides of (R6).
* `r6_deriv`: `F ∂_X R = G_X`; `r6_second`: the derivative of `G_X` is `r6dG`.
* `r6_no_min`: at a local minimum `∂_X G_X ≥ 0`.
* `r6_score_form`: (R2) for `HHM` written with the edge coefficients `coefHH`, `coefHM`.
* `r6_exclude`: no minimum of the `HHM` score with `h > .63`, `X` free and bare, `∂_X G_X < 0`. -/

@[expose] public section

open Filter Topology Real
namespace KeplerHand.Hex
open Supported (Lifts Adm)
open Lab

/-- `G_X` of (R6); `K` is the bare coefficient at `X`, `Jz`, `Jy` those at `t`, `Y`. -/
noncomputable def r6G (K Jz Jy e t X Y : ℝ) : ℝ :=
  K / 2 * (1 + (t + Y) / (1 + X)) - (Jz + Jy) / 2 + (Jz - Jy) * (t - Y) / (2 * (1 - X))
    + e * √(gramD t X Y)
/-- `∂_X G_X` of (R6) -/
noncomputable def r6dG (K Jz Jy e t X Y : ℝ) : ℝ :=
  -(K * (t + Y) / (2 * (1 + X) ^ 2)) + (Jz - Jy) * (t - Y) / (2 * (1 - X) ^ 2)
    - e * ((X - t * Y) / √(gramD t X Y))

/-- the part of the score that moves with `X` -/
noncomputable def r6Phi (K Jz Jy e t Y X : ℝ) : ℝ :=
  Jz * sgnAng t X Y + K * sgnAng X Y t + Jy * sgnAng Y t X + e * X

theorem r6_deriv {K Jz Jy e t X Y : ℝ} (H : TriDots t X Y) :
    HasDerivAt (r6Phi K Jz Jy e t Y) (r6G K Jz Jy e t X Y / √(gramD t X Y)) X := by
  have F := H.sqrt_pos
  have c (r : ℝ) := hasDerivAt_const X r
  have i := hasDerivAt_id X
  have d1 := sgnDeriv _ _ _ _ _ _ X (c t) i (c Y) H
  have d2 := sgnDeriv _ _ _ _ _ _ X i (c Y) (c t) H.rot
  have d3 := sgnDeriv _ _ _ _ _ _ X (c Y) (c t) i H.rot.rot
  have d := (((d1.const_mul Jz).add (d2.const_mul K)).add (d3.const_mul Jy)).add (i.const_mul e)
  refine d.congr_deriv ?_
  simp only [id]
  rw [gramD_rot t X Y, show gramD Y t X = gramD t X Y by unfold gramD; ring, r6G]
  have h1 : 0 < 1 + X := by linarith [H.lo₂]
  have h2 : 0 < 1 - X := by linarith [H.hi₂]
  generalize √(gramD t X Y) = F at *
  field_simp
  ring

theorem r6_second {K Jz Jy e t X Y : ℝ} (H : TriDots t X Y) :
    HasDerivAt (fun X => r6G K Jz Jy e t X Y) (r6dG K Jz Jy e t X Y) X := by
  have F := H.sqrt_pos
  have h1 : 0 < 1 + X := by linarith [H.lo₂]
  have h2 : 0 < 1 - X := by linarith [H.hi₂]
  have i := hasDerivAt_id X
  have d1 := (((hasDerivAt_const X (t + Y)).div (i.const_add 1) h1.ne').const_add 1).const_mul (K/2)
  have d3 := (hasDerivAt_const X ((Jz - Jy) * (t - Y))).div ((i.const_sub 1).const_mul 2)
    (by simp only [id]; positivity)
  have d4 := (sqrtGramDeriv _ _ _ _ _ _ X (hasDerivAt_const X t) i (hasDerivAt_const X Y)
    H.pos).const_mul e
  refine (((d1.sub_const ((Jz + Jy) / 2)).add d3).add d4).congr_deriv ?_
  simp only [id]
  unfold r6dG
  generalize √(gramD t X Y) = F at *
  field_simp
  ring

theorem eventually_triDots {t X Y : ℝ} (H : TriDots t X Y) : ∀ᶠ s in 𝓝 X, TriDots t s Y := by
  have c : Continuous fun s => gramD t s Y := by unfold gramD; fun_prop
  filter_upwards [lt_mem_nhds H.lo₂, gt_mem_nhds H.hi₂, c.continuousAt.eventually
    (lt_mem_nhds H.pos)] with s h1 h2 h3
  exact ⟨H.lo₁, H.hi₁, h1, h2, H.lo₃, H.hi₃, h3⟩

/-- "At a stationary point `∂_X G_X` has the sign of `∂_X² R`": no local minimum if it is negative. -/
theorem r6_no_min {K Jz Jy e t X Y : ℝ} (H : TriDots t X Y) (neg : r6dG K Jz Jy e t X Y < 0)
    (loc : ∀ᶠ s in 𝓝 X, r6Phi K Jz Jy e t Y X ≤ r6Phi K Jz Jy e t Y s) : False := by
  have F := H.sqrt_pos
  have z : r6G K Jz Jy e t X Y / √(gramD t X Y) = 0 :=
    IsLocalMin.hasDerivAt_eq_zero loc (r6_deriv H)
  have z' : r6G K Jz Jy e t X Y = 0 := by
    rcases div_eq_zero_iff.1 z with h | h
    · exact h
    · exact absurd h F.ne'
  have dF := sqrtGramDeriv _ _ _ _ _ _ X (hasDerivAt_const X t) (hasDerivAt_id X)
    (hasDerivAt_const X Y) H.pos
  have d2 := (r6_second (K := K) (Jz := Jz) (Jy := Jy) (e := e) H).div dF F.ne'
  refine no_local_min (f := r6Phi K Jz Jy e t Y) rfl (Eventually.of_forall fun _ => le_rfl)
    ((eventually_triDots H).mono fun s hs => r6_deriv hs) d2 ?_ loc
  simp only [id, z', zero_mul, sub_zero]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg F) (by positivity)

/-! ### The `HHM` score by edges -/

/-- `K - C` on the `HH` edge -/
noncomputable def coefHH (b c t : ℝ) : ℝ := W H b + W H c - C H H b c t
/-- `K - C` on an `HM` edge, `b` the lift at `H`, `a` that at `M` -/
noncomputable def coefHM (b a t : ℝ) : ℝ := W H b + W M a - C H M b a t

theorem coefHM_eq (b a t : ℝ) : coefHM b a t =
    min (W H b + W M a) ((2.25 + 0.25 * b + 0.45 * a) * (1 + t) ^ (1 / 3 : ℝ)) := by
  simp only [coefHM, C, lam, ex]
  rcases le_total (W H b + W M a) ((2.25 + 0.25 * b + 0.45 * a) * (1 + t) ^ (1 / 3 : ℝ)) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem r6_score_form (a b c t X Y : ℝ) : score M H H a b c t X Y =
    (W M a * -Astar + W H b * -Astar + W H c * -Astar + 1 * a + 0.875 * b + 0.875 * c
      + 0.325 * (contact (1 + b) (1 + c) - t) - 0.589 * contact (1 + c) (1 + a)
      - 0.589 * contact (1 + a) (1 + b))
    + coefHH b c t * sgnAng t X Y
    + (coefHM c a X * sgnAng X Y t + 0.589 * X) + (coefHM b a Y * sgnAng Y t X + 0.589 * Y) := by
  have e := sum_weights (W M a) (W H b) (W H c) t X Y
  have e2 : C M H a b Y = C H M b a Y := C_swap H M b a Y
  simp only [score, term, pr, eps, coefHH, coefHM, e2]
  linear_combination e

theorem heightGe_strict {h t X Y : ℝ} (hh : 0.63 < h) (T : TriDots t X Y)
    (H : HeightGe h t X Y) :
    2 * 0.63 ^ 2 * ((1 - t) * (1 - X) * (1 - Y)) < (1 - 0.63 ^ 2) * gramD t X Y := by
  have P : 0 < (1 - t) * (1 - X) * (1 - Y) :=
    mul_pos (mul_pos (by linarith [T.hi₁]) (by linarith [T.hi₂])) (by linarith [T.hi₃])
  have D := T.pos
  have q : (0.63 : ℝ) ^ 2 < h ^ 2 := by nlinarith
  nlinarith [H.2, mul_pos P (sub_pos.2 q), mul_pos D (sub_pos.2 q)]

/-- (R6) as used in Sections 3 and 4. The dots are `t` on `HH`, `X`, `Y` on `HM`, lifts `a` at `M`,
`b` and `c` at `H`; `X` joins the corners of lifts `a`, `c`. -/
theorem r6_exclude {a b c t X Y h : ℝ} (m : IsMinHHM a b c t X Y) (T : TriDots t X Y)
    (hh : 0.63 < h) (h1 : h < 1) (hg : HeightGe h t X Y)
    (free : X < contact (1 + c) (1 + a))
    (bare : W H c + W M a < (2.25 + 0.25 * c + 0.45 * a) * (1 + X) ^ (1 / 3 : ℝ))
    (neg : r6dG (W H c + W M a) (coefHH b c t) (coefHM b a Y) 0.589 t X Y < 0) : False := by
  refine r6_no_min T neg ?_
  have cD : Continuous fun s => gramD t s Y := by unfold gramD; fun_prop
  have cb : Continuous fun s : ℝ => (2.25 + 0.25 * c + 0.45 * a) * (1 + s) ^ (1 / 3 : ℝ) := by
    refine continuous_const.mul ((continuous_const.add continuous_id).rpow_const ?_)
    exact fun _ => Or.inr (by norm_num)
  have ch : Continuous fun s => (1 - 0.63 ^ 2) * gramD t s Y -
      2 * 0.63 ^ 2 * ((1 - t) * (1 - s) * (1 - Y)) := by fun_prop
  filter_upwards [eventually_triDots T, gt_mem_nhds free,
    ch.continuousAt.eventually (lt_mem_nhds (sub_pos.2 (heightGe_strict hh T hg))),
    cb.continuousAt.eventually (lt_mem_nhds bare)] with s h2 h3 h4 h5
  have A := m.adm
  have key := m.le t s Y ⟨A.toLifts, A.lo₁, h2.lo₂, A.lo₃, A.le₁, h3.le, A.le₃,
    h2.pos, by linarith⟩
  rw [r6_score_form, r6_score_form, coefHM_eq c a X, coefHM_eq c a s, min_eq_left bare.le,
    min_eq_left h5.le] at key
  unfold r6Phi
  linarith

end KeplerHand.Hex
