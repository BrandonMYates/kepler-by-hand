module

public import KeplerHand.Contracts.Trig

/-! Chapter 11 (`SmallSquare.tex`), first two displays and "Both gaps at most k":
the speeds `P, Q`, their derivative identities and `.64 ≤ P, Q ≤ .95`.

* `speedP t v T` is `P`; `Q` is `speedP v t T`, by the symmetry of the figure.
* `speedP_dt`, `speedP_dT`: `F³ P_t = a(t+v)`, `F³ P_T = -a - d t`. Interchanging `t, v` gives
  `F³ Q_v = a(t+v)`, `F³ Q_T = -a + d v`.
* `speed_le`: the maximum, at `T = t = .5`. `speed_ge`: the minimum, at `T = .63`, `t = K`. -/

@[expose] public section

namespace KeplerHand.InnerSquare
open Real

/-- `P = (a - d v) / ((1 - v²) F)`, `a = 1 - T`, `d = v - t`, `F = √D` -/
noncomputable def speedP (t v T : ℝ) : ℝ :=
  (1 - T - (v - t) * v) / ((1 - v ^ 2) * √(gramD t v T))

theorem mono_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hc : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    f a ≤ f b := by
  have : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (h x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(h x (Set.Ioo_subset_Icc_self hx)).deriv]
      exact hc x (Set.Ioo_subset_Icc_self hx)
  exact this ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- `F³ P_t = a (t + v)` -/
theorem speedP_dt {t v T : ℝ} (h : TriDots t v T) :
    HasDerivAt (fun t => speedP t v T) ((1 - T) * (t + v) / √(gramD t v T) ^ 3) t := by
  have hF := sqrt_pos.2 h.pos
  have hv : 1 - v ^ 2 ≠ 0 := by have := h.lo₂; have := h.hi₂; nlinarith
  have dD : HasDerivAt (fun t => gramD t v T) (2 * (v * T - t)) t := by
    have := (((hasDerivAt_id' t).const_mul (2 * v * T)).sub (hasDerivAt_pow 2 t)).add_const
      (1 - v ^ 2 - T ^ 2)
    convert this using 1
    · funext t; simp only [Pi.sub_apply]; unfold gramD; ring
    · norm_num; ring
  have dn : HasDerivAt (fun t : ℝ => 1 - T - (v - t) * v) v t := by
    have := ((hasDerivAt_id' t).const_mul v).add_const (1 - T - v ^ 2)
    convert this using 1
    · funext t; ring
    · ring
  refine (dn.div ((dD.sqrt h.pos.ne').const_mul (1 - v ^ 2)) (mul_ne_zero hv hF.ne')).congr_deriv ?_
  have hs : √(gramD t v T) ^ 2 = 1 + 2 * t * v * T - t ^ 2 - v ^ 2 - T ^ 2 := sq_sqrt h.pos.le
  generalize √(gramD t v T) = F at hF hs
  have hF' := hF.ne'
  field_simp
  linear_combination v * hs

/-- `F³ P_T = -a - d t` -/
theorem speedP_dT {t v T : ℝ} (h : TriDots t v T) :
    HasDerivAt (fun T => speedP t v T) ((-(1 - T) - (v - t) * t) / √(gramD t v T) ^ 3) T := by
  have hF := sqrt_pos.2 h.pos
  have hv : 1 - v ^ 2 ≠ 0 := by have := h.lo₂; have := h.hi₂; nlinarith
  have dD : HasDerivAt (fun T => gramD t v T) (2 * (t * v - T)) T := by
    have := (((hasDerivAt_id' T).const_mul (2 * t * v)).sub (hasDerivAt_pow 2 T)).add_const
      (1 - v ^ 2 - t ^ 2)
    convert this using 1
    · funext t; simp only [Pi.sub_apply]; unfold gramD; ring
    · norm_num; ring
  have dn : HasDerivAt (fun T : ℝ => 1 - T - (v - t) * v) (-1) T := by
    have := ((hasDerivAt_id' T).const_sub 1).sub_const ((v - t) * v)
    simpa using this
  refine (dn.div ((dD.sqrt h.pos.ne').const_mul (1 - v ^ 2)) (mul_ne_zero hv hF.ne')).congr_deriv ?_
  have hs : √(gramD t v T) ^ 2 = 1 + 2 * t * v * T - t ^ 2 - v ^ 2 - T ^ 2 := sq_sqrt h.pos.le
  generalize √(gramD t v T) = F at hF hs
  have hF' := hF.ne'
  field_simp
  linear_combination -hs

theorem tri {t v T : ℝ} (t0 : 11 / 27 ≤ t) (t1 : t ≤ 1 / 2) (v0 : 11 / 27 ≤ v) (v1 : v ≤ 1 / 2)
    (T0 : 1 / 2 ≤ T) (T1 : T ≤ 63 / 100) : TriDots t v T := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have h1 : 121 / 729 ≤ t * v := by nlinarith
  unfold gramD
  nlinarith [mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1), mul_nonneg (sub_nonneg.2 v0) (sub_nonneg.2 v1),
    mul_nonneg (sub_nonneg.2 T0) (sub_nonneg.2 T1), mul_le_mul h1 T0 (by norm_num) (by nlinarith)]

section
variable {t v T : ℝ} (t0 : 11 / 27 ≤ t) (t1 : t ≤ 1 / 2) (v0 : 11 / 27 ≤ v) (v1 : v ≤ 1 / 2)
  (T0 : 1 / 2 ≤ T) (T1 : T ≤ 63 / 100)
include t0 t1 v0 v1 T0 T1

/-- `P` increases in `t`. -/
theorem speedP_mono_t {t' : ℝ} (h : t ≤ t') (h' : t' ≤ 1 / 2) : speedP t v T ≤ speedP t' v T :=
  mono_of_deriv (f := fun t => speedP t v T) h
    (fun x hx => speedP_dt (tri (t0.trans hx.1) (hx.2.trans h') v0 v1 T0 T1))
    (fun x hx => by
      have := hx.1
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))

/-- `P` decreases in `T`. -/
theorem speedP_anti_T {T' : ℝ} (h : T ≤ T') (h' : T' ≤ 63 / 100) : speedP t v T' ≤ speedP t v T := by
  have := mono_of_deriv (f := fun T => -speedP t v T) h
    (fun x hx => (speedP_dT (tri t0 t1 v0 v1 (T0.trans hx.1) (hx.2.trans h'))).neg)
    (fun x hx => by
      have := hx.2
      rw [← neg_div]
      refine div_nonneg ?_ (by positivity)
      nlinarith [mul_nonneg (by linarith : 0 ≤ v) (by linarith : 0 ≤ t)])
  simpa using this

/-- the maximum: at `T = t = .5` we have `F² = .5 + v(.5-v) ≥ .5`, equal to the numerator,
and `.5 + v(.5-v) ≤ (2/3)(1-v²)` -/
theorem speed_le : speedP t v T ≤ 0.95 := by
  refine ((speedP_anti_T t0 t1 v0 v1 le_rfl (T0.trans T1) T0 T1).trans
    (speedP_mono_t t0 t1 v0 v1 le_rfl (by norm_num) t1 le_rfl)).trans ?_
  have hv : 0 < 1 - v ^ 2 := by nlinarith
  have eD : gramD (1 / 2) v (1 / 2) = 0.5 + v * (0.5 - v) := by unfold gramD; ring
  have hD : 0.5 ≤ gramD (1 / 2) v (1 / 2) := by rw [eD]; nlinarith
  have h23 : 0.5 + v * (0.5 - v) ≤ 2 / 3 * (1 - v ^ 2) := by nlinarith
  have hF : 0.705 ≤ √(gramD (1 / 2) v (1 / 2)) := le_sqrt_of_sq_le (by linarith)
  have hFp : 0 < √(gramD (1 / 2) v (1 / 2)) := by linarith
  unfold speedP
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hF hv.le]

/-- the minimum: at `T = .63`, `t = K` use the tangent to `1/F` at `v = K`; the cleared difference is
concave in `v`, and nonnegative at `v = K, .5` -/
theorem speed_ge : 0.64 ≤ speedP t v T := by
  refine le_trans ?_ ((speedP_mono_t le_rfl (by norm_num) v0 v1 (T0.trans T1) le_rfl t0 t1).trans
    (speedP_anti_T t0 t1 v0 v1 T0 T1 T1 le_rfl))
  have hv : 0 < 1 - v ^ 2 := by nlinarith
  have hp := (tri (t := 11 / 27) le_rfl (by norm_num) v0 v1 (T0.trans T1) le_rfl).pos
  have hF := sqrt_pos.2 hp
  -- `D = .37 (1.63 - 2K²)`, `g = √D`
  set D : ℝ := 0.37 * (1.63 - 2 * (11 / 27) ^ 2) with hD
  have Dp : 0 < D := by rw [hD]; norm_num
  set g := √D with hg
  have g2 : g ^ 2 = D := sq_sqrt Dp.le
  have gp : 0 < g := sqrt_pos.2 Dp
  have g1 : g ≤ 0.69309 := by
    rw [hg]; apply sqrt_le_iff.2; rw [hD]; norm_num
  set w := v - 11 / 27 with hw
  have w0 : 0 ≤ w := by linarith
  have w1 : w ≤ 5 / 54 := by linarith
  -- the tangent
  have tan : (D + 0.37 * (11 / 27) * w) / (g * D) ≤ 1 / √(gramD (11 / 27) v (63 / 100)) := by
    have eF : √(gramD (11 / 27) v (63 / 100)) ^ 2 = D - 0.74 * (11 / 27) * w - w ^ 2 := by
      rw [sq_sqrt hp.le, hD, hw]; unfold gramD; ring
    set F := √(gramD (11 / 27) v (63 / 100)) with hFd
    rw [div_le_div_iff₀ (by positivity) hF]
    have a1 : 2 * (D + 0.37 * (11 / 27) * w) ≤ 3 * D - F ^ 2 := by rw [eF]; nlinarith [sq_nonneg w]
    have a2 : (3 * D - F ^ 2) * F ≤ 2 * (g * D) := by
      rw [← g2]; nlinarith [mul_nonneg (sq_nonneg (F - g)) (by linarith : 0 ≤ F + 2 * g)]
    have a3 := (mul_le_mul_of_nonneg_right a1 hF.le).trans a2
    rw [mul_assoc] at a3
    linarith
  -- the concave function
  have e0 : 0 ≤ 0.37 * D - 0.64 * (g * D) * (1 - (11 / 27) ^ 2) := by
    have : 0 ≤ 0.37 - 0.64 * g * (1 - (11 / 27) ^ 2) := by linarith
    nlinarith
  have ek : 0 ≤ (0.37 - 5 / 54 * (1 / 2)) * (D + 0.37 * (11 / 27) * (5 / 54))
      - 0.64 * (g * D) * (1 - (1 / 2) ^ 2) := by
    have : g * D ≤ 0.69309 * D := mul_le_mul_of_nonneg_right g1 Dp.le
    have : D = 0.37 * (1.63 - 2 * (11 / 27) ^ 2) := hD
    norm_num at this ⊢; linarith
  have conc : 0 ≤ (0.37 - w * v) * (D + 0.37 * (11 / 27) * w) - 0.64 * (g * D) * (1 - v ^ 2) := by
    have c1 : 0 ≤ D + 0.37 * (11 / 27) * (11 / 27) - 0.64 * (g * D) := by nlinarith
    have c2 : 0 ≤ w * (5 / 54 - w) := mul_nonneg w0 (by linarith)
    have hvw : v = 11 / 27 + w := by rw [hw]; ring
    have id : (0.37 - w * v) * (D + 0.37 * (11 / 27) * w) - 0.64 * (g * D) * (1 - v ^ 2) =
        (1 - w / (5 / 54)) * (0.37 * D - 0.64 * (g * D) * (1 - (11 / 27) ^ 2))
        + w / (5 / 54) * ((0.37 - 5 / 54 * (1 / 2)) * (D + 0.37 * (11 / 27) * (5 / 54))
            - 0.64 * (g * D) * (1 - (1 / 2) ^ 2))
        + (D + 0.37 * (11 / 27) * (11 / 27) - 0.64 * (g * D)) * (w * (5 / 54 - w))
        + 0.37 * (11 / 27) * (5 / 54 + w) * (w * (5 / 54 - w)) := by
      rw [hvw]; ring
    rw [id]
    have r0 : 0 ≤ w / (5 / 54) := by positivity
    have r1 : 0 ≤ 1 - w / (5 / 54) := by
      rw [sub_nonneg, div_le_one (by norm_num)]; exact w1
    positivity
  have hn : 0 ≤ 0.37 - w * v := by nlinarith
  have eP : speedP (11 / 27) v (63 / 100) =
      (0.37 - w * v) / (1 - v ^ 2) * (1 / √(gramD (11 / 27) v (63 / 100))) := by
    unfold speedP; rw [hw, div_mul_div_comm, mul_one]; congr 1; ring
  rw [eP]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left tan (by positivity))
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith
end

end KeplerHand.InnerSquare
