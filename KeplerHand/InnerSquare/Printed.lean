module

public import KeplerHand.InnerSquare
public import KeplerHand.Trig

/-! Chapter 11: the statements of the text as printed. Nothing depends on this file.

* First display: `alpha1`, `alpha2`, `alpha3` (the rates `P, Q, -vP - tQ` when both gaps grow together);
  `F³(P_t, Q_v, P_T, Q_T)`: `P_t`, `Q_v`, `P_T`, `Q_T`.
* "Both gaps at most k": `F_half`, `upper`, `D_val`, `tangent`, `num_deriv2`, `ends`.
* "Moving to an axis": `cos_third`, `comparisons` (18), `bound_symm`, `column_exact`. -/

@[expose] public section

namespace KeplerHand.InnerSquare.Printed
open Real KeplerHand KeplerHand.InnerSquare KeplerHand.Ch9
set_option linter.all false

theorem dl (c x : ℝ) : HasDerivAt (fun x : ℝ => c - x) (-1) x := by
  simpa using (hasDerivAt_id x).const_sub c
theorem rate_g {t v T : ℝ} (h : TriDots t v T) : √(gramD t v T) ≠ 0 ∧ 1 - t ^ 2 ≠ 0 ∧ 1 - v ^ 2 ≠ 0 := by
  have := h.lo₁; have := h.hi₁; have := h.lo₂; have := h.hi₂
  refine ⟨(sqrt_pos.2 h.pos).ne', ?_, ?_⟩ <;> nlinarith
/-- `∂α₁ = P`; `∂` increases both gaps, so `t, v` decrease -/
theorem alpha1 {t v T : ℝ} (h : TriDots t v T) :
    HasDerivAt (fun s => ang (t - s) (v - s) T) (speedP t v T) 0 := by
  obtain ⟨n1, n2, n3⟩ := rate_g h
  refine (angDeriv _ _ _ _ _ _ 0 (dl t 0) (dl v 0) (hasDerivAt_const _ T) (by simpa using h)).congr_deriv ?_
  simp only [sub_zero]; unfold speedP; field_simp; ring
/-- `∂α₂ = Q`, and `Q(t,v,T) = P(v,t,T)` -/
theorem alpha2 {t v T : ℝ} (h : TriDots t v T) :
    HasDerivAt (fun s => ang (v - s) T (t - s)) (speedP v t T) 0 := by
  obtain ⟨n1, n2, n3⟩ := rate_g h
  refine (angDeriv _ _ _ _ _ _ 0 (dl v 0) (hasDerivAt_const _ T) (dl t 0) (by simpa using h.rot)).congr_deriv ?_
  simp only [sub_zero]; unfold speedP
  rw [gramD_rot, show gramD v t T = gramD t v T by unfold gramD; ring]
  field_simp; ring
/-- `∂α₃ = -vP - tQ` -/
theorem alpha3 {t v T : ℝ} (h : TriDots t v T) :
    HasDerivAt (fun s => ang T (t - s) (v - s)) (-v * speedP t v T - t * speedP v t T) 0 := by
  obtain ⟨n1, n2, n3⟩ := rate_g h
  refine (angDeriv _ _ _ _ _ _ 0 (hasDerivAt_const _ T) (dl t 0) (dl v 0) (by simpa using h.rot.rot)).congr_deriv ?_
  simp only [sub_zero]; unfold speedP
  rw [show gramD v t T = gramD t v T by unfold gramD; ring, show gramD T t v = gramD t v T by unfold gramD; ring]
  field_simp; ring
/-- `P = (a - dv)/((1-v²)F)`, `Q = (a + dt)/((1-t²)F)`, `a = 1-T`, `d = v-t` -/
theorem P_Q (t v T : ℝ) : speedP t v T = ((1 - T) - (v - t) * v) / ((1 - v ^ 2) * √(gramD t v T)) ∧
    speedP v t T = ((1 - T) + (v - t) * t) / ((1 - t ^ 2) * √(gramD t v T)) := by
  unfold speedP
  rw [show gramD v t T = gramD t v T by unfold gramD; ring]
  exact ⟨rfl, by congr 1; ring⟩
theorem P_t {t v T : ℝ} (h : TriDots t v T) :
    HasDerivAt (fun t => speedP t v T) ((1 - T) * (t + v) / √(gramD t v T) ^ 3) t := speedP_dt h
theorem P_T {t v T : ℝ} (h : TriDots t v T) :
    HasDerivAt (fun T => speedP t v T) ((-(1 - T) - (v - t) * t) / √(gramD t v T) ^ 3) T := speedP_dT h
theorem swapD {t v T : ℝ} (h : TriDots t v T) : TriDots v t T :=
  ⟨h.lo₂, h.hi₂, h.lo₁, h.hi₁, h.lo₃, h.hi₃, by
    rw [show gramD v t T = gramD t v T by unfold gramD; ring]; exact h.pos⟩
theorem Q_v {t v T : ℝ} (h : TriDots t v T) :
    HasDerivAt (fun v => speedP v t T) ((1 - T) * (t + v) / √(gramD t v T) ^ 3) v := by
  have := speedP_dt (swapD h)
  rwa [show gramD v t T = gramD t v T by unfold gramD; ring, add_comm v t] at this
theorem Q_T {t v T : ℝ} (h : TriDots t v T) :
    HasDerivAt (fun T => speedP v t T) ((-(1 - T) + (v - t) * v) / √(gramD t v T) ^ 3) T := by
  have := speedP_dT (swapD h)
  rw [show gramD v t T = gramD t v T by unfold gramD; ring] at this
  exact this.congr_deriv (by congr 1; ring)

/-- at `T = t = .5`: `F² = .5 + v(.5-v) ≥ .5`, and this is `≤ (2/3)(1-v²)` -/
theorem F_half (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1/2) : gramD (1/2) v (1/2) = 1/2 + v * (1/2 - v) ∧
    1/2 ≤ gramD (1/2) v (1/2) ∧ 1/2 + v * (1/2 - v) ≤ 2/3 * (1 - v ^ 2) := by
  have e : gramD (1/2) v (1/2) = 1/2 + v * (1/2 - v) := by unfold gramD; ring
  refine ⟨e, ?_, by nlinarith⟩
  rw [e]; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
/-- the two bounds of the claim, for `P` and `Q` -/
theorem claim {t v T : ℝ} (t0 : 11/27 ≤ t) (t1 : t ≤ 1/2) (v0 : 11/27 ≤ v) (v1 : v ≤ 1/2)
    (T0 : 1/2 ≤ T) (T1 : T ≤ 63/100) : (0.64 ≤ speedP t v T ∧ speedP t v T ≤ 0.95) ∧
      0.64 ≤ speedP v t T ∧ speedP v t T ≤ 0.95 :=
  ⟨speed t0 t1 v0 v1 T0 T1, speed v0 v1 t0 t1 T0 T1⟩
/-- `D = .37(1.63 - 2K²)` is `F²` at `T = .63`, `t = v = K` -/
noncomputable def D0 : ℝ := 0.37 * (1.63 - 2 * (11/27) ^ 2)
theorem D_val : gramD (11/27) (11/27) 0.63 = D0 := by unfold gramD D0; norm_num
theorem D0_pos : 0 < D0 := by unfold D0; norm_num
/-- the tangent to `1/F` at `v = K` -/
theorem tangent {v : ℝ} (h0 : 11/27 ≤ v) (h1 : v ≤ 1/2) :
    (0.37 - (v - 11/27) * v) * (D0 + 0.37 * (11/27) * (v - 11/27)) / ((1 - v ^ 2) * (√D0) ^ 3) ≤
      speedP (11/27) v 0.63 := by
  have hD : gramD (11/27) v 0.63 = D0 - 2 * (0.37 * (11/27) * (v - 11/27)) - (v - 11/27) ^ 2 := by
    unfold gramD D0; ring
  have hp := D0_pos
  have hs := sqrt_pos.2 hp
  have h2 := sq_sqrt hp.le
  have hF : 0 < gramD (11/27) v 0.63 := (tri le_rfl (by norm_num) h0 h1 (by norm_num) (by norm_num)).pos
  have hF' := sqrt_pos.2 hF
  have h3 := sq_sqrt hF.le
  have hv : 0 < 1 - v ^ 2 := by nlinarith
  have num : 0 ≤ 0.37 - (v - 11/27) * v := by norm_num; nlinarith
  unfold speedP
  rw [show (1:ℝ) - 0.63 - (v - 11/27) * v = 0.37 - (v - 11/27) * v by norm_num, mul_div_mul_comm, div_eq_mul_inv _ ((1 - v^2) * _),
    mul_inv, ← mul_assoc, ← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg num hv.le)
  obtain ⟨x, hx⟩ : ∃ x, x = 0.37 * (11/27) * (v - 11/27) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact mul_nonneg (by norm_num) (sub_nonneg.2 h0)
  have x1 : x < D0 := by rw [hx]; unfold D0; norm_num; linarith
  rw [← hx] at hD ⊢
  have key : √(gramD (11/27) v 0.63) * (D0 + x) ≤ √D0 ^ 3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, h3, hD, show (√D0 ^ 3) ^ 2 = (√D0 ^ 2) ^ 3 by ring, h2]
    have a1 : (D0 - 2 * x - (v - 11/27) ^ 2) * (D0 + x) ^ 2 ≤ (D0 - 2 * x) * (D0 + x) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (v - 11/27)]) (sq_nonneg _)
    have a2 : D0 ^ 3 - (D0 - 2 * x) * (D0 + x) ^ 2 = x ^ 2 * (3 * D0 + 2 * x) := by ring
    have a3 : 0 ≤ x ^ 2 * (3 * D0 + 2 * x) := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)]
  have k2 := mul_le_mul_of_nonneg_left key (inv_pos.2 hF').le
  rwa [← mul_assoc, inv_mul_cancel₀ hF'.ne', one_mul] at k2
/-- the difference after clearing the denominator -/
noncomputable def dif (v : ℝ) : ℝ :=
  (0.37 - (v - 11/27) * v) * (D0 + 0.37 * (11/27) * (v - 11/27)) - 0.64 * (1 - v ^ 2) * √D0 ^ 3
theorem root_lt : 0.64 * √D0 < 1 := by
  have h2 := sq_sqrt D0_pos.le
  have : D0 < 1 := by unfold D0; norm_num
  nlinarith [sqrt_nonneg D0]
/-- the difference is concave in `v` -/
theorem dif_concave : ConcaveOn ℝ (Set.Icc (11/27) (1/2)) dif := by
  have d1 : ∀ v, HasDerivAt dif ((11/27 - 2 * v) * (D0 + 0.37 * (11/27) * (v - 11/27)) +
      (0.37 - (v - 11/27) * v) * (0.37 * (11/27)) + 1.28 * v * √D0 ^ 3) v := by
    intro v
    have i := hasDerivAt_id' v
    have a := ((i.sub_const (11/27)).mul i).const_sub 0.37
    have b := ((i.sub_const (11/27)).const_mul (0.37 * (11/27))).const_add D0
    have c := ((((hasDerivAt_pow 2 v).const_sub 1).const_mul 0.64).mul_const (√D0 ^ 3))
    refine ((a.mul b).sub c).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]; norm_num; ring
  have d2 : ∀ v, HasDerivAt (fun v => (11/27 - 2 * v) * (D0 + 0.37 * (11/27) * (v - 11/27)) +
      (0.37 - (v - 11/27) * v) * (0.37 * (11/27)) + 1.28 * v * √D0 ^ 3)
      (-2 * (D0 + 0.37 * (11/27) * (v - 11/27)) + 2 * (11/27 - 2 * v) * (0.37 * (11/27)) + 1.28 * √D0 ^ 3) v := by
    intro v
    have i := hasDerivAt_id' v
    have a := (i.const_mul 2).const_sub (11/27)
    have b := ((i.sub_const (11/27)).const_mul (0.37 * (11/27))).const_add D0
    have c := (((i.sub_const (11/27)).mul i).const_sub 0.37).mul_const (0.37 * (11/27))
    have d := ((i.const_mul 1.28).mul_const (√D0 ^ 3))
    refine (((a.mul b).add c).add d).congr_deriv ?_
    norm_num; ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (fun x _ => (d1 x).continuousAt.continuousWithinAt)
    (fun x _ => (d1 x).hasDerivWithinAt) (fun x _ => (d2 x).hasDerivWithinAt) ?_
  intro v hv
  rw [interior_Icc] at hv
  have h2 := sq_sqrt D0_pos.le
  have h3 := root_lt
  have hp := D0_pos
  have : 1.28 * √D0 ^ 3 ≤ 2 * D0 := by
    rw [show √D0 ^ 3 = √D0 ^ 2 * √D0 by ring, h2]; nlinarith
  have k0 : 0 ≤ v - 11/27 := by linarith [hv.1]
  have : 0 ≤ (0.37 * (11/27)) * (v - 11/27) := by positivity
  have : 2 * (11/27 - 2 * v) * (0.37 * (11/27)) ≤ 0 := by nlinarith [hv.1]
  linarith
/-- at `K` and `.5` the quotient exceeds `.64`, by squaring -/
theorem ends : 0 < dif (11/27) ∧ 0 < dif (1/2) := by
  have h2 := sq_sqrt D0_pos.le
  have hs := sqrt_pos.2 D0_pos
  have c : √D0 ^ 3 = D0 * √D0 := by rw [show √D0 ^ 3 = √D0 ^ 2 * √D0 by ring, h2]
  have b : √D0 < 0.6931 := by
    rw [sqrt_lt' (by norm_num)]; unfold D0; norm_num
  have e : (0.4802:ℝ) < D0 ∧ D0 < 0.4803 := by unfold D0; norm_num
  have m : D0 * √D0 < D0 * 0.6931 := mul_lt_mul_of_pos_left b D0_pos
  unfold dif; rw [c]
  generalize D0 * √D0 = y at *
  constructor
  · norm_num at m e ⊢; linarith [e.1, e.2]
  · norm_num at m e ⊢; linarith [e.1, e.2]

/-- `cos α₃ ≥ (.5-tv)/(1-tv) ≥ 1/3`; valid in the inner and in the outer square -/
theorem cos_third {t v T : ℝ} (t0 : -1/2 ≤ t) (t1 : t ≤ 1/2) (v0 : -1/2 ≤ v) (v1 : v ≤ 1/2) (T0 : 1/2 ≤ T) :
    1/3 ≤ (0.5 - t * v) / (1 - t * v) ∧
      (0.5 - t * v) / (1 - t * v) ≤ (T - t * v) / (√(1 - t ^ 2) * √(1 - v ^ 2)) := by
  have p : t * v ≤ 1/4 := by nlinarith [sq_nonneg (t - v)]
  have q : 0 < 1 - t * v := by linarith
  have ht : 0 < 1 - t ^ 2 := by nlinarith
  have hv : 0 < 1 - v ^ 2 := by nlinarith
  constructor
  · rw [div_le_div_iff₀ (by norm_num) q]; norm_num; linarith
  rw [← sqrt_mul ht.le]
  have h1 : √((1 - t ^ 2) * (1 - v ^ 2)) ≤ 1 - t * v := by
    rw [sqrt_le_left q.le]; nlinarith [sq_nonneg (t - v)]
  have h2 : 0 < √((1 - t ^ 2) * (1 - v ^ 2)) := sqrt_pos.2 (mul_pos ht hv)
  exact div_le_div₀ (by linarith) (by norm_num; linarith) h2 h1
/-- the right side of the display is symmetric in the first two positions -/
theorem bound_symm : ∀ x y z : Lab, IsFace x y z → innerBound (face x y z) = innerBound (face y x z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> intro h <;>
  first
  | (exfalso; revert h; decide)
  | (clear h; norm_num [innerBound, face, vert, edge, edge₀, min_def])
def rank : Lab → ℕ | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .X => 5
instance : DecidablePred fun p : Lab × Lab × Lab => IsFace p.1 p.2.1 p.2.2 := fun p => by
  unfold IsFace; infer_instance
/-- up to this symmetry there are 18 comparisons -/
theorem comparisons : ((Finset.univ : Finset (Lab × Lab × Lab)).filter
    fun p => IsFace p.1 p.2.1 p.2.2 ∧ rank p.1 ≤ rank p.2.1).card = 18 := by decide +kernel
/-- the printed column `I` is the exact minimum over the orders, rounded down -/
theorem column_exact :
    innerBound (face .A .C .X) < 7383/100000 ∨ innerBound (face .A .X .C) < 7383/100000 ∨
      innerBound (face .C .X .A) < 7383/100000 := by norm_num [innerBound, face, vert, edge, edge₀, min_def]
theorem column_exact' (x y z : Lab) (h : IsFace x y z) :
    innerBound (face x y z) < (innerCol x y z + 1) / 100000 ∨ innerBound (face y z x) < (innerCol x y z + 1) / 100000 ∨
      innerBound (face z x y) < (innerCol x y z + 1) / 100000 := by
  revert h
  cases x <;> cases y <;> cases z <;> intro h <;>
  first
  | (exfalso; revert h; decide)
  | (clear h; norm_num [innerCol, innerBound, face, vert, edge, edge₀, min_def])

end KeplerHand.InnerSquare.Printed
