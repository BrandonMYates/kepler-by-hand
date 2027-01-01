module

public import KeplerHand.Cons.ShellTri

/-! Section 24.4, "Covering" and "Triangulation": displayed steps that `shellCovers` and
`shellTriExists` reach in another way.
* `quot_deriv`: the derivative of the quotient in `x` has the sign of `x/2 - y`.
* `two_corners`, `three_corners`: `2 + 2x ≥ 4h²` and `3 + 2(x+y+z) ≥ 9h²`, by projection on the normal.
  The text prints the first with `>`; `two_corners_eq` is a face where equality holds (half of a
  square of contacts). Only `h > 1/2` makes the conclusion `x > -1/2` strict (`range_of_corners`).
* `two_contacts`: with two contacts the condition is `(1-x)(1+3x) > 0`. -/

@[expose] public section

open scoped RealInnerProductSpace
open Real
namespace KeplerHand.Shell

theorem quot_deriv {x y : ℝ} (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) :
    HasDerivAt (fun x => (1 / 2 - x * y) / √((1 - x ^ 2) * (1 - y ^ 2)))
      ((x / 2 - y) / ((1 - x ^ 2) * √((1 - x ^ 2) * (1 - y ^ 2)))) x := by
  have h1 : 0 < 1 - x ^ 2 := by linarith
  have h2 : 0 < 1 - y ^ 2 := by linarith
  have hp := mul_pos h1 h2
  have hs := sqrt_pos.2 hp
  have hq := sq_sqrt hp.le
  have hn : HasDerivAt (fun x : ℝ => 1 / 2 - x * y) (-y) x := by
    have := ((hasDerivAt_id x).mul_const y).const_sub (1 / 2)
    rwa [one_mul] at this
  have hd : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * (1 - y ^ 2)) (-(2 * x) * (1 - y ^ 2)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub 1).mul_const (1 - y ^ 2)
  convert hn.div (hd.sqrt hp.ne') hs.ne' using 1
  field_simp
  rw [hq]; ring

variable {u v w m : V3} {h : ℝ}

theorem two_corners (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hm : ‖m‖ = 1) (h0 : 0 ≤ h) (h1 : ⟪m, u⟫ = h)
    (h2 : ⟪m, v⟫ = h) : 4 * h ^ 2 ≤ 2 + 2 * ⟪u, v⟫ := by
  have e := real_inner_le_norm m (u + v)
  rw [hm, one_mul, inner_add_right, h1, h2] at e
  have e2 := norm_add_sq_real u v
  rw [hu, hv] at e2
  have := pow_le_pow_left₀ (by linarith) e 2
  linarith

theorem three_corners (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hm : ‖m‖ = 1) (h0 : 0 ≤ h)
    (h1 : ⟪m, u⟫ = h) (h2 : ⟪m, v⟫ = h) (h3 : ⟪m, w⟫ = h) :
    9 * h ^ 2 ≤ 3 + 2 * (⟪v, w⟫ + ⟪w, u⟫ + ⟪u, v⟫) := by
  have e := real_inner_le_norm m (u + v + w)
  rw [hm, one_mul, inner_add_right, inner_add_right, h1, h2, h3] at e
  have e2 := norm_add_sq_real (u + v) w
  rw [norm_add_sq_real u v, hu, hv, hw, inner_add_left, real_inner_comm w u] at e2
  have := pow_le_pow_left₀ (by linarith) e 2
  linarith

/-- hence the first two parts of (eq:shellrange) -/
theorem range_of_corners (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hm : ‖m‖ = 1) (h0 : 1 / 2 < h)
    (h1 : ⟪m, u⟫ = h) (h2 : ⟪m, v⟫ = h) (h3 : ⟪m, w⟫ = h) :
    -(1 / 2) < ⟪u, v⟫ ∧ -(3 / 8) < ⟪v, w⟫ + ⟪w, u⟫ + ⟪u, v⟫ := by
  have a := two_corners hu hv hm (by linarith) h1 h2
  have b := three_corners hu hv hw hm (by linarith) h1 h2 h3
  constructor <;> nlinarith

/-- Equality holds in `two_corners` for a triangle with two contacts and a third dot `0`, half of a
square of contacts. So `2 + 2x > 4h²` is not true for every triangle. -/
theorem two_corners_eq : ∃ u v w m : V3, ∃ h : ℝ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ‖m‖ = 1 ∧ 1 / 2 < h ∧
    ⟪m, u⟫ = h ∧ ⟪m, v⟫ = h ∧ ⟪m, w⟫ = h ∧ ⟪v, w⟫ = 1 / 2 ∧ ⟪w, u⟫ = 1 / 2 ∧ ⟪u, v⟫ = 0 ∧
    2 + 2 * ⟪u, v⟫ = 4 * h ^ 2 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have i3 : ∀ x y : V3, ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y => by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have n1 : ∀ x : V3, ⟪x, x⟫ = 1 → ‖x‖ = 1 := fun x hx => by
    rw [real_inner_self_eq_norm_sq] at hx
    nlinarith [norm_nonneg x]
  have hs : 1 < √2 := by rw [lt_sqrt] <;> norm_num
  refine ⟨!₂[1, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, √2 / 2], !₂[√2 / 2, √2 / 2, 0], √2 / 2,
    n1 _ ?_, n1 _ ?_, n1 _ ?_, n1 _ ?_, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [i3] <;> simp <;> nlinarith

/-- With two contacts, `h² > 1/4` becomes `(1-x)(1+3x) > 0`. -/
theorem two_contacts {x : ℝ} (hx : x < 1) (hD : 0 < gramD x (1 / 2) (1 / 2)) :
    (1 / 4 < gramD x (1 / 2) (1 / 2) /
      (gramD x (1 / 2) (1 / 2) + 2 * ((1 - x) * (1 - 1 / 2) * (1 - 1 / 2))) ↔
      0 < (1 - x) * (1 + 3 * x)) ∧ (0 < (1 - x) * (1 + 3 * x) → -(1 / 3) < x) := by
  constructor
  · rw [lt_div_iff₀ (by nlinarith)]
    unfold gramD
    constructor <;> intro h <;> nlinarith
  · intro h
    have := (pos_iff_pos_of_mul_pos h).1 (by linarith)
    linarith

end KeplerHand.Shell
