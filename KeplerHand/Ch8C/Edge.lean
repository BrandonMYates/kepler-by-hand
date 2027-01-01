module

public import KeplerHand.Ch8C.R6
public import KeplerHand.CircleCurv

/-! Chapter 8 (Hexagon.tex), Section 4: the `HHM` score with `HH` in contact, on the circle through
the three directions. The two `HM` edges have coordinates `x`, `y` with `x + y` fixed.

* `switch_range`: `.27 < T < .37` on `HM` (Section 3, "the same three corner tests").
* `circle_min`: a minimum is a local minimum in `x` at fixed `x + y`.
* `curv_bare_edge`, `curv_active_edge`: the curvature `H_V` of the display after (R5), times `p = 1 - h²`.
* `no_switch`: "switches are ruled out by the downward jumps". -/

@[expose] public section

open Filter Topology Real
namespace KeplerHand.Hex
open Supported (Lifts Adm)
open Lab

/-- one `HM` edge on the circle: `V(x)`, up to a constant -/
noncomputable def edgeV (b a h : ℝ) : ℝ → ℝ := edgeTerm (coefHM b a) (fun t => 0.589 * t) h

/-! ### The switch -/

theorem W_sum (b a : ℝ) : W H b + W M a = 2.44 + 0.26 * b + 0.72 * a := by
  simp only [W, wt, sl]; ring

theorem cube_rpow {s : ℝ} (hs : 0 ≤ s) : (s ^ (1 / 3 : ℝ)) ^ 3 = s := by
  rw [← rpow_natCast, ← rpow_mul hs]; norm_num

/-- `K ≥ 1.083 λ` and `K ≤ 1.11 λ` at the three corners of `b + a ≤ .26` -/
theorem K_ratio {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hs : b + a ≤ 0.26) :
    1.083 * (2.25 + 0.25 * b + 0.45 * a) < W H b + W M a ∧
    W H b + W M a < 1.11 * (2.25 + 0.25 * b + 0.45 * a) := by
  rw [W_sum]; constructor <;> linarith

/-- at or above the switch the dot exceeds `.27` -/
theorem dot_gt_of_bare {b a t : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hs : b + a ≤ 0.26) (ht : -1 < t)
    (h : W H b + W M a ≤ (2.25 + 0.25 * b + 0.45 * a) * (1 + t) ^ (1 / 3 : ℝ)) : 0.27 < t := by
  have k := (K_ratio hb ha hs).1
  have l0 : 0 < 2.25 + 0.25 * b + 0.45 * a := by linarith
  have r : 1.083 < (1 + t) ^ (1 / 3 : ℝ) := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) l0.le
    linarith
  have := cube_rpow (by linarith : 0 ≤ 1 + t)
  have : (1.083 : ℝ) ^ 3 < ((1 + t) ^ (1 / 3 : ℝ)) ^ 3 := by gcongr
  norm_num at this ⊢; linarith

/-- at or below the switch the dot is less than `.37` -/
theorem dot_lt_of_active {b a t : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hs : b + a ≤ 0.26) (ht : -1 < t)
    (h : (2.25 + 0.25 * b + 0.45 * a) * (1 + t) ^ (1 / 3 : ℝ) ≤ W H b + W M a) : t < 0.37 := by
  have k := (K_ratio hb ha hs).2
  have l0 : 0 < 2.25 + 0.25 * b + 0.45 * a := by linarith
  have r : (1 + t) ^ (1 / 3 : ℝ) < 1.11 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) l0.le
    linarith
  have e := cube_rpow (by linarith : 0 ≤ 1 + t)
  have r0 : 0 ≤ (1 + t) ^ (1 / 3 : ℝ) := rpow_nonneg (by linarith) _
  have : ((1 + t) ^ (1 / 3 : ℝ)) ^ 3 < (1.11 : ℝ) ^ 3 := by gcongr
  norm_num at this ⊢; linarith

theorem switch_range {b a T : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hs : b + a ≤ 0.26) (ht : -1 < T)
    (h : (2.25 + 0.25 * b + 0.45 * a) * (1 + T) ^ (1 / 3 : ℝ) = W H b + W M a) :
    0.27 < T ∧ T < 0.37 :=
  ⟨dot_gt_of_bare hb ha hs ht h.ge, dot_lt_of_active hb ha hs ht h.le⟩

/-! ### Curvature -/

theorem circB_pos' {h x : ℝ} (h0 : 0 < h) (x0 : 0 < x) (x1 : x < π / 2) : 0 < circB h x :=
  arctan_pos.2 (div_pos (tan_pos_of_pos_of_lt_pi_div_two x0 x1) h0)

theorem edgeV_le_bare {b a h x : ℝ} (h0 : 0 < h) (x0 : 0 < x) (x1 : x < π / 2) :
    ∀ᶠ y in 𝓝 x, edgeV b a h y ≤
      (0 * (1 + circT h y) ^ (0 : ℝ) + (W H b + W M a)) * circB h y + 0 - (-0.589) * circT h y := by
  filter_upwards [lt_mem_nhds x0, gt_mem_nhds x1] with y y0 y1
  have B := circB_pos' h0 y0 y1
  have : coefHM b a (circT h y) ≤ W H b + W M a := by rw [coefHM_eq]; exact min_le_left _ _
  have := mul_le_mul_of_nonneg_right this B.le
  simp only [edgeV, edgeTerm]; linarith

theorem edgeV_le_active {b a h x : ℝ} (h0 : 0 < h) (x0 : 0 < x) (x1 : x < π / 2) :
    ∀ᶠ y in 𝓝 x, edgeV b a h y ≤ ((2.25 + 0.25 * b + 0.45 * a) * (1 + circT h y) ^ (1 / 3 : ℝ) + 0)
      * circB h y + 0 - (-0.589) * circT h y := by
  filter_upwards [lt_mem_nhds x0, gt_mem_nhds x1] with y y0 y1
  have B := circB_pos' h0 y0 y1
  have : coefHM b a (circT h y) ≤ (2.25 + 0.25 * b + 0.45 * a) * (1 + circT h y) ^ (1 / 3 : ℝ) := by
    rw [coefHM_eq]; exact min_le_right _ _
  have := mul_le_mul_of_nonneg_right this B.le
  simp only [edgeV, edgeTerm]; linarith

theorem continuous_lamT (b a h : ℝ) :
    Continuous fun y => (2.25 + 0.25 * b + 0.45 * a) * (1 + circT h y) ^ (1 / 3 : ℝ) := by
  refine continuous_const.mul ((continuous_const.add (continuous_circT h)).rpow_const ?_)
  exact fun _ => Or.inr (by norm_num)

/-- `H_V` on the bare branch: `K h sin 2x / S² - 2.356 cos 2x`, times `1 - h²` -/
theorem curv_bare_edge {b a h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (x0 : 0 < x) (x1 : x < π / 2)
    (br : W H b + W M a ≤ (2.25 + 0.25 * b + 0.45 * a) * (1 + circT h x) ^ (1 / 3 : ℝ)) :
    CurvGe (edgeV b a h) x ((1 - h ^ 2) *
      ((W H b + W M a) * h * sin (2 * x) / circS h x ^ 2 - 2.356 * cos (2 * x))) := by
  have := branchCurv (coefHM b a) (fun t => 0.589 * t) h x 0 (W H b + W M a) 0 (-0.589) 0 h0 h1
    (abs_lt.2 ⟨by linarith [pi_pos], x1⟩)
    (by simp only [edgeTerm]; rw [coefHM_eq, min_eq_left br]; ring) (edgeV_le_bare h0 x0 x1)
  refine Eq.mp (congrArg _ ?_) this
  unfold curvJ
  rw [rpow_zero]; ring

/-- `H_V` on the active branch: `λ J(x) - 2.356 cos 2x`, times `1 - h²` -/
theorem curv_active_edge {b a h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (x1 : |x| < π / 2)
    (br : (2.25 + 0.25 * b + 0.45 * a) * (1 + circT h x) ^ (1 / 3 : ℝ) < W H b + W M a) :
    CurvGe (edgeV b a h) x ((2.25 + 0.25 * b + 0.45 * a) * curvJ (1 / 3) h x
      - (1 - h ^ 2) * (2.356 * cos (2 * x))) := by
  have := branchCurv (coefHM b a) (fun t => 0.589 * t) h x (2.25 + 0.25 * b + 0.45 * a) 0 (1 / 3)
    (-0.589) 0 h0 h1 x1
    (by simp only [edgeTerm]; rw [coefHM_eq, min_eq_right br.le]; ring)
    (by
      filter_upwards [(continuous_lamT b a h).continuousAt.eventually (gt_mem_nhds br)] with y hy
      simp only [edgeTerm]; rw [coefHM_eq, min_eq_right hy.le]; linarith)
  refine Eq.mp (congrArg _ ?_) this
  ring

/-! ### The minimum on the circle -/

/-- an admissible `HHM` face in circle coordinates: `z` on `HH`, `x`, `y` on `HM` -/
structure Cir (a b c t X Y h z x y : ℝ) : Prop where
  hh : 0.63 ≤ h
  h1 : h < 1
  comp : IsComp z x y
  t_eq : t = circT h z
  X_eq : X = circT h x
  Y_eq : Y = circT h y

theorem adm_lt {a b c t X Y : ℝ} (A : Adm a b c t X Y) : t ≤ 0.63 ∧ X ≤ 0.63 ∧ Y ≤ 0.63 := by
  obtain ⟨⟨h1, h2, h3, hs⟩, l1, l2, l3, e1, e2, e3, hg⟩ := A
  exact ⟨e1.trans (contactSmall _ _ h2 h3 (by linarith)).2,
    e2.trans (contactSmall _ _ h3 h1 (by linarith)).2,
    e3.trans (contactSmall _ _ h1 h2 (by linarith)).2⟩

theorem adm_triDots {a b c t X Y : ℝ} (A : Adm a b c t X Y) : TriDots t X Y := by
  obtain ⟨h1, h2, h3⟩ := adm_lt A
  exact ⟨A.lo₁, by linarith, A.lo₂, by linarith, A.lo₃, by linarith, A.height.1⟩

theorem exists_cir {a b c t X Y : ℝ} (A : Adm a b c t X Y) :
    ∃ h z x y, Cir a b c t X Y h z x y := by
  obtain ⟨h1, h2, h3⟩ := adm_lt A
  obtain ⟨h, z, x, y, hh, h1', H, e1, e2, e3⟩ := circleExists 0.63 t X Y (by norm_num)
    (by norm_num) (by linarith) (by linarith) (by linarith) A.height
  exact ⟨h, z, x, y, hh, h1', H, e1, e2, e3⟩

theorem Cir.h0 {a b c t X Y h z x y : ℝ} (Q : Cir a b c t X Y h z x y) : 0 < h := by linarith [Q.hh]

/-- moving `x` at fixed `x + y` does not lower the two `HM` terms -/
theorem circle_min {a b c t X Y h z x y : ℝ} (m : IsMinHHM a b c t X Y)
    (Q : Cir a b c t X Y h z x y) (f2 : X < contact (1 + c) (1 + a))
    (f3 : Y < contact (1 + a) (1 + b)) :
    ∀ᶠ s in 𝓝 x, edgeV c a h x + edgeV b a h (x + y - x) ≤ edgeV c a h s + edgeV b a h (x + y - s) := by
  have h0 := Q.h0
  have h1 := Q.h1
  have sub : Continuous fun s : ℝ => x + y - s := continuous_const.sub continuous_id
  have ex : x + y - x = y := by ring
  have o1 : ∀ᶠ s in 𝓝 x, |s| < π / 2 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds Q.comp.2.1
  have o2 : ∀ᶠ s in 𝓝 x, |x + y - s| < π / 2 :=
    (isOpen_lt sub.abs continuous_const).mem_nhds (by
      show |x + y - x| < π / 2
      rw [ex]; exact Q.comp.2.2.1)
  have o3 : ∀ᶠ s in 𝓝 x, circT h s < contact (1 + c) (1 + a) :=
    (continuous_circT h).continuousAt.eventually (gt_mem_nhds (by rw [← Q.X_eq]; exact f2))
  have o4 : ∀ᶠ s in 𝓝 x, circT h (x + y - s) < contact (1 + a) (1 + b) :=
    ((continuous_circT h).comp sub).continuousAt.eventually (gt_mem_nhds (by
      show circT h (x + y - x) < _
      rw [ex, ← Q.Y_eq]; exact f3))
  filter_upwards [o1, o2, o3, o4] with s s1 s2 s3 s4
  have H' : IsComp z s (x + y - s) := ⟨Q.comp.1, s1, s2, by linarith [Q.comp.2.2.2]⟩
  obtain ⟨-, hg, b1, -⟩ := circleFormulas h _ _ _ h0 h1 H'
  obtain ⟨-, -, b2, -⟩ := circleFormulas h _ _ _ h0 h1 H'.rot
  obtain ⟨-, -, b3, -⟩ := circleFormulas h _ _ _ h0 h1 H'.rot.rot
  obtain ⟨-, -, c1, -⟩ := circleFormulas h _ _ _ h0 h1 Q.comp
  obtain ⟨-, -, c2, -⟩ := circleFormulas h _ _ _ h0 h1 Q.comp.rot
  obtain ⟨-, -, c3, -⟩ := circleFormulas h _ _ _ h0 h1 Q.comp.rot.rot
  have A := m.adm
  have key := m.le (circT h z) (circT h s) (circT h (x + y - s))
    ⟨A.toLifts, circT_gt h0 h1 _, circT_gt h0 h1 _, circT_gt h0 h1 _,
      by rw [← Q.t_eq]; exact A.le₁, s3.le, s4.le, hg _ (by norm_num) Q.hh⟩
  rw [Q.t_eq, Q.X_eq, Q.Y_eq, r6_score_form, r6_score_form, b1, b2, b3, c1, c2, c3] at key
  simp only [edgeV, edgeTerm]
  rw [ex]
  linarith

/-- the two curvatures cannot have positive sum at a minimum -/
theorem no_pair {a b c t X Y h z x y κ κ' : ℝ} (m : IsMinHHM a b c t X Y)
    (Q : Cir a b c t X Y h z x y) (f2 : X < contact (1 + c) (1 + a))
    (f3 : Y < contact (1 + a) (1 + b)) (k : CurvGe (edgeV c a h) x κ)
    (k' : CurvGe (edgeV b a h) y κ') : κ + κ' ≤ 0 := by
  by_contra hc
  exact k.pair (σ := x + y) (by rw [show x + y - x = y by ring]; exact k') (not_le.1 hc)
    (circle_min m Q f2 f3)

/-- "Switches precluded by the downward jumps." -/
theorem no_switch {a b c t X Y h z x y κ : ℝ} (m : IsMinHHM a b c t X Y)
    (Q : Cir a b c t X Y h z x y) (f2 : X < contact (1 + c) (1 + a))
    (f3 : Y < contact (1 + a) (1 + b)) (x0 : 0 < x) (k : CurvGe (edgeV b a h) y κ)
    (sw : (2.25 + 0.25 * c + 0.45 * a) * (1 + X) ^ (1 / 3 : ℝ) = W H c + W M a) : False := by
  have h0 := Q.h0
  have h1 := Q.h1
  have x1 := (abs_lt.1 Q.comp.2.1).2
  have co := cos_pos_of_abs Q.comp.2.1
  have loc := circle_min m Q f2 f3
  obtain ⟨n, n', n'', e, l, d, -, -⟩ := k
  set lam := 2.25 + 0.25 * c + 0.45 * a with hl
  set K := W H c + W M a
  rw [Q.X_eq] at sw
  have T (y : ℝ) : 1 + circT h y = 2 * circS h y := by rw [circT_eq]; ring
  have tend : Tendsto (fun s => x + y - s) (𝓝 x) (𝓝 y) := by
    have co' : Continuous fun s : ℝ => x + y - s := by fun_prop
    have : Tendsto (fun s => x + y - s) (𝓝 x) (𝓝 (x + y - x)) := co'.tendsto x
    rwa [show x + y - x = y by ring] at this
  have dn : HasDerivAt (fun s => n (x + y - s)) (n' y * (-1)) x := by
    have d0 := d.self_of_nhds
    have e0 : x + y - x = y := by ring
    rw [← e0] at d0
    have := d0.comp x ((hasDerivAt_id x).const_sub (x + y))
    rwa [e0] at this
  have dT := ((hasDerivAt_circS h x).const_mul 2).sub_const 1
  -- a majorant `f` of the first term, equal to it at `x`, has the derivative `n' y`
  have main {f : ℝ → ℝ} {f' : ℝ} (ef : f x = edgeV c a h x) (lf : ∀ᶠ s in 𝓝 x, edgeV c a h s ≤ f s)
      (df : HasDerivAt f f' x) : f' = n' y := by
    have lm : IsLocalMin (fun s => f s + n (x + y - s)) x := by
      filter_upwards [loc, lf, tend.eventually l] with s h1 h2 h3
      have : x + y - x = y := by ring
      rw [this] at h1
      simp only [this, ef, e]; linarith
    have := lm.hasDerivAt_eq_zero (df.add dn)
    linarith
  have B := circB_pos' h0 x0 x1
  have S := circS_pos h0 h1 x
  have m1 := main (f := fun s => K * circB h s + 0.589 * (2 * circS h s - 1))
    (by simp only [edgeV, edgeTerm]; rw [coefHM_eq, min_eq_left sw.ge, circT_eq])
    ((edgeV_le_bare h0 x0 x1).mono fun s hs => hs.trans (le_of_eq (by rw [circT_eq]; ring)))
    (((hasDerivAt_circB h0 h1 co).const_mul K).add (dT.const_mul 0.589))
  have m2 := main (f := fun s => lam * ((2 * circS h s) ^ (1 / 3 : ℝ) * circB h s)
      + 0.589 * (2 * circS h s - 1))
    (by simp only [edgeV, edgeTerm]; rw [coefHM_eq, min_eq_right sw.le, T, circT_eq]; ring)
    ((edgeV_le_active h0 x0 x1).mono fun s hs => hs.trans (le_of_eq (by rw [T, circT_eq]; ring)))
    (((hasDerivAt_Y h0 h1 co (1 / 3)).const_mul lam).add (dT.const_mul 0.589))
  rw [T] at sw
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have s2 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have K0 : 0 < K := by rw [← sw]; have := m.adm.h₁; have := m.adm.h₃; positivity
  have e3 : lam * Y1 (1 / 3) h x =
      K / circS h x * (1 / 3 * ((1 - h ^ 2) * sin (2 * x)) * circB h x) + K * (h / circS h x) := by
    unfold Y1; rw [← sw]; ring
  have : 0 < K / circS h x * (1 / 3 * ((1 - h ^ 2) * sin (2 * x)) * circB h x) := by positivity
  linarith

end KeplerHand.Hex
