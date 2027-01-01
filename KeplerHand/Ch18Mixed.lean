module

public import KeplerHand.Contracts.LongDefs
public import KeplerHand.Numerics
public import KeplerHand.Ch17
public import KeplerHand.Ch20.Angles

/-! Chapter 18 (`MixedLift.tex`): the geometric range of a long side and the extra lift.

| paper | Lean |
|---|---|
| Section 1, the first display, on the dots | `midpoint` |
| Section 1, `t > K - .6 g` | `range_aux`, `longRange` |
| Section 1, the determinant stays positive (Chapter 17, Section 3) | `longDet` |
| Section 2, `Y` to `X`, then to `.63` | `angle_ge_corner` |
| Section 2, `cos α₃` and `dα₃/df` at the corner | `corner_arg`, `corner_deriv` |
| Section 2, `(1+t)² D` increases in `t` | `sqD_anti` |
| Section 2, the angle is concave in `f` | `corner_concave` |
| Section 2, the bounds at `f = 0, 1` | `corner_zero`, `corner_one` |
| Section 2, `α₃ ≥ A_* - .22 - .45 f` | `liftAngle` |
| formula (4) | `extraLift` | -/

@[expose] public section

namespace KeplerHand.Ch18
open KeplerHand.Long

/-- The first display of Section 1 for three dots with plane distance at least `h`: the squared
length `(1+t)/2` of the midpoint is at least that of its projection to the span of the common
normal and the third vector. The side condition holds for all faces with a long side. -/
theorem midpoint {h t X Y : ℝ} (hh : HeightGe h t X Y) (h1 : h ^ 2 < 1) (ht : t < 1)
    (hs : (X - Y) ^ 2 < 2 * (1 - t) * (1 - h ^ 2)) :
    h ^ 2 + ((X + Y) / 2 - h ^ 2) ^ 2 / (1 - h ^ 2) ≤ (1 + t) / 2 := by
  obtain ⟨hD, hh⟩ := hh
  unfold gramD at hh
  obtain ⟨H, eH⟩ : ∃ H, H = h ^ 2 := ⟨_, rfl⟩
  rw [← eH] at hh h1 hs ⊢
  have hkey : 2 * (1 - t) * ((X + Y) / 2 - H) ^ 2 ≤
      (1 + t - 2 * H) * ((1 - t) * (1 - H) - (X - Y) ^ 2 / 2) := by nlinarith [hh]
  have hc : 0 < (1 - t) * (1 - H) - (X - Y) ^ 2 / 2 := by linarith
  have h0 : 0 ≤ 2 * (1 - t) * ((X + Y) / 2 - H) ^ 2 := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  have hq : 0 ≤ 1 + t - 2 * H := by
    by_contra hn
    push Not at hn
    nlinarith [mul_neg_of_neg_of_pos hn hc]
  have h3 : (1 - t) * (2 * ((X + Y) / 2 - H) ^ 2) ≤ (1 - t) * ((1 + t - 2 * H) * (1 - H)) := by
    nlinarith [mul_nonneg hq (sq_nonneg (X - Y))]
  have h4 := le_of_mul_le_mul_left h3 (by linarith)
  have hH : 0 < 1 - H := by linarith
  have h5 : ((X + Y) / 2 - H) ^ 2 / (1 - H) ≤ (1 + t - 2 * H) / 2 := by
    rw [div_le_iff₀ hH]; linarith
  linarith

/-- `t ≥ -.2062 + (.2062+v)²/1.2062 > K - .6 g` -/
theorem range_aux : ∀ a b t : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
    HeightGe 0.63 t (0.5 + 0.13 * (a + b)) (0.5 + 0.13 * b) → t ≤ 11 / 27 →
    11 / 27 - 0.6 * (1 - (0.13 * a + 0.26 * b)) < t := by
  intro a b t ha hb hab hh htK
  have h := midpoint hh (by norm_num) (by linarith) (by nlinarith)
  obtain ⟨v, hv⟩ : ∃ v, v = 0.13 * a + 0.26 * b := ⟨_, rfl⟩
  have e : ((0.5 + 0.13 * (a + b) + (0.5 + 0.13 * b)) / 2 - 0.63 ^ 2 : ℝ) = (0.2062 + v) / 2 := by
    rw [hv]; ring
  rw [e] at h
  rw [← hv]
  have h2 : -0.2062 + (0.2062 + v) ^ 2 / 1.2062 ≤ t := by
    have : 0.63 ^ 2 + ((0.2062 + v) / 2) ^ 2 / (1 - 0.63 ^ 2) =
        (1 + (-0.2062 + (0.2062 + v) ^ 2 / 1.2062)) / 2 := by ring
    linarith
  have h3 : 11 / 27 - 0.6 * (1 - v) < -0.2062 + (0.2062 + v) ^ 2 / 1.2062 := by
    -- a quadratic with positive leading coefficient and negative discriminant
    have h4 : 11 / 27 - 0.6 * (1 - v) + 0.2062 < (0.2062 + v) ^ 2 / 1.2062 := by
      rw [lt_div_iff₀ (by norm_num)]
      nlinarith [sq_nonneg (v - 0.15566)]
    linarith
  linarith

theorem longRange : LongRange := by
  intro t X Y hY hYX hX ht hh
  have h := range_aux ((X - Y) / 0.13) ((Y - 1 / 2) / 0.13) t
    (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
    (by rw [← add_div, div_le_one (by norm_num)]; linarith)
  have e1 : 0.5 + 0.13 * ((X - Y) / 0.13 + (Y - 1 / 2) / 0.13) = X := by ring
  have e2 : 0.5 + 0.13 * ((Y - 1 / 2) / 0.13) = Y := by ring
  have e3 : 0.13 * ((X - Y) / 0.13) + 0.26 * ((Y - 1 / 2) / 0.13) = X + Y - 1 := by ring
  rw [e1, e2, e3] at h
  linarith [h hh ht]

/-- The determinant stays positive on the whole range, by Chapter 17, Section 3. -/
theorem longDet : LongDetPos := by
  intro a b f ha hb hab hf0 hf1
  have h := Ch17.gramLower (0.6 * f) (lX a b) (lY b) (by linarith) (by linarith)
    (by unfold lX; linarith) (by unfold lX; linarith) (by unfold lY; linarith)
    (by unfold lY; linarith)
  have e : Ch17.tl (0.6 * f) (lX a b) (lY b) = lt a b f := by
    unfold Ch17.tl lt lX lY; ring
  rw [e] at h
  linarith

/-! ### Section 2: the angle bound -/

/-- `α₃` at the corner `X = Y = .63`, as a function of `f`; there `t = K - .444 f` -/
noncomputable def corner (f : ℝ) : ℝ := ang 0.63 (11 / 27 - 0.444 * f) 0.63

/-- First increase `Y` to `X`, then the common value to `.63`. -/
theorem angle_ge_corner {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) : corner f ≤ ang (lY b) (lt a b f) (lX a b) := by
  have hl0 : 0 ≤ 0.6 * f := by linarith
  have hl1 : 0.6 * f ≤ 0.6 := by linarith
  have hX1 : lX a b ≤ 0.63 := by unfold lX; linarith
  have hY0 : 0.5 ≤ lY b := by unfold lY; linarith
  have hYX : lY b ≤ lX a b := by unfold lX lY; linarith
  have h1 := Ch17.angle3Anti (0.6 * f) (lX a b) (lY b) (lX a b) hl0 hl1 hY0 hYX le_rfl hX1
  have h2 := Ch17.angle3Diag (0.6 * f) (lX a b) 0.63 hl0 hl1 (hY0.trans hYX) hX1 le_rfl
  have e1 : Ch17.tl (0.6 * f) (lX a b) (lY b) = lt a b f := by unfold Ch17.tl lt lX lY; ring
  have e2 : Ch17.tl (0.6 * f) 0.63 0.63 = 11 / 27 - 0.444 * f := by unfold Ch17.tl; ring
  rw [e1] at h1
  rw [e2] at h2
  exact h2.trans h1

/-- `cos α₃ = .63/√(1-.63²) √((1-t)/(1+t))` at the corner -/
theorem corner_arg {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    Real.cos (corner f) = 0.63 / √(1 - 0.63 ^ 2) *
      √((1 - (11 / 27 - 0.444 * f)) / (1 + (11 / 27 - 0.444 * f))) := by
  obtain ⟨t, et⟩ : ∃ t, t = 11 / 27 - 0.444 * f := ⟨_, rfl⟩
  have hD := longDet 0 1 f le_rfl zero_le_one (by norm_num) hf0 hf1
  have e1 : lt 0 1 f = t := by rw [et]; unfold lt; ring
  have e2 : lX 0 1 = 0.63 := by unfold lX; norm_num
  have e3 : lY 1 = 0.63 := by unfold lY; norm_num
  rw [e1, e2, e3] at hD
  have hp : 0 < 1 - t := by rw [et]; linarith
  have hS : 0 < 1 + t := by rw [et]; linarith
  have h : TriDots t 0.63 0.63 :=
    ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num, hD⟩
  unfold corner
  rw [← et, cosAng _ _ _ h.rot.rot]
  have r1 := Real.sqrt_pos.2 hp
  have r2 := Real.sqrt_pos.2 hS
  have r3 : 0 < √(1 - (0.63 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have q1 := Real.sq_sqrt hp.le
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.sqrt_mul hp.le, Real.sqrt_div hp.le]
  field_simp
  rw [q1]

/-- `dα₃/df = -.444 (.63) / ((1+t) √D)` at the corner -/
theorem corner_deriv {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt corner (-(0.444 * 0.63) / ((1 + (11 / 27 - 0.444 * f)) *
      √(gramD (11 / 27 - 0.444 * f) 0.63 0.63))) f := by
  have h := Ch20.d_ang2 Ch20.pos_B Ch20.in_B hf
  have hS := (Ch20.pos_B f hf).2.1
  have hp := (Ch20.pos_B f hf).2.2
  have hD := Real.sqrt_pos.2 (Ch20.pos_B f hf).1
  have eX : ((Ch20.nB.X : ℚ) : ℝ) = 0.63 := by norm_num [Ch20.nB]
  have eY : ((Ch20.nB.Y : ℚ) : ℝ) = 0.63 := by norm_num [Ch20.nB]
  have el : ((Ch20.nB.l : ℚ) : ℝ) = 0.444 := by norm_num [Ch20.nB]
  have et : ∀ f, Ch20.ev Ch20.nB.tL f = 11 / 27 - 0.444 * f := fun f => by
    rw [Ch20.ev_tL, el]
  rw [Ch20.ev_SL, Ch20.ev_pL, Ch20.ev_DL] at h
  rw [Ch20.ev_SL] at hS
  rw [Ch20.ev_pL] at hp
  rw [Ch20.ev_DL] at hD
  simp only [eX, eY, el, et] at h hS hp hD
  have e : corner = fun f => ang 0.63 0.63 (11 / 27 - 0.444 * f) :=
    funext fun f => ang_swap _ _ _
  rw [e]
  refine h.congr_deriv ?_
  obtain ⟨t, ht⟩ : ∃ t, t = 11 / 27 - 0.444 * f := ⟨_, rfl⟩
  rw [← ht] at hS hp hD ⊢
  rw [show 0.63 - 0.63 * t = 0.63 * (1 - t) by ring]
  field_simp

/-- `(1+t)² D` increases in `t`: here `D > 1/6` and `dD/dt = 2(.63² - t) > -.022`. -/
theorem sqD_anti : MonotoneOn (fun t : ℝ => (1 + t) ^ 2 * gramD t 0.63 0.63)
    (Set.Icc (11 / 27 - 0.444) (11 / 27)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * gramD t 0.63 0.63)
      ((1 + t) * (2 * gramD t 0.63 0.63 + (1 + t) * (2 * (0.63 ^ 2 - t)))) t := by
    intro t
    have h1 := (((hasDerivAt_id t).const_add 1).pow 2)
    have h2 := gramDeriv id (fun _ => 0.63) (fun _ => 0.63) 1 0 0 t (hasDerivAt_id t)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    refine (h1.mul h2).congr_deriv ?_
    simp
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => ?_)
  obtain ⟨h0, h1⟩ := interior_subset ht
  have hD : 1 / 6 < gramD t 0.63 0.63 := by unfold gramD; nlinarith
  have hD' : -0.022 < 2 * (0.63 ^ 2 - t) := by linarith
  have hS : 0 < 1 + t := by linarith
  apply mul_nonneg hS.le
  nlinarith

/-- The angle at the corner is concave in `f`. -/
theorem corner_concave : ConcaveOn ℝ (Set.Icc 0 1) corner := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun f hf => (corner_deriv hf).continuousAt.continuousWithinAt)
    (fun f hf => (corner_deriv (interior_subset hf)).differentiableAt.differentiableWithinAt)
  intro f hf g hg hfg
  have hf' := interior_subset hf
  have hg' := interior_subset hg
  rw [(corner_deriv hf').deriv, (corner_deriv hg').deriv]
  have eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 + (11 / 27 - 0.444 * x)) *
      √(gramD (11 / 27 - 0.444 * x) 0.63 0.63) =
      √((1 + (11 / 27 - 0.444 * x)) ^ 2 * gramD (11 / 27 - 0.444 * x) 0.63 0.63) := by
    intro x hx
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hx.2])]
  rw [eq f hf', eq g hg', neg_div, neg_div, neg_le_neg_iff]
  have hm := sqD_anti (a := 11 / 27 - 0.444 * g) (b := 11 / 27 - 0.444 * f)
    ⟨by linarith [hg'.2], by linarith [hg'.1]⟩ ⟨by linarith [hf'.2], by linarith [hf'.1]⟩
    (by linarith)
  have hpos : 0 < (1 + (11 / 27 - 0.444 * g)) ^ 2 * gramD (11 / 27 - 0.444 * g) 0.63 0.63 := by
    have h1 : 0 < 1 + (11 / 27 - 0.444 * g) := by linarith [hg'.2]
    have h2 : 1 / 6 < gramD (11 / 27 - 0.444 * g) 0.63 0.63 := by
      unfold gramD; nlinarith [hg'.1, hg'.2]
    positivity
  exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hpos) (Real.sqrt_le_sqrt hm)

theorem Astar_lt' : Astar < 1.23096 := lt_trans Astar_lt (by norm_num)

/-- `cos α₃ < cos x` at the corner gives `α₃ > x`. -/
theorem corner_gt {f x : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hx1 : x ≤ 3)
    (h : 0.63 / √(1 - 0.63 ^ 2) *
      √((1 - (11 / 27 - 0.444 * f)) / (1 + (11 / 27 - 0.444 * f))) < Real.cos x) :
    x < corner f := by
  by_contra hc
  push Not at hc
  have h2 : Real.cos x ≤ Real.cos (corner f) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      (by linarith [Real.pi_gt_three]) hc
  rw [corner_arg hf0 hf1] at h2
  linarith

/-- the lower bound at `f = 0`, from the cosine at `1.23096 - .22` -/
theorem corner_zero : Astar - 0.22 < corner 0 := by
  have h : 1.23096 - 0.22 < corner 0 :=
    corner_gt le_rfl zero_le_one (by norm_num) (by num_bound)
  linarith [Astar_lt']
/-- the lower bound at `f = 1`, from the cosine at `1.23096 - .67` -/
theorem corner_one : Astar - 0.67 < corner 1 := by
  have h : 1.23096 - 0.67 < corner 1 :=
    corner_gt zero_le_one le_rfl (by norm_num) (by num_bound)
  linarith [Astar_lt']

/-- `α₃ ≥ A_* - .22 - .45 f`: the chord between the endpoints -/
theorem liftAngle : LiftAngle := by
  intro a b f ha hb hab hf0 hf1
  have h1 := angle_ge_corner ha hb hab hf0 hf1
  have h2 := corner_concave.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp) (sub_nonneg.2 hf1) hf0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h2
  have h3 := mul_le_mul_of_nonneg_left corner_zero.le (sub_nonneg.2 hf1)
  have h4 := mul_le_mul_of_nonneg_left corner_one.le hf0
  change _ ≤ ang (lY b) (lt a b f) (lX a b) - Astar
  linarith

/-- Chapter 18, formula (4), with `τ = .444` for `V_l ≥ 0` and `.6` otherwise. -/
theorem extraLift (a b f P₃ s₃ Vs Vl : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hs : 0 ≤ s₃) :
    P₃ - s₃ * (0.22 + 0.45 * f) - 0.13 * max Vs 0
        + (0.5 - 11 / 27 + (if 0 ≤ Vl then 0.444 else 0.6) * f) * Vl
      ≤ P₃ + s₃ * dev 2 a b f + Vs * (0.5 - lX a b) + Vl * (0.5 - lt a b f) := by
  have h1 := mul_le_mul_of_nonneg_left (liftAngle a b f ha hb hab hf0 hf1) hs
  have h2 : -0.13 * max Vs 0 ≤ Vs * (0.5 - lX a b) := by
    have e : Vs * (0.5 - lX a b) = -(0.13 * (a + b)) * Vs := by unfold lX; ring
    rw [e]
    nlinarith [le_max_left Vs 0, le_max_right Vs 0,
      mul_le_mul_of_nonneg_left (le_max_left Vs 0) (add_nonneg ha hb),
      mul_le_mul_of_nonneg_right hab (le_max_right Vs 0)]
  have h3 : (0.5 - 11 / 27 + (if 0 ≤ Vl then 0.444 else 0.6) * f) * Vl ≤
      Vl * (0.5 - lt a b f) := by
    have e : Vl * (0.5 - lt a b f) =
        (0.5 - 11 / 27 + 0.6 * f * (1 - (0.13 * a + 0.26 * b))) * Vl := by
      unfold lt; ring
    rw [e]
    split_ifs with hV
    · apply mul_le_mul_of_nonneg_right _ hV
      nlinarith
    · push Not at hV
      apply mul_le_mul_of_nonpos_right _ hV.le
      have : 0 ≤ f * (0.13 * a + 0.26 * b) := by positivity
      nlinarith
  linarith

end KeplerHand.Ch18
