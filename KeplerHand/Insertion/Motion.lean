module

public import KeplerHand.Insertion.Basic
public import KeplerHand.Ch2B.Gain
public import KeplerHand.Contracts.Ch2B

/-! Chapter 7, Section 2, "An angle restriction" and "Two contacts at fixed `Z`".

* `B`, `sgn_le_B`, `B_63`, `B_zero`: the bound `B(x)` and the two values used.
* `dot_lt`: `t < .39`.
* `t_deriv`, `height_deriv`, `sgn_deriv`, `skew_deriv`: the four displayed derivatives of the motion.
* `coef_t`: `1.79 b_i / (3 (1+t)^{2/3}) < .78`.
* `move`: raising `X` at fixed `Y, Z` and lifts lowers the score.
* `two_contacts`: the conclusion of the subsection, both sides raised to contact. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ins

/-- `B(x)` -/
noncomputable def B (x : ℝ) : ℝ := arccos (0.63 / √0.6031 * √((1 - x) / (1 + x)))

theorem sgn_le_B {a b c : ℝ} (h : TriDots a b c) (hh : HeightGe 0.63 a b c) :
    |sgnAng a b c| ≤ B a := by
  obtain ⟨h1, h2⟩ := cos_sgn_sq h hh
  obtain ⟨r1, r2⟩ := sgnRange a b c h
  have p1 : 0 < 1 + a := by linarith [h.lo₁]
  have p2 : 0 < 1 - a := by linarith [h.hi₁]
  have hp : |sgnAng a b c| ≤ π := (abs_lt.2 ⟨r1, r2⟩).le.trans (by linarith [pi_pos])
  rw [← arccos_cos (abs_nonneg _) hp, cos_abs]
  apply arccos_le_arccos
  apply abs_le_of_sq_le_sq' _ h2.le |>.2
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  rw [show (0.63 : ℝ) ^ 2 / 0.6031 * ((1 - a) / (1 + a)) = 0.3969 * (1 - a) / (0.6031 * (1 + a)) by
    field_simp; norm_num]
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem B_mono {x y : ℝ} (hx : -1 < x) (h : x ≤ y) (_ : y < 1) : B x ≤ B y := by
  apply arccos_le_arccos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem B_eq {x : ℝ} : 0.63 / √0.6031 * √((1 - x) / (1 + x))
    = √(0.3969 / 0.6031 * ((1 - x) / (1 + x))) := by
  rw [Real.sqrt_mul (by norm_num) ((1 - x) / (1 + x)), Real.sqrt_div (by norm_num) 0.6031,
    show (0.3969 : ℝ) = 0.63 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem B_63 : B 0.63 < 1.174 := by
  have h5 : cos 1.174 < 0.38647 := by num_bound
  have h6 : 0.38647 < 0.63 / √0.6031 * √((1 - 0.63) / (1 + 0.63)) := by
    rw [B_eq]
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have h7 : 0.63 / √0.6031 * √((1 - 0.63) / (1 + 0.63)) ≤ 1 := by
    rw [B_eq]
    apply Real.sqrt_le_one.2; norm_num
  have h8 : arccos (cos 1.174) = 1.174 := arccos_cos (by norm_num) (by linarith [pi_gt])
  rw [← h8]
  exact arccos_lt_arccos (neg_one_le_cos _) (h5.trans h6) h7

theorem B_zero : B 0 < 0.63 := by
  have h5 : cos 0.63 < 0.809 := by num_bound
  have h8 : arccos (cos 0.63) = 0.63 := arccos_cos (by norm_num) (by linarith [pi_gt])
  have h9 : arccos √(0.3969 / 0.6031 * ((1 - 0) / (1 + 0))) < arccos (cos 0.63) := by
   apply arccos_lt_arccos (neg_one_le_cos _)
   · apply h5.trans; apply Real.lt_sqrt_of_sq_lt; norm_num
   · apply Real.sqrt_le_one.2; norm_num
  unfold B
  rw [B_eq]
  exact h9.trans_eq h8

/-- the dot `t` as a function of `X` at fixed `Y` and `Z`, `C = cos Z` -/
noncomputable def tt (Y C X : ℝ) : ℝ := X * Y + √(1 - X ^ 2) * √(1 - Y ^ 2) * C

theorem cos_lo {Z : ℝ} (h : 2 * π - 4 * 1.174 ≤ Z) (h' : Z ≤ π) : cos Z ≤ -0.016 := by
  have h1 : cos Z ≤ cos 1.587 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) h' (by linarith [pi_gt])
  have h2 : cos 1.587 < -0.016 := by num_bound
  linarith

/-- `t ≤ .63² + .6031 cos(4(1.174)) < .39` -/
theorem dot_lt {Y C X : ℝ} (hX0 : 0 < X) (hX : X ≤ 0.63) (hY0 : 0 < Y) (hY : Y ≤ 0.63)
    (hC : C ≤ -0.016) : tt Y C X < 0.39 := by
  have h1 := sin_mul_ge hX0 hX hY0 hY
  have h2 : X * Y ≤ 0.63 * 0.63 := by gcongr
  unfold tt; nlinarith

theorem t_deriv {Y C X : ℝ} (h0 : -1 < X) (h1 : X < 1) :
    HasDerivAt (tt Y C) ((Y - tt Y C X * X) / (1 - X ^ 2)) X := by
  have h3 : 0 < 1 - X ^ 2 := by nlinarith
  have hs := Real.sqrt_pos.2 h3
  have e := Real.sq_sqrt h3.le
  have d1 : HasDerivAt (fun q : ℝ => 1 - q ^ 2) (-(2 * X)) X := by
    simpa using ((hasDerivAt_pow 2 X).const_sub 1)
  have d2 := ((d1.sqrt h3.ne').mul_const (√(1 - Y ^ 2))).mul_const C
  refine (((hasDerivAt_id X).mul_const Y).add d2).congr_deriv ?_
  unfold tt
  rw [eq_div_iff h3.ne']
  field_simp
  linear_combination (X * √(1 - Y ^ 2) * C) * e

section
variable {Y X t D : ℝ}

/-- `b_i'` -/
theorem b_alg {F t X Y : ℝ} (hF : F ≠ 0) (e : F ^ 2 = gramD t X Y) (h1 : 1 + t ≠ 0)
    (h2 : 1 - X ≠ 0) (h3 : 1 + X ≠ 0) :
    ((1 + t + X + Y) / (2 * (1 + t)) * ((Y - t * X) / (1 - X ^ 2))
      + (t + X - Y - 1) / (2 * (1 - X)) * 1 + (t + Y - X - 1) / (2 * (1 - Y)) * 0) / F
      = -F / (2 * (1 + t) * (1 - X ^ 2)) := by
  have h4 : 1 - X ^ 2 ≠ 0 := by
    rw [show 1 - X ^ 2 = (1 - X) * (1 + X) by ring]; exact mul_ne_zero h2 h3
  rw [mul_zero, add_zero, div_eq_div_iff hF (by positivity), neg_mul, ← sq, e]
  unfold gramD
  field_simp
  ring

/-- `(α_j - α_k)'` -/
theorem s_alg {F t X Y : ℝ} (hF : F ≠ 0) (e : F ^ 2 = gramD t X Y) (h1 : 1 + t ≠ 0)
    (h2 : 1 - t ≠ 0) (h3 : 1 - X ^ 2 ≠ 0) :
    (-1 + (t - X * Y) / (1 - Y ^ 2) * 0 + (Y - X * t) / (1 - t ^ 2) * ((Y - t * X) / (1 - X ^ 2))) / F
      - (-0 + (X - Y * t) / (1 - t ^ 2) * ((Y - t * X) / (1 - X ^ 2)) + (t - Y * X) / (1 - X ^ 2) * 1) / F
      = -F / ((1 - t) * (1 - X ^ 2)) := by
  have h4 : 1 - t ^ 2 ≠ 0 := by
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]; exact mul_ne_zero h2 h1
  rw [mul_zero, add_zero, ← sub_div, div_eq_div_iff hF (by positivity), neg_mul, ← sq, e]
  unfold gramD
  field_simp
  ring
end

/-- everything along the motion -/
structure Mv (Y Z X : ℝ) : Prop where
  X0 : 0 < X
  X1 : X ≤ 0.63
  Y0 : 0 < Y
  Y1 : Y ≤ 0.63
  Z0 : 2 * π - 4 * 1.174 ≤ Z
  Z1 : Z < π

namespace Mv
variable {Y Z X : ℝ} (h : Mv Y Z X)
include h

theorem tri : TriDots (tt Y (cos Z) X) X Y ∧ ang (tt Y (cos Z) X) X Y = Z :=
  let r := cosineRule X Y Z (abs_lt.2 ⟨by linarith [h.X0], by linarith [h.X1]⟩)
    (abs_lt.2 ⟨by linarith [h.Y0], by linarith [h.Y1]⟩) (by linarith [h.Z0, pi_gt]) h.Z1
  ⟨r.1, r.2.1⟩

/-- `t < XY` -/
theorem lt_mul : tt Y (cos Z) X < X * Y := by
  have h1 := sin_mul_ge h.X0 h.X1 h.Y0 h.Y1
  have h2 := cos_lo h.Z0 h.Z1.le
  unfold tt; nlinarith

theorem t_hi : tt Y (cos Z) X < 0.39 := dot_lt h.X0 h.X1 h.Y0 h.Y1 (cos_lo h.Z0 h.Z1.le)

theorem slope_pos : 0 < (Y - tt Y (cos Z) X * X) / (1 - X ^ 2) := by
  have h1 := h.lt_mul
  have := h.X0; have := h.X1; have := h.Y0
  apply div_pos _ (by nlinarith)
  have : tt Y (cos Z) X * X ≤ X * Y * X := by gcongr
  have : X * Y * X ≤ 0.63 * Y * 0.63 := by gcongr
  linarith

/-- `(log (h²/(1-h²)))'`; here `h²/(1-h²) = D/M²` -/
theorem height_deriv : HasDerivAt
    (fun X => Real.log (gramD (tt Y (cos Z) X) X Y / gramM2 (tt Y (cos Z) X) X Y))
    ((1 + Y - X - tt Y (cos Z) X) / ((1 - tt Y (cos Z) X) * (1 - X ^ 2))) X := by
  have hT := h.tri.1
  have d := t_deriv (Y := Y) (C := cos Z) hT.lo₂ hT.hi₂
  set t := tt Y (cos Z) X with ht
  set t' := (Y - t * X) / (1 - X ^ 2) with ht'
  have dD := gramDeriv (tt Y (cos Z)) (fun x => x) (fun _ => Y) _ _ _ X d (hasDerivAt_id X)
    (hasDerivAt_const X Y)
  have q1 : 0 < 1 - t := by linarith [hT.hi₁]
  have q2 : 0 < 1 - X := by linarith [hT.hi₂]
  have q3 : 0 < 1 - Y := by linarith [hT.hi₃]
  have q4 : 0 < 1 + X := by linarith [hT.lo₂]
  have q5 : 1 - X ^ 2 ≠ 0 := by
    rw [show 1 - X ^ 2 = (1 - X) * (1 + X) by ring]; positivity
  have hM : 0 < gramM2 t X Y := by unfold gramM2; positivity
  have dM : HasDerivAt (fun X => gramM2 (tt Y (cos Z) X) X Y)
      (2 * ((-t' * (1 - X) + (1 - t) * -1) * (1 - Y))) X :=
    ((((d.const_sub 1).mul ((hasDerivAt_id X).const_sub 1)).mul_const (1 - Y)).const_mul 2)
  have hD := hT.pos
  refine ((dD.div dM hM.ne').log (div_pos hD hM).ne').congr_deriv ?_
  have eD : gramD t X Y = (1 - X ^ 2) * (1 - Y ^ 2) - (t - X * Y) ^ 2 := gramD_eq t X Y
  have key1 : 2 * ((X * Y - t) * t' + (Y * t - X) * 1 + (t * X - Y) * 0) = -(2 * X) / (1 - X ^ 2) * gramD t X Y := by
    rw [ht', eD]; field_simp; ring
  have key2 : 2 * ((-t' * (1 - X) + (1 - t) * -1) * (1 - Y)) =
      -(t' / (1 - t) + 1 / (1 - X)) * gramM2 t X Y := by
    unfold gramM2; field_simp; ring
  simp only [← ht]
  rw [key1, key2]
  have : ∀ a b D M : ℝ, D ≠ 0 → M ≠ 0 → (a * D * M - D * (b * M)) / M ^ 2 / (D / M) = a - b := by
    intro a b D M h1 h2; field_simp
  refine (this _ _ _ _ hD.ne' hM.ne').trans ?_
  rw [ht', show 1 - X ^ 2 = (1 - X) * (1 + X) by ring]
  field_simp
  ring

theorem height_pos : 0 < (1 + Y - X - tt Y (cos Z) X) / ((1 - tt Y (cos Z) X) * (1 - X ^ 2)) := by
  have hT := h.tri.1
  have := h.lt_mul; have := h.X0; have := h.X1; have := h.Y0
  apply div_pos _ (mul_pos (by linarith [hT.hi₁]) (by nlinarith))
  nlinarith

end Mv

/-- `b_i'` -/
theorem sgn_deriv {Y Z X : ℝ} (h : Mv Y Z X) :
    HasDerivAt (fun X => sgnAng (tt Y (cos Z) X) X Y)
      (-√(gramD (tt Y (cos Z) X) X Y) / (2 * (1 + tt Y (cos Z) X) * (1 - X ^ 2))) X := by
  have hT := h.tri.1
  have d := t_deriv (Y := Y) (C := cos Z) hT.lo₂ hT.hi₂
  refine (sgnDeriv (tt Y (cos Z)) (fun x => x) (fun _ => Y) _ _ _ X d (hasDerivAt_id X)
    (hasDerivAt_const X Y) hT).congr_deriv ?_
  exact b_alg (Real.sqrt_pos.2 hT.pos).ne' (Real.sq_sqrt hT.pos.le) (by linarith [hT.lo₁])
    (by linarith [hT.hi₂]) (by linarith [hT.lo₂])

/-- `(α_j - α_k)'` -/
theorem skew_deriv {Y Z X : ℝ} (h : Mv Y Z X) :
    HasDerivAt (fun X => ang X Y (tt Y (cos Z) X) - ang Y (tt Y (cos Z) X) X)
      (-√(gramD (tt Y (cos Z) X) X Y) / ((1 - tt Y (cos Z) X) * (1 - X ^ 2))) X := by
  have hT := h.tri.1
  have d := t_deriv (Y := Y) (C := cos Z) hT.lo₂ hT.hi₂
  have d1 := angDeriv (fun x => x) (fun _ => Y) (tt Y (cos Z)) _ _ _ X (hasDerivAt_id X)
    (hasDerivAt_const X Y) d hT.rot
  have d2 := angDeriv (fun _ => Y) (tt Y (cos Z)) (fun x => x) _ _ _ X
    (hasDerivAt_const X Y) d (hasDerivAt_id X) hT.rot.rot
  refine (d1.sub d2).congr_deriv ?_
  rw [gramD_rot (tt Y (cos Z) X) X Y, gramD_rot X Y (tt Y (cos Z) X),
    gramD_rot (tt Y (cos Z) X) X Y]
  have := hT.lo₂; have := hT.hi₂
  exact s_alg (Real.sqrt_pos.2 hT.pos).ne' (Real.sq_sqrt hT.pos.le) (by linarith [hT.lo₁])
    (by linarith [hT.hi₁]) (by nlinarith)

/-- `1.79 b_i / (3 (1+t)^{2/3}) < .78`, using `b_i ≤ 1.174` for `t ≥ 0` and `b_i ≤ B(0) < .63`
otherwise -/
theorem coef_t {t X Y : ℝ} (h : TriDots t X Y) (hh : HeightGe 0.63 t X Y) (h0 : -0.2063 < t)
    (h1 : t ≤ 0.63) : 1.79 * sgnAng t X Y / (3 * cr (1 + t) ^ 2) < 0.78 := by
  have hb := (abs_le.1 (sgn_le_B h hh)).2
  have c0 : 0 < cr (1 + t) := cr_pos (by linarith)
  rw [div_lt_iff₀ (by positivity)]
  rcases le_total 0 t with ht | ht
  · have := (hb.trans (B_mono (by linarith) h1 (by norm_num))).trans_lt B_63
    have c1 : 1 ≤ cr (1 + t) := le_cr (by linarith) (by linarith)
    nlinarith
  · have := (hb.trans (B_mono (by linarith) ht (by norm_num))).trans_lt B_zero
    have c1 : 0.92 ≤ cr (1 + t) := le_cr (by linarith) (by norm_num; linarith)
    nlinarith

/-- the displayed score `R` of Section 2 -/
theorem score_eq (a b c t X Y : ℝ) : insScoreIn a b c t X Y =
    (1.26 + 0.87 * a + 0.46 * ((b + c) / 2)) * ang t X Y
      - (2.26 + 0.87 * a + 0.46 * (b + c)) * Astar
      + 0.23 * (b - c) * (ang X Y t - ang Y t X) + 1.79 * cr (1 + t) * sgnAng t X Y
      + 0.916 * a + 2.12 * ((b + c) / 2) + 0.78 * (0.5 - t) := by
  unfold insScoreIn insC insD sgnAng cr; ring

/-- the derivative of `R` along the motion is negative -/
theorem score_deriv {b c Y Z X : ℝ} (h : Mv Y Z X) (hd : |0.23 * (b - c)| < 0.06)
    (hh : HeightGe 0.63 (tt Y (cos Z) X) X Y) (h0 : -0.2063 < tt Y (cos Z) X) :
    ∃ r, HasDerivAt (fun X => 0.23 * (b - c) * (ang X Y (tt Y (cos Z) X) - ang Y (tt Y (cos Z) X) X)
      + 1.79 * cr (1 + tt Y (cos Z) X) * sgnAng (tt Y (cos Z) X) X Y
      + 0.78 * (0.5 - tt Y (cos Z) X)) r X ∧ r < 0 := by
  have hT := h.tri.1
  have ht := h.t_hi
  have d := t_deriv (Y := Y) (C := cos Z) hT.lo₂ hT.hi₂
  have hs := h.slope_pos
  have hc := coef_t hT hh h0 (by linarith)
  have dc := cr_hasDeriv (d.const_add 1) (by linarith [hT.lo₁])
  have c0 : 0.922 ≤ cr (1 + tt Y (cos Z) X) := le_cr (by linarith) (by norm_num; linarith)
  have key := (((skew_deriv h).const_mul (0.23 * (b - c))).add ((dc.const_mul 1.79).mul (sgn_deriv h))).add
    ((d.const_sub 0.5).const_mul 0.78)
  refine ⟨_, key, ?_⟩
  set t := tt Y (cos Z) X
  set s := (Y - t * X) / (1 - X ^ 2)
  set β := sgnAng t X Y
  have hF := Real.sqrt_pos.2 hT.pos
  set F := √(gramD t X Y)
  have hX : 0 < 1 - X ^ 2 := by have := hT.lo₂; have := hT.hi₂; nlinarith
  set x := cr (1 + t)
  have a1 : (1.79 * β / (3 * x ^ 2) - 0.78) * s < 0 := mul_neg_of_neg_of_pos (by linarith) hs
  have a2 : 0 < F / (1 - X ^ 2) := div_pos hF hX
  have a3 : -(0.23 * (b - c)) / (1 - t) - 1.79 * x / (2 * (1 + t)) < 0 := by
    have : -(0.23 * (b - c)) ≤ 0.06 := by linarith [(abs_lt.1 hd).1]
    rw [sub_neg, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have a4 := mul_neg_of_neg_of_pos a3 a2
  have : 0.23 * (b - c) * (-F / ((1 - t) * (1 - X ^ 2))) +
      (1.79 * (s / (3 * x ^ 2)) * β + 1.79 * x * (-F / (2 * (1 + t) * (1 - X ^ 2)))) + 0.78 * -s
      = (-(0.23 * (b - c)) / (1 - t) - 1.79 * x / (2 * (1 + t))) * (F / (1 - X ^ 2))
        + (1.79 * β / (3 * x ^ 2) - 0.78) * s := by
    have : 1 - t ≠ 0 := by linarith
    have : 1 + t ≠ 0 := by linarith
    field_simp
    ring
  linarith

theorem height_iff {a b c : ℝ} (h : TriDots a b c) :
    HeightGe 0.63 a b c ↔ 0.3969 / 0.6031 ≤ gramD a b c / gramM2 a b c := by
  have q1 : 0 < 1 - a := by linarith [h.hi₁]
  have q2 : 0 < 1 - b := by linarith [h.hi₂]
  have q3 : 0 < 1 - c := by linarith [h.hi₃]
  have hM : 0 < gramM2 a b c := by unfold gramM2; positivity
  rw [div_le_div_iff₀ (by norm_num) hM]
  unfold HeightGe gramM2
  constructor
  · rintro ⟨-, h2⟩; linarith
  · intro h2; exact ⟨h.pos, by linarith⟩

/-- raise `X` to `X₁` at fixed `Y`, `Z` and lifts -/
theorem move {a b c Y Z X X₁ : ℝ} (h : Mv Y Z X) (hX : X ≤ X₁) (h1 : X₁ ≤ 0.63)
    (hd : |0.23 * (b - c)| < 0.06)
    (hh : HeightGe 0.63 (tt Y (cos Z) X) X Y) (h0 : -0.2063 < tt Y (cos Z) X) :
    HeightGe 0.63 (tt Y (cos Z) X₁) X₁ Y ∧ -0.2063 < tt Y (cos Z) X₁ ∧
    insScoreIn a b c (tt Y (cos Z) X₁) X₁ Y ≤ insScoreIn a b c (tt Y (cos Z) X) X Y := by
  have hs : ∀ s ∈ Icc X X₁, Mv Y Z s := fun s hs =>
    ⟨h.X0.trans_le hs.1, hs.2.trans h1, h.Y0, h.Y1, h.Z0, h.Z1⟩
  have r1 : ∀ s ∈ Icc X X₁, -0.2063 < tt Y (cos Z) s := fun s hs' =>
    h0.trans_le (Ch2B.mono_up' hs'.1 fun x hx => ⟨_, t_deriv
      (hs x ⟨hx.1, hx.2.trans hs'.2⟩).tri.1.lo₂ (hs x ⟨hx.1, hx.2.trans hs'.2⟩).tri.1.hi₂,
      (hs x ⟨hx.1, hx.2.trans hs'.2⟩).slope_pos.le⟩)
  have r2 : ∀ s ∈ Icc X X₁, HeightGe 0.63 (tt Y (cos Z) s) s Y := fun s hs' => by
    have := Ch2B.mono_up' hs'.1 fun x hx => ⟨_, (hs x ⟨hx.1, hx.2.trans hs'.2⟩).height_deriv,
      (hs x ⟨hx.1, hx.2.trans hs'.2⟩).height_pos.le⟩
    have p : ∀ s ∈ Icc X X₁, 0 < gramD (tt Y (cos Z) s) s Y / gramM2 (tt Y (cos Z) s) s Y := by
      intro s hs'
      have hT := (hs s hs').tri.1
      have q1 := hT.hi₁
      have q2 := hT.hi₂
      have q3 := hT.hi₃
      apply div_pos hT.pos
      unfold gramM2
      exact mul_pos two_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    rw [height_iff (hs s hs').tri.1]
    refine ((height_iff h.tri.1).1 hh).trans ?_
    exact (Real.log_le_log_iff (p X ⟨le_rfl, hX⟩) (p s hs')).1 this
  have e : X₁ ∈ Icc X X₁ := ⟨hX, le_rfl⟩
  refine ⟨r2 _ e, r1 _ e, ?_⟩
  have := Ch2B.mono_dn' hX fun x hx => by
    obtain ⟨r, h1, h2⟩ := score_deriv (b := b) (c := c) (hs x hx) hd (r2 x hx) (r1 x hx)
    exact ⟨r, h1, h2.le⟩
  rw [score_eq, score_eq, (hs _ e).tri.2, h.tri.2]
  linarith

theorem tt_of {t X Y : ℝ} (h : TriDots t X Y) : tt Y (cos (ang t X Y)) X = t := by
  unfold tt
  rw [cosAng t X Y h]
  have := h.lo₂; have := h.hi₂; have := h.lo₃; have := h.hi₃
  have := Real.sqrt_pos.2 (by nlinarith : 0 < 1 - X ^ 2)
  have := Real.sqrt_pos.2 (by nlinarith : 0 < 1 - Y ^ 2)
  field_simp; ring

theorem tt_comm (X Y C : ℝ) : tt Y C X = tt X C Y := by unfold tt; ring

theorem heightGe_swap {h a b c : ℝ} (hh : HeightGe h a b c) : HeightGe h a c b := by
  unfold HeightGe at hh ⊢
  rw [gramD_swap a b c, mul_right_comm (1 - a) (1 - c) (1 - b)]; exact hh

/-- both sides raised in turn, with the angle `Z` kept -/
theorem two_moves {a b c t X Y X₁ Y₁ : ℝ} (hT : TriDots t X Y) (hh : HeightGe 0.63 t X Y)
    (h0 : -0.2063 < t) (hX : 0 < X) (hY : 0 < Y) (eX : X ≤ X₁) (eY : Y ≤ Y₁) (uX : X₁ ≤ 0.63)
    (uY : Y₁ ≤ 0.63) (hd : |0.23 * (b - c)| < 0.06) (hZ : 2 * π - 4 * 1.174 ≤ ang t X Y) :
    ∃ t', TriDots t' X₁ Y₁ ∧ HeightGe 0.63 t' X₁ Y₁ ∧
      -0.2063 < t' ∧ t' < 0.39 ∧ ang t' X₁ Y₁ = ang t X Y ∧
      insScoreIn a b c t' X₁ Y₁ ≤ insScoreIn a b c t X Y := by
  have et : tt Y (cos (ang t X Y)) X = t := tt_of hT
  have hZ1 := (angRange t X Y hT).2
  generalize ang t X Y = Z at hZ et hZ1 ⊢
  have m1 : Mv Y Z X := ⟨hX, eX.trans uX, hY, eY.trans uY, hZ, hZ1⟩
  obtain ⟨g1, g2, g3⟩ := move (a := a) (b := b) (c := c) m1 eX uX hd (by rw [et]; exact hh)
    (by rw [et]; exact h0)
  rw [et] at g3
  have m2 : Mv X₁ Z Y := ⟨hY, eY.trans uY, hX.trans_le eX, uX, hZ, hZ1⟩
  have hd' : |0.23 * (c - b)| < 0.06 := by
    rw [show 0.23 * (c - b) = -(0.23 * (b - c)) by ring, abs_neg]; exact hd
  rw [tt_comm X₁ Y (cos Z)] at g1 g2 g3
  obtain ⟨k1, k2, k3⟩ := move (a := a) (b := c) (c := b) m2 eY uY hd' (heightGe_swap g1) g2
  have m3 : Mv X₁ Z Y₁ := ⟨hY.trans_le eY, uY, m2.Y0, uX, hZ, hZ1⟩
  rw [score_swap a b c _ X₁ Y₁, score_swap a b c _ X₁ Y] at k3
  exact ⟨tt X₁ (cos Z) Y₁, m3.tri.1.swap, heightGe_swap k1, k2, m3.t_hi,
    by rw [ang_swap]; exact m3.tri.2, k3.trans g3⟩

/-- **Two contacts at fixed `Z`.** It suffices to consider the two contact sides. -/
theorem two_contacts {a b c t X Y : ℝ} (hf : InsFace a b c t X Y) (hX : 0 < X) (hY : 0 < Y)
    (hZ : 2 * π - 4 * 1.174 ≤ ang t X Y) :
    ∃ t', TriDots t' (Ch2.ct c a) (Ch2.ct a b) ∧ HeightGe 0.63 t' (Ch2.ct c a) (Ch2.ct a b) ∧
      -0.2063 < t' ∧ t' < 0.39 ∧ ang t' (Ch2.ct c a) (Ch2.ct a b) = ang t X Y ∧
      insScoreIn a b c t' (Ch2.ct c a) (Ch2.ct a b) ≤ insScoreIn a b c t X Y := by
  have a0 := hf.a0; have b0 := hf.b0; have c0 := hf.c0; have hsum := hf.sum
  have hT : TriDots t X Y := triDotsOfLe t X Y (abs_le.2 ⟨by linarith [hf.t_lo], by linarith [hf.t_hi]⟩)
    (abs_le.2 ⟨by linarith, by linarith [hf.X_hi]⟩) (abs_le.2 ⟨by linarith, by linarith [hf.Y_hi]⟩)
    hf.height.1
  have eX : X ≤ Ch2.ct c a := by
    unfold Ch2.ct; rw [contact_comm]; exact hf.hX
  have uX : Ch2.ct c a ≤ 0.63 := (contact_le c0 a0).trans (by linarith)
  have uY : Ch2.ct a b ≤ 0.63 := (contact_le a0 b0).trans (by linarith)
  exact two_moves hT hf.height hf.t_lo hX hY eX hf.hY uX uY
    (abs_lt.2 ⟨by linarith, by linarith⟩) hZ

end KeplerHand.Ins
