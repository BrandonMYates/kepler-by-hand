module

public import KeplerHand.Insertion.Motion
public import KeplerHand.Insertion.DispDefs
public import KeplerHand.Ch2B.Angles
public import KeplerHand.Ch2B.Ref

/-! Chapter 7, Section 2, "A displacement estimate": the ranges.

* `B_half`, `B_deriv`, `B_slope`: `B(.5) < 1.0834` and `B' < .71` (Chapter 2, "Range of the displacement").
* `Two.facts`: `v`, `q_*`, `δ q_* ≥ 0`, the setup of Chapter 2 with one free edge.
* `F0_lo`, `F0_hi`, `F0_ge`: `.578 < F₀ ≤ .70711`, `F₀ ≥ .70 - .55 v`.
* `F_ge`: `F(t) ≥ F₀` on `[v,.39]`, from `2XY - v > .49`.
* `L_lo`, `L_hi`: `-.56 ≤ L ≤ .26 + 1.2 v ≤ .572`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ins

theorem B_half : B 0.5 < 1.0834 := by
  have h5 : cos 1.0834 < 0.46835 := by num_bound
  have h8 : arccos (cos 1.0834) = 1.0834 := arccos_cos (by norm_num) (by linarith [pi_gt])
  have h9 : arccos √(0.3969 / 0.6031 * ((1 - 0.5) / (1 + 0.5))) < arccos (cos 1.0834) := by
   apply arccos_lt_arccos (neg_one_le_cos _)
   · apply h5.trans; apply Real.lt_sqrt_of_sq_lt; norm_num
   · apply Real.sqrt_le_one.2; norm_num
  unfold B
  rw [B_eq]
  exact h9.trans_eq h8

/-- `(B')² = .63² / ((1-x)(1+x)²(1+x-2(.63)²))` -/
theorem B_deriv {x : ℝ} (h0 : 0.5 ≤ x) (h1 : x ≤ 0.686) :
    HasDerivAt B (0.63 / √((1 - x) * (1 + x) ^ 2 * (1 + x - 2 * 0.63 ^ 2))) x := by
  have p1 : 0 < 1 - x := by linarith
  have p2 : 0 < 1 + x := by linarith
  have p3 : 0 < 1 + x - 2 * 0.63 ^ 2 := by norm_num; linarith
  set u := 0.3969 / 0.6031 * ((1 - x) / (1 + x)) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : 1 - u = (1 + x - 2 * 0.63 ^ 2) / (0.6031 * (1 + x)) := by
    rw [hu]; field_simp; ring
  have hu2 : 0 < 1 - u := by rw [hu1]; positivity
  have hs := Real.sqrt_pos.2 hu0
  have hq := Real.sq_sqrt hu0.le
  have d1 : HasDerivAt (fun x : ℝ => 0.3969 / 0.6031 * ((1 - x) / (1 + x)))
      (0.3969 / 0.6031 * (-2 / (1 + x) ^ 2)) x := by
    have := ((((hasDerivAt_id x).const_sub 1).div ((hasDerivAt_id x).const_add 1)
      p2.ne')).const_mul (0.3969 / 0.6031 : ℝ)
    refine this.congr_deriv ?_
    simp only [id]; congr 2; ring
  have d2 := d1.sqrt hu0.ne'
  have e1 : √u ≠ -1 := by linarith
  have e2 : √u ≠ 1 := by
    intro h; rw [h] at hq; linarith
  have d3 := (Real.hasDerivAt_arccos e1 e2).comp x d2
  have hB : B = arccos ∘ fun x : ℝ => √(0.3969 / 0.6031 * ((1 - x) / (1 + x))) := by
    funext y; unfold B; rw [B_eq]; rfl
  rw [hB]
  refine d3.congr_deriv ?_
  have key : √(1 - √u ^ 2) * √u * (1 + x) ^ 2 * 0.6031 =
      0.63 * √((1 - x) * (1 + x) ^ 2 * (1 + x - 2 * 0.63 ^ 2)) := by
    rw [hq]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hu2.le, Real.sq_sqrt hu0.le,
      Real.sq_sqrt (by positivity), hu1, hu]
    field_simp
    ring
  have s1 : 0 < √(1 - √u ^ 2) := by rw [hq]; exact Real.sqrt_pos.2 hu2
  have s2 : 0 < √((1 - x) * (1 + x) ^ 2 * (1 + x - 2 * 0.63 ^ 2)) :=
    Real.sqrt_pos.2 (by positivity)
  rw [← hu]
  rw [show -(1 / √(1 - √u ^ 2)) * (0.3969 / 0.6031 * (-2 / (1 + x) ^ 2) / (2 * √u)) =
    0.3969 / (√(1 - √u ^ 2) * √u * (1 + x) ^ 2 * 0.6031) by field_simp, key]
  field_simp; norm_num

theorem B_slope {x : ℝ} (h0 : 0.5 ≤ x) (h1 : x ≤ 0.686) : B x ≤ 1.0834 + 0.71 * (x - 0.5) := by
  have := Ch2B.mono_dn' (f := fun x => B x - 0.71 * (x - 0.5)) h0 fun y hy => by
    refine ⟨_, (B_deriv hy.1 (hy.2.trans h1)).sub (((hasDerivAt_id y).sub_const 0.5).const_mul 0.71), ?_⟩
    have a0 : 0 ≤ y - 0.5 := by linarith [hy.1]
    have a1 : 0 ≤ 0.686 - y := by linarith [hy.2]
    have : 0.63 / √((1 - y) * (1 + y) ^ 2 * (1 + y - 2 * 0.63 ^ 2)) ≤ 0.71 := by
      have h3 : 0.63 / 0.71 ≤ √((1 - y) * (1 + y) ^ 2 * (1 + y - 2 * 0.63 ^ 2)) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [mul_nonneg a0 a1, mul_nonneg (mul_nonneg a0 a1) a0, mul_nonneg (mul_nonneg a0 a1) (sq_nonneg y)]
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  simp only [sub_self, mul_zero, sub_zero] at this
  linarith [B_half]

namespace Two
variable {a b c t : ℝ} (h : Two a b c t)
include h

theorem lifts : Ch2.Lifts a b c := by
  obtain ⟨a0, b0, c0, s, -, -, -, -⟩ := h
  exact ⟨a0, by linarith, b0, by linarith, c0, by linarith, by linarith⟩

theorem X_bd : 0.5 ≤ Ch2.ct c a ∧ Ch2.ct c a ≤ 0.63 := by
  obtain ⟨a0, a1, b0, b1, c0, c1, -⟩ := h.lifts
  exact ⟨(contactBounds c a c0 c1 a0 a1).2.2.2.2.1,
    (contact_le c0 a0).trans (by linarith [h.sum])⟩
theorem Y_bd : 0.5 ≤ Ch2.ct a b ∧ Ch2.ct a b ≤ 0.63 := by
  obtain ⟨a0, a1, b0, b1, c0, c1, -⟩ := h.lifts
  exact ⟨(contactBounds a b a0 a1 b0 b1).2.2.2.2.1,
    (contact_le a0 b0).trans (by linarith [h.sum])⟩

/-- `v ≤ a+y-2.2ay ≤ .26` -/
theorem v_bd : 0 ≤ Ch2.vv a b c ∧ Ch2.vv a b c ≤ 0.26 := by
  obtain ⟨h1, h2, -⟩ := Ch2B.refBounds a b c h.lifts
  have := h.a0; have := h.b0; have := h.c0; have := h.sum
  refine ⟨by linarith, h2.trans ?_⟩
  unfold Ch2.xx
  nlinarith [mul_nonneg h.a0 (by linarith : 0 ≤ b + c)]

theorem setup : Ch2B.Setup (Ch2.ct c a) (Ch2.ct a b) t := by
  obtain ⟨x0, x1⟩ := h.X_bd
  obtain ⟨y0, y1⟩ := h.Y_bd
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h.tri.lo₁, h.tri.hi₁,
    h.tri.pos⟩

/-- `δ q_* ≥ 0` -/
theorem skew : 0 ≤ 0.23 * (b - c) * Ch2.qst a b c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2⟩ := Ch2B.refBounds a b c h.lifts
  rcases le_total c b with hh | hh
  · exact mul_nonneg (by linarith) (h1 hh).1
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (h2 hh)

/-- `F₀² = (1+v)((1-v)²-d²)/2` -/
theorem F0_sq : F0 a b c ^ 2 =
    (1 + Ch2.vv a b c) * ((1 - Ch2.vv a b c) ^ 2 - (Ch2.ct a b - Ch2.ct c a) ^ 2) / 2 := by
  have := (h.setup.tri (s := Ch2.vv a b c) left_mem_uIcc).pos
  unfold F0
  rw [Real.sq_sqrt this.le]
  unfold gramD Ch2.vv; ring

theorem d_sq : (Ch2.ct a b - Ch2.ct c a) ^ 2 ≤ Ch2.vv a b c ^ 2 ∧
    (Ch2.ct a b - Ch2.ct c a) ^ 2 ≤ 0.0169 := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := Ch2B.refBounds a b c h.lifts
  exact ⟨by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2,
    by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (by norm_num)⟩

theorem F0_lo : 0.578 < F0 a b c := by
  obtain ⟨v0, v1⟩ := h.v_bd
  have e := h.F0_sq
  have d2 := h.d_sq.2
  have : 0 ≤ F0 a b c := Real.sqrt_nonneg _
  by_contra hc; push Not at hc
  have : F0 a b c ^ 2 ≤ 0.578 ^ 2 := pow_le_pow_left₀ this hc 2
  rw [e] at this
  nlinarith [mul_nonneg v0 (sub_nonneg.2 v1), mul_nonneg (mul_nonneg v0 (sub_nonneg.2 v1)) v0]

theorem F0_hi : F0 a b c ≤ 0.70711 := by
  obtain ⟨v0, v1⟩ := h.v_bd
  have e := h.F0_sq
  apply Ch2B.le_of_sq (by norm_num)
  rw [e]
  nlinarith [sq_nonneg (Ch2.ct a b - Ch2.ct c a), mul_nonneg v0 (sub_nonneg.2 v1),
    mul_nonneg v0 v0, mul_nonneg (sq_nonneg (Ch2.ct a b - Ch2.ct c a)) v0]

theorem F0_ge : 0.70 - 0.55 * Ch2.vv a b c ≤ F0 a b c := by
  obtain ⟨v0, v1⟩ := h.v_bd
  refine Ch2B.le_of_sq (b := F0 a b c) (Real.sqrt_nonneg _) ?_
  rw [h.F0_sq]
  obtain ⟨d1, d2⟩ := h.d_sq
  rcases le_total (Ch2.vv a b c) 0.13 with hv | hv <;>
    nlinarith [mul_nonneg v0 (sub_nonneg.2 v1), mul_nonneg v0 (sub_nonneg.2 d1),
      mul_nonneg v0 (sub_nonneg.2 d2), mul_nonneg v0 (sub_nonneg.2 hv)]

/-- `F(t) ≥ F₀` for `v ≤ t ≤ .39`, as `2XY - v > .49` -/
theorem F_ge (ht : Ch2.vv a b c ≤ t) : F0 a b c ≤ √(gramD t (Ch2.ct c a) (Ch2.ct a b)) := by
  apply Real.sqrt_le_sqrt
  obtain ⟨v0, v1⟩ := h.v_bd
  have h1 : 0.49 < 2 * (Ch2.ct c a * Ch2.ct a b) - Ch2.vv a b c := by
    have d2 := h.d_sq.2
    have : 2 * (Ch2.ct c a * Ch2.ct a b) - Ch2.vv a b c =
      (1 + Ch2.vv a b c ^ 2 - (Ch2.ct a b - Ch2.ct c a) ^ 2) / 2 := by unfold Ch2.vv; ring
    rw [this]; nlinarith [sq_nonneg (Ch2.vv a b c)]
  have := mul_nonneg (sub_nonneg.2 ht) (by linarith [h.t_hi] :
    0 ≤ 2 * (Ch2.ct c a * Ch2.ct a b) - Ch2.vv a b c - t)
  unfold gramD; nlinarith

theorem L_lo : -0.56 ≤ Ldis a b c t := by
  obtain ⟨v0, v1⟩ := h.v_bd
  have hf := h.F0_ge
  have hS := h.setup
  rcases le_total (Ch2.vv a b c) t with ht | ht
  · have h1 := hS.chord.1 ht
    have h2 := h.F_ge ht
    have h3 : 2 * (t - Ch2.vv a b c) / (F0 a b c + √(gramD t (Ch2.ct c a) (Ch2.ct a b))) ≤ 0.56 := by
      rw [div_le_iff₀ (by linarith)]
      linarith [h.t_hi]
    have h4 := h1.trans h3
    unfold Ldis; unfold Ch2.vv at *; linarith
  · have := angAntitone t (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b) ht
    unfold Ldis; linarith

/-- (14) -/
theorem L_hi : Ldis a b c t ≤ 0.26 + 1.2 * Ch2.vv a b c := by
  obtain ⟨v0, v1⟩ := h.v_bd
  obtain ⟨x0, x1⟩ := h.X_bd
  obtain ⟨y0, y1⟩ := h.Y_bd
  obtain ⟨r1, -, -, -, -, -, r7, r8, r9, -, -⟩ := Ch2B.refBounds a b c h.lifts
  have hh := h.height
  have T := h.tri
  have hh2 : HeightGe 0.63 (Ch2.ct c a) (Ch2.ct a b) t := heightGe_rot hh
  have hh3 : HeightGe 0.63 (Ch2.ct a b) t (Ch2.ct c a) := heightGe_rot hh2
  have b1 := (abs_le.1 (sgn_le_B T.rot hh2)).2.trans (B_slope x0 (by linarith))
  have b2 := (abs_le.1 (sgn_le_B T.rot.rot hh3)).2.trans (B_slope y0 (by linarith))
  have b3 := ang_eq_sgn t (Ch2.ct c a) (Ch2.ct a b)
  have hq := r7.trans r8
  obtain ⟨-, -, z0, -⟩ := Ch2B.refAngles sgnArctan T.lo₂ T.hi₂ T.lo₃ T.hi₃ v0
    (by unfold Ch2.vv at v1; linarith) hq
  have q1 : Ch2.qst a b c ^ 2 ≤ (1.15 * Ch2.vv a b c) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (r7.trans (r9.trans (by linarith))) 2
  have e : (Ch2.ct a b - Ch2.ct c a) / (1 - (Ch2.ct c a + Ch2.ct a b - 1)) = Ch2.qst a b c := rfl
  have e2 : Ch2.ct c a + Ch2.ct a b - 1 = Ch2.vv a b c := rfl
  have e3 : Ch2.ct c a = 1 + Ch2.vv a b c - Ch2.ct a b := by unfold Ch2.vv; ring
  rw [e, e2] at z0
  have s1 : √2 * Ch2.vv a b c ≤ 1.41422 * Ch2.vv a b c :=
    mul_le_mul_of_nonneg_right (by linarith [sqrt_two_lt]) v0
  have : Ch2.vv a b c ^ 3 ≤ 0.26 * Ch2.vv a b c ^ 2 := by nlinarith [sq_nonneg (Ch2.vv a b c)]
  unfold Ldis
  nlinarith [Astar_lt, pi_gt, sq_nonneg (Ch2.vv a b c), mul_nonneg v0 (sub_nonneg.2 v1)]

theorem L_hi' : 0.26 + 1.2 * Ch2.vv a b c ≤ 0.572 := by linarith [h.v_bd.2]

end Two
end KeplerHand.Ins
