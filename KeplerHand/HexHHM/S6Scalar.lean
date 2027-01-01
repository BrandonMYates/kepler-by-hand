module

public import KeplerHand.HexHHM.S6Circle

/-! Chapter 8, Section 6, second part ("The last scalar comparison"): the functions `L(Q)` and
`Q(B)`, monotonicity, concavity and the printed table. -/

@[expose] public section

open Real Set
namespace KeplerHand.HexHHM

/-- `L(Q) = 2.92 β(Z) + 4.50 Y(m) + 1.178 T(m) - .589 - 3.90 A`, `Z = π/2 - Q`, `m = Q/2` -/
noncomputable def Lf (Q : ℝ) : ℝ :=
  2.92 * circB 0.63 (π / 2 - Q) + 4.50 * Ys (Q / 2) + 1.178 * circT 0.63 (Q / 2) - 0.589
    - 3.90 * Astar
/-- `L' = -2.92 h/S_Z + 2.25 Y'(m) + 1.178 p sin Q` -/
noncomputable def Ld (Q : ℝ) : ℝ :=
  -2.92 * (0.63 / circS 0.63 (π / 2 - Q)) + 2.25 * Yd (Q / 2) + 1.178 * (1 - 0.63 ^ 2) * sin Q
/-- `Q(B) = arcsin √((1-B)/(4p))` -/
noncomputable def Qb (B : ℝ) : ℝ := arcsin √((1 - B) / (4 * (1 - 0.63 ^ 2)))

theorem circS_compl (Q : ℝ) :
    circS 0.63 (π / 2 - Q) = 0.63 ^ 2 + (1 - 0.63 ^ 2) * cos Q ^ 2 := by
  unfold circS; rw [sin_pi_div_two_sub]

theorem hasDerivAt_circT_half (h Q : ℝ) :
    HasDerivAt (fun Q => circT h (Q / 2)) ((1 - h ^ 2) * sin Q) Q := by
  have hh : HasDerivAt (fun Q : ℝ => Q / 2) (1 / 2) Q := (hasDerivAt_id Q).div_const 2
  have e : (fun Q : ℝ => circT h (Q / 2)) = fun Q => 2 * circS h (Q / 2) - 1 :=
    funext fun y => circT_eq _ _
  have k := (hasDerivAt_circS h (Q / 2)).comp Q hh
  rw [e]
  refine ((k.const_mul 2).sub_const 1).congr_deriv ?_
  rw [show 2 * (Q / 2) = Q by ring]; ring

theorem hasDerivAt_Lf {Q : ℝ} (h0 : 0 < Q) (h1 : Q ≤ 0.70) : HasDerivAt Lf (Ld Q) Q := by
  have hh : HasDerivAt (fun Q : ℝ => Q / 2) (1 / 2) Q := (hasDerivAt_id Q).div_const 2
  have hz : HasDerivAt (fun Q : ℝ => π / 2 - Q) (-1) Q := by
    simpa using (hasDerivAt_id Q).const_sub (π / 2)
  have c : 0 < cos (π / 2 - Q) := by
    rw [cos_pi_div_two_sub]; exact sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])
  have a1 := (hasDerivAt_circB (h := 0.63) (by norm_num) (by norm_num) c).comp Q hz
  have a2 := (hasDerivAt_Ys (x := Q / 2) (by rw [abs_of_pos (by linarith)]; linarith)).comp Q hh
  have a3 := hasDerivAt_circT_half 0.63 Q
  have := (((a1.const_mul 2.92).add (a2.const_mul 4.50)).add (a3.const_mul 1.178)).sub_const 0.589
    |>.sub_const (3.90 * Astar)
  refine this.congr_deriv ?_
  unfold Ld; ring

/-- `L` increases on `[.586, .70]`, by `S_Z > .749` and `Y'(m) > 1.4`. -/
theorem Ld_pos {Q : ℝ} (h0 : 0.586 ≤ Q) (h1 : Q ≤ 0.70) : 0 < Ld Q := by
  have pi3 := pi_gt_three
  have hc : cos 0.70 ≤ cos Q :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
  have hc0 : 0 < cos (0.70:ℝ) := by num_bound
  have hS : 0.749 < circS 0.63 (π / 2 - Q) := by
    have k : (0.749:ℝ) < 0.63 ^ 2 + (1 - 0.63 ^ 2) * cos 0.70 ^ 2 := by num_bound
    have k2 : cos (0.70:ℝ) ^ 2 ≤ cos Q ^ 2 := pow_le_pow_left₀ hc0.le hc 2
    rw [circS_compl]; norm_num at *; linarith
  have h2 : 0.63 / circS 0.63 (π / 2 - Q) ≤ 0.63 / 0.749 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hS.le
  have h3 := Yd_gt (m := Q / 2) (by linarith) (by linarith)
  have h4 : 0 < sin Q := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  unfold Ld
  norm_num at *
  linarith

theorem Lf_mono : MonotoneOn Lf (Icc 0.586 0.70) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := Ld) (convex_Icc _ _)
    (fun Q hQ => (hasDerivAt_Lf (by linarith [hQ.1]) hQ.2).continuousAt.continuousWithinAt)
    (fun Q hQ => ?_) (fun Q hQ => ?_) <;> have hQ := interior_subset hQ
  · exact (hasDerivAt_Lf (by linarith [hQ.1]) hQ.2).hasDerivWithinAt
  · exact (Ld_pos hQ.1 hQ.2).le

/-- `L` is concave on `[.586, .70]`: `-2.92 h p sin 2Q / S_Z² + 1.178 p cos Q < 0`. -/
theorem Lf_concave : ConcaveOn ℝ (Icc 0.586 0.70) Lf := by
  have pi3 := pi_gt_three
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := Ld)
    (f'' := fun Q => -2.92 * (0.63 * ((1 - 0.63 ^ 2) * sin (2 * Q)) / circS 0.63 (π / 2 - Q) ^ 2)
      + 2.25 * (-curvJ (1 / 3) 0.63 (Q / 2) * (1 / 2)) + 1.178 * (1 - 0.63 ^ 2) * cos Q)
    (convex_Icc _ _)
    (fun Q hQ => (hasDerivAt_Lf (by linarith [hQ.1]) hQ.2).continuousAt.continuousWithinAt)
    (fun Q hQ => ?_) (fun Q hQ => ?_) (fun Q hQ => ?_) <;> have hQ := interior_subset hQ
  · exact (hasDerivAt_Lf (by linarith [hQ.1]) hQ.2).hasDerivWithinAt
  · have hh : HasDerivAt (fun Q : ℝ => Q / 2) (1 / 2) Q := (hasDerivAt_id Q).div_const 2
    have hz : HasDerivAt (fun Q : ℝ => π / 2 - Q) (-1) Q := by
      simpa using (hasDerivAt_id Q).const_sub (π / 2)
    have S := circS_pos (h := 0.63) (by norm_num) (by norm_num) (π / 2 - Q)
    have a1 := (hasDerivAt_const Q (0.63:ℝ)).div ((hasDerivAt_circS 0.63 (π / 2 - Q)).comp Q hz) S.ne'
    have a2 := (hasDerivAt_Yd (x := Q / 2)
      (by rw [abs_of_nonneg (by linarith [hQ.1])]; linarith [hQ.2])).comp Q hh
    have := ((a1.const_mul (-2.92)).add (a2.const_mul 2.25)).add
      ((hasDerivAt_sin Q).const_mul (1.178 * (1 - 0.63 ^ 2)))
    refine (this.congr_deriv ?_).hasDerivWithinAt
    rw [show 2 * (π / 2 - Q) = π - 2 * Q by ring, sin_pi_sub]
    simp only [Function.comp]; ring
  · have hJ := curvJ_third_nonneg (h := 0.63) (x := Q / 2) le_rfl (by norm_num)
      (by linarith [hQ.1]) (by linarith [hQ.2])
    have hS := circS_pos (h := 0.63) (by norm_num) (by norm_num) (π / 2 - Q)
    have hs : 0.55 ≤ sin Q := by
      have k : (0.55:ℝ) ≤ sin 0.586 := by num_bound
      exact k.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hQ.2]) hQ.1)
    have hc : 0 < cos Q := cos_pos_of_mem_Ioo ⟨by linarith [hQ.1], by linarith [hQ.2]⟩
    have hS2 : circS 0.63 (π / 2 - Q) ≤ 1 := by
      rw [circS_compl]; have := cos_sq_le_one Q; norm_num; linarith
    have hS3 : circS 0.63 (π / 2 - Q) ^ 2 ≤ 1 := pow_le_one₀ hS.le hS2
    have h5 : 0.63 * ((1 - 0.63 ^ 2) * sin (2 * Q)) ≤
        0.63 * ((1 - 0.63 ^ 2) * sin (2 * Q)) / circS 0.63 (π / 2 - Q) ^ 2 := by
      rw [le_div_iff₀ (by positivity), sin_two_mul]
      have : 0 ≤ 0.63 * ((1 - 0.63 ^ 2) * (2 * sin Q * cos Q)) := by norm_num; positivity
      exact mul_le_of_le_one_right this hS3
    have h6 : 0.55 * cos Q ≤ sin Q * cos Q := mul_le_mul_of_nonneg_right hs hc.le
    rw [sin_two_mul] at h5 ⊢
    norm_num at *
    linarith

/-! ### The function `Q(B)` -/

theorem u_mem {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.26) :
    0.3 ≤ (1 - B) / (4 * (1 - 0.63 ^ 2)) ∧ (1 - B) / (4 * (1 - 0.63 ^ 2)) ≤ 0.42 := by
  constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_le_iff₀ (by norm_num)]; norm_num; linarith

theorem Qb_anti {B B' : ℝ} (h : B ≤ B') : Qb B' ≤ Qb B := by
  unfold Qb
  exact monotone_arcsin (sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by norm_num)))

/-- `Q'(B) = -1/(4p sin 2Q(B))`, in the form `-1/(8p √u √(1-u))` -/
noncomputable def Qd (B : ℝ) : ℝ := -(1 / (8 * (1 - 0.63 ^ 2))) /
  √((1 - B) / (4 * (1 - 0.63 ^ 2)) * (1 - (1 - B) / (4 * (1 - 0.63 ^ 2))))

theorem Qd_eq {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.26) :
    Qd B = -(1 / (4 * (1 - 0.63 ^ 2) * sin (2 * Qb B))) := by
  obtain ⟨u0, u1⟩ := u_mem h0 h1
  unfold Qd Qb
  rw [sin_two_mul, sin_arcsin (by linarith [sqrt_nonneg ((1 - B) / (4 * (1 - 0.63 ^ 2)))])
    (sqrt_le_one.2 (by linarith)), cos_arcsin, sq_sqrt (by linarith), sqrt_mul (by linarith)]
  have a := sqrt_pos.2 (show 0 < (1 - B) / (4 * (1 - 0.63 ^ 2)) by linarith)
  have b := sqrt_pos.2 (show 0 < 1 - (1 - B) / (4 * (1 - 0.63 ^ 2)) by linarith)
  generalize √((1 - B) / (4 * (1 - 0.63 ^ 2))) = r at *
  generalize √(1 - (1 - B) / (4 * (1 - 0.63 ^ 2))) = q at *
  norm_num
  field_simp
  norm_num

theorem hasDerivAt_Qb {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.26) : HasDerivAt Qb (Qd B) B := by
  obtain ⟨u0, u1⟩ := u_mem h0 h1
  have hu : HasDerivAt (fun B : ℝ => (1 - B) / (4 * (1 - 0.63 ^ 2)))
      (-1 / (4 * (1 - 0.63 ^ 2))) B := by
    simpa using ((hasDerivAt_id B).const_sub 1).div_const (4 * (1 - 0.63 ^ 2) : ℝ)
  have a := sqrt_pos.2 (show 0 < (1 - B) / (4 * (1 - 0.63 ^ 2)) by linarith)
  have b := sqrt_pos.2 (show 0 < 1 - (1 - B) / (4 * (1 - 0.63 ^ 2)) by linarith)
  have hlt : √((1 - B) / (4 * (1 - 0.63 ^ 2))) < 1 := by
    rw [sqrt_lt' one_pos]; linarith
  have := (hasDerivAt_arcsin (by linarith) hlt.ne).comp B (hu.sqrt (by linarith))
  refine this.congr_deriv ?_
  unfold Qd
  rw [sq_sqrt (by linarith), sqrt_mul (by linarith)]
  generalize √((1 - B) / (4 * (1 - 0.63 ^ 2))) = r at *
  generalize √(1 - (1 - B) / (4 * (1 - 0.63 ^ 2))) = q at *
  field_simp
  norm_num

/-- `|Q'(B)| < .46` -/
theorem Qd_gt {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.26) : -0.46 < Qd B := by
  obtain ⟨u0, u1⟩ := u_mem h0 h1
  have k : (0.458:ℝ) ≤
      √((1 - B) / (4 * (1 - 0.63 ^ 2)) * (1 - (1 - B) / (4 * (1 - 0.63 ^ 2)))) := by
    refine le_sqrt_of_sq_le ?_
    generalize (1 - B) / (4 * (1 - 0.63 ^ 2)) = u at *
    nlinarith
  unfold Qd
  rw [lt_div_iff₀ (by linarith)]
  norm_num at *; linarith

/-- `Q(0) - Q(B) ≤ .46 B` -/
theorem Qb_slope {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.26) : Qb 0 - Qb B ≤ 0.46 * B := by
  have d : ∀ z ∈ Icc 0 B, HasDerivAt (fun z => Qb z + 0.46 * z) (Qd z + 0.46) z := fun z hz => by
    have := (hasDerivAt_Qb hz.1 (hz.2.trans h1)).add ((hasDerivAt_id z).const_mul 0.46)
    exact this.congr_deriv (by ring)
  have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 B)
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => by
        have hz := interior_subset hz
        linarith [Qd_gt hz.1 (hz.2.trans h1)]) ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only at this; linarith

/-- `Q(B)` is concave, since `Q(B) < π/4`. -/
theorem Qb_concave : ConcaveOn ℝ (Icc 0 0.26) Qb := by
  have d {z : ℝ} (hz : z ∈ Icc (0:ℝ) 0.26) := hasDerivAt_Qb hz.1 hz.2
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun z hz => (d hz).continuousAt.continuousWithinAt)
    (fun z hz => (d (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
  intro z hz w hw hzw
  have hz := interior_subset hz
  have hw := interior_subset hw
  rw [(d hz).deriv, (d hw).deriv]
  obtain ⟨u0, u1⟩ := u_mem hz.1 hz.2
  obtain ⟨v0, v1⟩ := u_mem hw.1 hw.2
  have huv : (1 - w) / (4 * (1 - 0.63 ^ 2)) ≤ (1 - z) / (4 * (1 - 0.63 ^ 2)) :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  unfold Qd
  generalize (1 - w) / (4 * (1 - 0.63 ^ 2)) = v at *
  generalize (1 - z) / (4 * (1 - 0.63 ^ 2)) = u at *
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 (mul_pos (by linarith) (by linarith))) ?_
  exact sqrt_le_sqrt (by nlinarith)

/-! ### The printed table -/

theorem Qb_zero : 0.69949 < Qb 0 ∧ Qb 0 < 0.69951 := by unfold Qb; num_bound
theorem Qb_end : 0.58697 < Qb 0.26 ∧ Qb 0.26 < 0.58699 := by unfold Qb; num_bound
theorem Y_zero : 0.5132 < Ys (Qb 0 / 2) := by unfold Ys Qb circS circB; num_bound
theorem Y_end : 0.4309 < Ys (Qb 0.26 / 2) := by unfold Ys Qb circS circB; num_bound
theorem L_zero : 0.0072 < Lf (Qb 0) := by unfold Lf Ys Qb circT circS circB; num_bound
theorem L_end : -0.1464 < Lf (Qb 0.26) := by unfold Lf Ys Qb circT circS circB; num_bound
/-- the two numbers used for the coefficient of `B` -/
theorem beta_num : 1.0829 < circB 0.63 (π / 2 - 0.70) := by unfold circB; num_bound
theorem Y_num : 0.4302 < Ys 0.293 := by unfold Ys circS circB; num_bound

/-- `L(Q(B)) ≥ .0072 - .591 B`, the chord of the concave composite -/
theorem L_chord {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.26) : 0.0072 - 0.591 * B ≤ Lf (Qb B) := by
  have t0 : 0 ≤ B / 0.26 := by positivity
  have t1 : 0 ≤ 1 - B / 0.26 := by
    have := (div_le_one (by norm_num : (0:ℝ) < 0.26)).2 h1; linarith
  have e : (1 - B / 0.26) * 0 + B / 0.26 * 0.26 = B := by field_simp; ring
  have q := Qb_concave.2 (show (0:ℝ) ∈ Icc 0 0.26 from ⟨le_rfl, by norm_num⟩)
    (show (0.26:ℝ) ∈ Icc 0 0.26 from ⟨by norm_num, le_rfl⟩) t1 t0 (by ring)
  simp only [smul_eq_mul] at q
  rw [e] at q
  have m0 : Qb 0 ∈ Icc (0.586:ℝ) 0.70 := ⟨by linarith [Qb_zero.1], by linarith [Qb_zero.2]⟩
  have m1 : Qb 0.26 ∈ Icc (0.586:ℝ) 0.70 := ⟨by linarith [Qb_end.1], by linarith [Qb_end.2]⟩
  have mB : Qb B ∈ Icc (0.586:ℝ) 0.70 := ⟨m1.1.trans (Qb_anti h1), (Qb_anti h0).trans m0.2⟩
  have l := Lf_concave.2 m0 m1 t1 t0 (by ring)
  have mc := (convex_Icc (0.586:ℝ) 0.70) m0 m1 t1 t0 (by ring)
  simp only [smul_eq_mul] at l mc
  have k := l.trans (Lf_mono mc mB q)
  have k1 := mul_le_mul_of_nonneg_left L_zero.le t1
  have k2 := mul_le_mul_of_nonneg_left L_end.le t0
  have k3 : B / 0.26 = B * (50 / 13) := by ring
  rw [k3] at *
  linarith

/-- The coefficient of `B` exceeds `.649`. -/
theorem coeff_B {Q : ℝ} (h0 : 0.586 ≤ Q) (h1 : Q ≤ 0.70) :
    0.649 < 0.875 - 0.589 / 2 + 0.26 * (circB 0.63 (π / 2 - Q) - Astar) + 0.25 * Ys (Q / 2) := by
  have pi3 := pi_gt_three
  have a : circB 0.63 (π / 2 - 0.70) ≤ circB 0.63 (π / 2 - Q) := by
    unfold circB
    refine arctan_strictMono.monotone (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have b := (Ys_slope (x := 0.293) (y := Q / 2) (by norm_num) (by linarith) (by linarith)).1
  linarith [beta_num, Y_num, Astar_lt]

/-- The coefficient of `a` exceeds `-.014`. -/
theorem coeff_a {Q B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.26) (hQ : Qb B ≤ Q) (hQ' : Q ≤ 0.70) :
    -0.014 < 1 - 0.72 * Astar - 0.589 + 0.9 * Ys (Q / 2) + 0.589 * 1.10 * B := by
  have m := Qb_end.1
  have m1 := Qb_anti h1
  have a := (Ys_slope (x := Qb B / 2) (y := Q / 2) (by linarith) (by linarith) (by linarith)).1
  have b := (Ys_slope (x := Qb B / 2) (y := Qb 0 / 2) (by linarith) (by linarith [Qb_anti h0])
    (by linarith [Qb_zero.2])).2
  linarith [Qb_slope h0 h1, Y_zero, Astar_lt]

end KeplerHand.HexHHM
