module

public import KeplerHand.Ch17.Coef2

/-! Chapter 17, Section 2 of `PureLift.tex`: the power series of `Z` and of the angles on the ray
`B` in `v = .26 x`. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set

variable {l v : ℝ}

noncomputable def tb (l v : ℝ) : ℝ := 11 / 27 - l * (1 - v)
noncomputable def xb (v : ℝ) : ℝ := 1 / 2 + v / 2
/-- `D/Q₀` -/
noncomputable def Wf (l v : ℝ) : ℝ := 1 - dd l * v - jj l * v ^ 2 + kk l * v ^ 3
noncomputable def Db (l v : ℝ) : ℝ := gramD (tb l v) (xb v) (xb v)
noncomputable def Zb (l v : ℝ) : ℝ := (√(Db l v))⁻¹
noncomputable def Pf (l v : ℝ) : ℝ := (16 / 27) / (1 - v) + l - (16 / 27 + 4 * l) / (3 + v)
noncomputable def Lf (l v : ℝ) : ℝ := (16 / 27 + 4 * l) / (3 + v)
  + (38 / 27 - 2 * l) / (2 * (m0 l + l * v)) - (1 + l) / 2

/-- the factorization of `D` -/
theorem Db_fac (l v : ℝ) : Db l v = (p0 l - l * v) * (q0 l - (1 - l) * v - v ^ 2 / 2) := by
  unfold Db gramD tb xb q0 p0; ring
theorem Db_eq (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (v : ℝ) : Db l v = Q0 l * Wf l v := by
  rw [Db_fac]; unfold Wf dd jj kk
  have hp := (p0_pos h0).ne'; have hq := (q0_pos h1).ne'
  have e : q0 l = 3 / 2 - p0 l := rfl
  unfold Q0; field_simp
  rw [e]; ring

theorem Wf_pos (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) : 0 < Wf l v := by
  have hd := dd_lt h0 h1; have hj := jj_lt h0 h1; have hj0 := jj_pos h0 h1
  have hk := kk_lt h0 h1; have hk0 := kk_nonneg h0 h1
  have hd0 : 0 < dd l := by have := hh_gt h0 h1; unfold hh at this; linarith
  have a0 := abs_nonneg v
  have a2 : |v| ^ 2 ≤ (3 / 10) ^ 2 := pow_le_pow_left₀ a0 hv.le 2
  have a3 : |v| ^ 3 ≤ (3 / 10) ^ 3 := pow_le_pow_left₀ a0 hv.le 3
  have b1 : dd l * v ≤ 181 / 100 * (3 / 10) :=
    (mul_le_mul_of_nonneg_left (le_abs_self v) hd0.le).trans (mul_le_mul hd.le hv.le a0 (by norm_num))
  have b2 : jj l * v ^ 2 ≤ 163 / 100 * (3 / 10) ^ 2 := by
    rw [← sq_abs]; exact mul_le_mul hj.le a2 (by positivity) (by norm_num)
  have b3 : -(83 / 100 * (3 / 10) ^ 3) ≤ kk l * v ^ 3 := by
    have : |kk l * v ^ 3| ≤ 83 / 100 * (3 / 10) ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_nonneg hk0]; exact mul_le_mul hk.le a3 (by positivity) (by norm_num)
    exact (abs_le.1 this).1
  unfold Wf; norm_num at b1 b2 b3; linarith
theorem Db_pos (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) : 0 < Db l v := by
  rw [Db_eq h0 h1]; exact mul_pos (Q0_pos h0 h1) (Wf_pos h0 h1 hv)

theorem conv_zz (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : Conv (zz l) (3 / 10) :=
  conv_of_geom (by norm_num) (by norm_num) (zz_le h0 h1)

/-- the recurrence is the differential equation `W φ' = φ (d/2 + j v - 3k v²/2)` -/
theorem zz_ode (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    Wf l v * ser (dco (zz l)) v = (dd l / 2 + jj l * v - 3 / 2 * kk l * v ^ 2) * ser (zz l) v := by
  have c := conv_zz h0 h1
  have k := c.d
  have L := ser_add ((k.add (k.sh.smul (-dd l))).add (k.sh.sh.smul (-jj l))) (k.sh.sh.sh.smul (kk l)) hv
  rw [ser_add (k.add (k.sh.smul (-dd l))) (k.sh.sh.smul (-jj l)) hv, ser_add k (k.sh.smul (-dd l)) hv,
    ser_smul, ser_smul, ser_smul, ser_sh k.sh.sh hv, ser_sh k.sh hv, ser_sh k hv] at L
  have R := ser_add ((c.smul (dd l / 2)).add (c.sh.smul (jj l))) (c.sh.sh.smul (-(3 / 2 * kk l))) hv
  rw [ser_add (c.smul (dd l / 2)) (c.sh.smul (jj l)) hv,
    ser_smul, ser_smul, ser_smul, ser_sh c.sh hv, ser_sh c hv] at R
  have e : (fun n => dco (zz l) n + -dd l * sh (dco (zz l)) n + -jj l * sh (sh (dco (zz l))) n
      + kk l * sh (sh (sh (dco (zz l)))) n) =
      fun n => dd l / 2 * zz l n + jj l * sh (zz l) n + -(3 / 2 * kk l) * sh (sh (zz l)) n := by
    funext n
    rcases n with _ | _ | _ | n
    · simp only [sh, dco]; rw [zz1, zz0]; unfold hh; push_cast; ring
    · simp only [sh, dco]; norm_num; rw [zz2, zz1, zz0]; unfold hh; ring
    · simp only [sh, dco]; norm_num; rw [zz3, zz2, zz1, zz0]; unfold hh; ring
    · simp only [sh, dco]
      have := zz_succ l (n + 1)
      rw [show n + 1 + 3 = n + 1 + 1 + 1 + 1 from rfl, show n + 1 + 2 = n + 1 + 1 + 1 from rfl] at this
      rw [this]
      have n1 : (n : ℝ) + 1 + 3 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  rw [e, R] at L
  unfold Wf; linear_combination -L

theorem Wf_d (l v : ℝ) : HasDerivAt (Wf l) (-dd l - 2 * jj l * v + 3 * kk l * v ^ 2) v := by
  have := p4_deriv 1 (-dd l) (-jj l) (kk l) 0 v
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · simp only [p4]; ring
  · simp only [p4, Wf]; ring

/-- `√Q₀ Z = ∑ z_n vⁿ` -/
theorem zz_ser (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    ser (zz l) v = √(Q0 l) * Zb l v := by
  have c := conv_zz h0 h1
  have key : ser (zz l) v * √(Wf l v) = 1 := by
    refine eq_of_deriv (r := 3 / 10) (f := fun v => ser (zz l) v * √(Wf l v)) (g := fun _ => 1)
      (f' := fun _ => 0) (fun v hv => ?_) (fun v _ => hasDerivAt_const v 1) ?_ hv
    · have W := Wf_pos h0 h1 hv
      have s := sqrt_pos.2 W
      refine ((c.hasDerivAt hv).mul ((Wf_d l v).sqrt W.ne')).congr_deriv ?_
      have o := zz_ode h0 h1 hv
      have e := sq_sqrt W.le
      generalize √(Wf l v) = S at *
      field_simp
      rw [e]; linear_combination 2 * o
    · simp [ser_zero, zz0, Wf]
  have s := sqrt_pos.2 (Wf_pos h0 h1 hv)
  have q := sqrt_pos.2 (Q0_pos h0 h1)
  unfold Zb; rw [Db_eq h0 h1, sqrt_mul (Q0_pos h0 h1).le, eq_div_of_mul_eq s.ne' key]
  field_simp

/-! ### `P` and `L` -/

theorem conv_Pc (l : ℝ) : Conv (Pc l) (3 / 10) ∧
    ∀ v, |v| < 3 / 10 → ser (Pc l) v = Pf l v := by
  have g1 := (conv_geom (u := 1) (r := 3 / 10) (by norm_num)).smul (16 / 27)
  have g2 := (conv_one (3 / 10)).smul l
  have a3 : |(-(1 / 3) : ℝ)| * (3 / 10) ≤ 1 := by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num
  have g3 := (conv_geom (u := -(1 / 3)) (r := 3 / 10) a3).smul (-((16 / 27 + 4 * l) / 3))
  have e : Pc l = fun n => 16 / 27 * (1 : ℝ) ^ n + l * (if n = 0 then 1 else 0)
      + -((16 / 27 + 4 * l) / 3) * (-(1 / 3)) ^ n := by
    funext n
    rcases n with _ | n
    · simp [Pc]; ring
    · rw [Pc_eq, neg_pow (1 / 3 : ℝ), one_div, inv_pow]; simp; field_simp; ring
  rw [e]
  refine ⟨(g1.add g2).add g3, fun v hv => ?_⟩
  rw [ser_add (g1.add g2) g3 hv, ser_add g1 g2 hv, ser_smul, ser_smul, ser_smul, ser_one,
    ser_geom (by norm_num) hv, ser_geom a3 hv]
  have := abs_lt.1 hv
  have n1 : 1 - v ≠ 0 := by linarith
  have n2 : 3 + v ≠ 0 := by linarith
  have n3 : 1 - -(1 / 3) * v ≠ 0 := by intro h; apply n2; linarith
  have e3 : (1 - -(1 / 3) * v)⁻¹ = 3 / (3 + v) := by
    rw [inv_eq_one_div, div_eq_div_iff n3 n2]; ring
  rw [e3, one_mul]
  unfold Pf; field_simp; ring

theorem conv_ff (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : Conv (ff l) (3 / 10) :=
  (conv_Pc l).1.mul (conv_zz h0 h1)
theorem ff_ser (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    ser (ff l) v = √(Q0 l) * (Zb l v * Pf l v) := by
  unfold ff
  rw [ser_mul (conv_Pc l).1 (conv_zz h0 h1) hv, zz_ser h0 h1 hv, (conv_Pc l).2 v hv]; ring

theorem gg_ser (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    Conv (gg l u) (3 / 10) ∧ ∀ v, |v| < 3 / 10 →
      ser (gg l u) v = √(Q0 l) * Zb l v / (1 + u * v) := by
  have a : |-u| * (3 / 10) ≤ 1 := by rw [abs_neg, abs_of_nonneg u0]; linarith
  refine ⟨(conv_geom a).mul (conv_zz h0 h1), fun v hv => ?_⟩
  unfold gg
  rw [ser_mul (conv_geom a) (conv_zz h0 h1) hv, ser_geom a hv, zz_ser h0 h1 hv]
  rw [show 1 - -u * v = 1 + u * v by ring, div_eq_inv_mul]

theorem GG_ser (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : Conv (GG l) (3 / 10) ∧ ∀ v, |v| < 3 / 10 →
      ser (GG l) v = √(Q0 l) * (Zb l v * (Pf l v / 2 + Lf l v)) := by
  obtain ⟨a1, a2⟩ := gg_ser h0 h1 (u := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := gg_ser h0 h1 (lm_lt h0 h1).1 (lm_lt h0 h1).2
  have c1 := (conv_ff h0 h1).smul (1 / 2)
  have c2 := a1.smul ((16 / 27 + 4 * l) / 3)
  have c3 := b1.smul ((38 / 27 - 2 * l) / (2 * m0 l))
  have c4 := (conv_zz h0 h1).smul (-((1 + l) / 2))
  have e : GG l = fun n => 1 / 2 * ff l n + (16 / 27 + 4 * l) / 3 * gg l (1 / 3) n
      + (38 / 27 - 2 * l) / (2 * m0 l) * gg l (l / m0 l) n + -((1 + l) / 2) * zz l n := by
    funext n; unfold GG LL; ring
  rw [e]
  refine ⟨((c1.add c2).add c3).add c4, fun v hv => ?_⟩
  rw [ser_add ((c1.add c2).add c3) c4 hv, ser_add (c1.add c2) c3 hv, ser_add c1 c2 hv,
    ser_smul, ser_smul, ser_smul, ser_smul, ff_ser h0 h1 hv, a2 v hv, b2 v hv, zz_ser h0 h1 hv]
  have := abs_lt.1 hv
  have m := m0_pos h1
  have n2 : 3 + v ≠ 0 := by linarith
  have n3 : 1 + 1 / 3 * v ≠ 0 := by intro h; apply n2; linarith
  have n4 : m0 l + l * v ≠ 0 := by
    have : 0 < m0 l + l * v := by unfold m0; nlinarith
    exact this.ne'
  have n5 : 1 + l / m0 l * v ≠ 0 := by
    intro h; apply n4; field_simp at h; linarith
  have e1 : (16 / 27 + 4 * l) / (3 + v) = (16 / 27 + 4 * l) / 3 / (1 + 1 / 3 * v) := by field_simp
  have e2 : (38 / 27 - 2 * l) / (2 * (m0 l + l * v)) = (38 / 27 - 2 * l) / (2 * m0 l) / (1 + l / m0 l * v) := by
    field_simp
  unfold Lf; rw [e1, e2]; ring

/-! ### The angles -/

theorem b_dots (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) : TriDots (tb l v) (xb v) (xb v) := by
  have := abs_lt.1 hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Db_pos h0 h1 hv⟩
  all_goals first | unfold tb; nlinarith | unfold xb; linarith
theorem tb_d (l v : ℝ) : HasDerivAt (tb l) l v := by
  refine HasDerivAt.congr_deriv (f := tb l)
    ((((hasDerivAt_id v).const_sub 1).const_mul l).const_sub (11 / 27)) ?_
  ring
theorem xb_d (v : ℝ) : HasDerivAt xb (1 / 2) v := by
  refine HasDerivAt.congr_deriv (f := xb) (((hasDerivAt_id v).div_const 2).const_add (1 / 2)) ?_
  ring

theorem b_ne (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    1 - v ≠ 0 ∧ 3 + v ≠ 0 ∧ m0 l + l * v ≠ 0 ∧ 1 - tb l v ≠ 0 := by
  have := abs_lt.1 hv
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have : 0 < m0 l + l * v := by unfold m0; nlinarith
    exact this.ne'
  · have := (b_dots h0 h1 hv).hi₁; linarith

/-- `α₁' = Z P` -/
theorem b1_dv (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    HasDerivAt (fun v => ang (tb l v) (xb v) (xb v)) (Zb l v * Pf l v) v := by
  obtain ⟨n1, n2, n3, n4⟩ := b_ne h0 h1 hv
  refine (hasDerivAt_ang (tb_d l v) (xb_d v) (xb_d v) (b_dots h0 h1 hv)).congr_deriv ?_
  rw [div_eq_inv_mul]; unfold Zb Db; congr 1
  have e : 1 - xb v ^ 2 = (1 - v) * (3 + v) / 4 := by unfold xb; ring
  rw [e]; unfold Pf tb xb; field_simp; ring
/-- `-α₂' = -α₃' = Z (P/2 + L)` -/
theorem b2_dv (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    HasDerivAt (fun v => ang (xb v) (xb v) (tb l v)) (-(Zb l v * (Pf l v / 2 + Lf l v))) v := by
  obtain ⟨n1, n2, n3, n4⟩ := b_ne h0 h1 hv
  refine (hasDerivAt_ang (xb_d v) (xb_d v) (tb_d l v) (b_dots h0 h1 hv).rot).congr_deriv ?_
  rw [gramD_rot, div_eq_inv_mul, ← mul_neg]; unfold Zb Db; congr 1
  have e : 1 - xb v ^ 2 = (1 - v) * (3 + v) / 4 := by unfold xb; ring
  have e2 : 1 - tb l v ^ 2 = (1 - tb l v) * (m0 l + l * v) := by unfold tb m0; ring
  have e3 : xb v - xb v * tb l v = xb v * (1 - tb l v) := by ring
  have e4 : xb v * (1 - tb l v) / ((1 - tb l v) * (m0 l + l * v)) = xb v / (m0 l + l * v) := by
    rw [mul_comm (xb v), mul_div_mul_left _ _ n4]
  rw [e, e2, e3, e4]
  have e5 : tb l v = m0 l + l * v - 1 := by unfold tb m0; ring
  have e6 : l = (38 / 27 - (m0 l + l * v)) / (1 - v) := by
    rw [eq_div_iff n1]; unfold m0; ring
  unfold Pf Lf; rw [e5]
  generalize m0 l + l * v = M at *
  clear e e2 e3 e4 e5 n4 hv h0 h1
  subst e6; unfold xb; field_simp; ring

/-! ### The power series of the angles -/

/-- coefficients of an angle with derivative coefficients `f/√Q₀` and constant term `a` -/
noncomputable def aco (l a : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => f n / (√(Q0 l) * (n + 1))
theorem aco_d (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (a : ℝ) (f : ℕ → ℝ) :
    dco (aco l a f) = fun n => (√(Q0 l))⁻¹ * f n := by
  have q := (sqrt_pos.2 (Q0_pos h0 h1)).ne'
  funext n
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold dco aco; field_simp

/-- power series of `α₁` -/
theorem al1_ser (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    Conv (aco l (ang (tb l 0) (xb 0) (xb 0)) (ff l)) (3 / 10) ∧ ∀ v, |v| < 3 / 10 →
      ang (tb l v) (xb v) (xb v) = ser (aco l (ang (tb l 0) (xb 0) (xb 0)) (ff l)) v := by
  have c : Conv (aco l (ang (tb l 0) (xb 0) (xb 0)) (ff l)) (3 / 10) :=
    conv_of_d (by rw [aco_d h0 h1]; exact (conv_ff h0 h1).smul _)
  refine ⟨c, fun v hv => eq_of_deriv (r := 3 / 10) (f := fun v => ang (tb l v) (xb v) (xb v))
    (fun v hv => b1_dv h0 h1 hv) (fun v hv => ?_) (by simp only [ser_zero]; rfl) hv⟩
  refine (c.hasDerivAt hv).congr_deriv ?_
  have q := (sqrt_pos.2 (Q0_pos h0 h1)).ne'
  rw [aco_d h0 h1, ser_smul, ff_ser h0 h1 hv]; field_simp
/-- power series of `α₂ = α₃` -/
theorem al2_ser (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    Conv (aco l (ang (xb 0) (xb 0) (tb l 0)) (fun n => -GG l n)) (3 / 10) ∧ ∀ v, |v| < 3 / 10 →
      ang (xb v) (xb v) (tb l v) =
        ser (aco l (ang (xb 0) (xb 0) (tb l 0)) (fun n => -GG l n)) v := by
  have e : (fun n => (√(Q0 l))⁻¹ * -GG l n) = fun n => -(√(Q0 l))⁻¹ * GG l n := by
    funext n; ring
  have c : Conv (aco l (ang (xb 0) (xb 0) (tb l 0)) (fun n => -GG l n)) (3 / 10) :=
    conv_of_d (by rw [aco_d h0 h1, e]; exact (GG_ser h0 h1).1.smul _)
  refine ⟨c, fun v hv => eq_of_deriv (r := 3 / 10) (f := fun v => ang (xb v) (xb v) (tb l v))
    (fun v hv => b2_dv h0 h1 hv) (fun v hv => ?_) (by simp only [ser_zero]; rfl) hv⟩
  refine (c.hasDerivAt hv).congr_deriv ?_
  have q := (sqrt_pos.2 (Q0_pos h0 h1)).ne'
  rw [aco_d h0 h1, e, ser_smul, (GG_ser h0 h1).2 v hv]; field_simp

end KeplerHand.Ch17
