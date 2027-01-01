module

public import KeplerHand.Ch17.RayB

/-! Chapter 17, Section 2 of `PureLift.tex`: from degree two on, the coefficients of `α₁` are at
most those at `λ = .6`, since `∂α₁/∂λ = (1-v) Z`. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set MeasureTheory

variable {l v : ℝ}

theorem cont_p0 : Continuous p0 := by unfold p0; fun_prop
theorem cont_q0 : Continuous q0 := by unfold q0 p0; fun_prop
theorem cont_Q0 : Continuous Q0 := cont_p0.mul cont_q0

theorem cont_dd : ContinuousOn dd (Icc 0 (3 / 5)) := by
  unfold dd
  have a : ContinuousOn (fun l : ℝ => (1 - l) / q0 l) (Icc 0 (3 / 5)) :=
    (continuousOn_const.sub continuousOn_id).div cont_q0.continuousOn
      fun x (hx : x ∈ Icc (0 : ℝ) (3 / 5)) => (q0_pos hx.2).ne'
  have b : ContinuousOn (fun l : ℝ => l / p0 l) (Icc 0 (3 / 5)) :=
    continuousOn_id.div cont_p0.continuousOn
      fun x (hx : x ∈ Icc (0 : ℝ) (3 / 5)) => (p0_pos hx.1).ne'
  exact a.add b
theorem cont_jj : ContinuousOn jj (Icc 0 (3 / 5)) := by
  unfold jj
  have n : Continuous fun l => p0 l / 2 - l * (1 - l) := by have := cont_p0; fun_prop
  exact n.continuousOn.div cont_Q0.continuousOn fun x hx => (Q0_pos hx.1 hx.2).ne'
theorem cont_kk : ContinuousOn kk (Icc 0 (3 / 5)) := by
  unfold kk
  exact continuousOn_id.div (cont_Q0.continuousOn.const_smul (2 : ℝ))
    fun x hx => mul_ne_zero two_ne_zero (Q0_pos hx.1 hx.2).ne'
theorem cont_zz (n : ℕ) : ContinuousOn (fun l => zz l n) (Icc 0 (3 / 5)) := by
  have d := cont_dd; have j := cont_jj; have k := cont_kk
  have key : ∀ n, ContinuousOn (fun l => zz l n) (Icc 0 (3 / 5)) ∧
      ContinuousOn (fun l => zz l (n + 1)) (Icc 0 (3 / 5)) ∧
      ContinuousOn (fun l => zz l (n + 2)) (Icc 0 (3 / 5)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [zz0]; exact continuousOn_const
      · simp only [zero_add, zz1, hh]; exact d.div_const 2
      · simp only [zero_add, zz2, hh]
        exact ((continuousOn_const.mul ((d.div_const 2).pow 2)).div_const 2).add (j.div_const 2)
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      simp only [show n + 1 + 2 = n + 3 from rfl, zz_succ]
      exact (((continuousOn_const.mul d).mul ih.2.2).add
        ((continuousOn_const.mul j).mul ih.2.1)).sub ((continuousOn_const.mul k).mul ih.1)
  exact (key n).1

/-- coefficients of `(1-v) Z` -/
noncomputable def bb (l : ℝ) (n : ℕ) : ℝ := (√(Q0 l))⁻¹ * (zz l n + -1 * sh (zz l) n)

theorem cont_bb (n : ℕ) : ContinuousOn (fun l => bb l n) (Icc 0 (3 / 5)) := by
  unfold bb
  have i : ContinuousOn (fun l => (√(Q0 l))⁻¹) (Icc 0 (3 / 5)) := cont_Q0.sqrt.continuousOn.inv₀
    fun x (hx : x ∈ Icc (0 : ℝ) (3 / 5)) => (sqrt_pos.2 (Q0_pos hx.1 hx.2)).ne'
  refine i.mul ((cont_zz n).add (continuousOn_const.mul ?_))
  rcases n with _ | n
  · exact continuousOn_const
  · exact cont_zz n
/-- they are nonnegative from degree two on, by (2) -/
theorem bb_nonneg (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ bb l n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have a := zz_ratio h0 h1 (n := m + 2) hn
  rw [show m + 2 - 1 = m + 1 from rfl] at a
  have p := zz_pos h0 h1 (m + 1)
  have : 0 ≤ zz l (m + 2) + -1 * sh (zz l) (m + 2) := by
    simp only [sh]; nlinarith [R_gt h0]
  exact mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) this
theorem Q0_ge (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : 1 / 4 ≤ Q0 l := by
  unfold Q0 q0 p0; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
theorem bb_le (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (n : ℕ) : |bb l n| ≤ 4 * (10 / 3 : ℝ) ^ n := by
  have q : (√(Q0 l))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sqrt_pos.2 (Q0_pos h0 h1)) (by norm_num)]
    exact le_sqrt_of_sq_le (by linarith [Q0_ge h0 h1])
  have a := zz_le h0 h1 n
  have b : |sh (zz l) n| ≤ (10 / 3 : ℝ) ^ n := by
    rcases n with _ | n
    · simp [sh]
    · have := zz_le h0 h1 n
      have p : (0 : ℝ) < (10 / 3) ^ n := by positivity
      simp only [sh]; rw [pow_succ]; linarith
  unfold bb
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (sqrt_nonneg _))]
  have c : |zz l n + -1 * sh (zz l) n| ≤ 2 * (10 / 3 : ℝ) ^ n := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; norm_num at *; linarith
  calc _ ≤ 2 * (2 * (10 / 3 : ℝ) ^ n) := mul_le_mul q c (abs_nonneg _) (by norm_num)
    _ = _ := by ring
theorem bb_ser (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    HasSum (fun n => bb l n * v ^ n) ((1 - v) * Zb l v) := by
  have c := conv_zz h0 h1
  have k := (c.add (c.sh.smul (-1))).smul (√(Q0 l))⁻¹
  have := k.sum hv
  rw [ser_smul, ser_add c (c.sh.smul (-1)) hv, ser_smul, ser_sh c hv, zz_ser h0 h1 hv] at this
  have q := (sqrt_pos.2 (Q0_pos h0 h1)).ne'
  have e : (√(Q0 l))⁻¹ * (√(Q0 l) * Zb l v + -1 * (v * (√(Q0 l) * Zb l v))) = (1 - v) * Zb l v := by
    field_simp; ring
  rw [e] at this
  exact this

/-- `∂α₁/∂λ = (1-v) Z` -/
theorem b1_dl (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    HasDerivAt (fun l => ang (tb l v) (xb v) (xb v)) ((1 - v) * Zb l v) l := by
  have t : HasDerivAt (fun l => tb l v) (-(1 - v)) l := by
    refine HasDerivAt.congr_deriv (f := fun l => tb l v)
      (((hasDerivAt_id l).mul_const (1 - v)).const_sub (11 / 27)) ?_
    ring
  refine (hasDerivAt_ang t (hasDerivAt_const l (xb v)) (hasDerivAt_const l (xb v))
    (b_dots h0 h1 hv)).congr_deriv ?_
  unfold Zb Db; rw [div_eq_mul_inv]; ring

/-- the coefficients of `α₁(λ') - α₁(λ)` are the integrals of those of `(1-v) Z` -/
theorem lam_int {l' : ℝ} (h0 : 0 ≤ l) (hl : l ≤ l') (h1 : l' ≤ 3 / 5) :
    Conv (fun n => ∫ μ in l..l', bb μ n) (3 / 10) ∧ ∀ v, |v| < 3 / 10 →
      ser (fun n => ∫ μ in l..l', bb μ n) v =
        ang (tb l' v) (xb v) (xb v) - ang (tb l v) (xb v) (xb v) := by
  have sub : Icc l l' ⊆ Icc 0 (3 / 5) := Icc_subset_Icc h0 h1
  constructor
  · refine conv_of_geom (C := 4 * (3 / 5)) (q := 10 / 3) (by norm_num) (by norm_num) fun n => ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := l')
      (f := fun μ => bb μ n) (C := 4 * (10 / 3 : ℝ) ^ n) fun x hx => by
        rw [uIoc_of_le hl] at hx
        have := sub ⟨hx.1.le, hx.2⟩
        exact bb_le this.1 this.2 n
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hl)] at this
    refine this.trans ?_
    have p : (0 : ℝ) < (10 / 3) ^ n := by positivity
    nlinarith
  · intro v hv
    have u : 10 / 3 * |v| < 1 := by linarith
    have I := intervalIntegral.hasSum_integral_of_dominated_convergence (a := l) (b := l')
      (μ := volume) (F := fun n μ => bb μ n * v ^ n) (f := fun μ => (1 - v) * Zb μ v)
      (fun n _ => 4 * (10 / 3 * |v|) ^ n)
      (fun n => by
        rw [uIoc_of_le hl]
        exact (((cont_bb n).mono (Ioc_subset_Icc_self.trans sub)).mul continuousOn_const).aestronglyMeasurable
          measurableSet_Ioc)
      (fun n => Filter.Eventually.of_forall fun x hx => by
        rw [uIoc_of_le hl] at hx
        have := sub ⟨hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (bb_le this.1 this.2 n) (by positivity))
      (Filter.Eventually.of_forall fun x _ =>
        (summable_geometric_of_lt_one (by positivity) u).mul_left 4)
      (by simp)
      (Filter.Eventually.of_forall fun x hx => by
        rw [uIoc_of_le hl] at hx
        have := sub ⟨hx.1.le, hx.2⟩
        exact bb_ser this.1 this.2 hv)
    have F := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := l')
      (f := fun l => ang (tb l v) (xb v) (xb v)) (f' := fun μ => (1 - v) * Zb μ v)
      (fun x hx => by
        rw [uIcc_of_le hl] at hx
        have := sub hx
        exact b1_dl this.1 this.2 hv)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hl]
        refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ fun x hx =>
          (sqrt_pos.2 (Db_pos (sub hx).1 (sub hx).2 hv)).ne')
        apply Continuous.continuousOn; unfold Db gramD tb xb; fun_prop)
    rw [F] at I
    rw [← I.tsum_eq]
    unfold ser
    exact tsum_congr fun n => by rw [intervalIntegral.integral_mul_const]

/-- every coefficient of `α₁` from degree two on is at most its value at `λ = .6` -/
theorem coef_lam (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (a a' : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    aco l a (ff l) n ≤ aco (3 / 5) a' (ff (3 / 5)) n := by
  obtain ⟨c, e⟩ := al1_ser h0 h1
  obtain ⟨c', e'⟩ := al1_ser (l := 3 / 5) (by norm_num) le_rfl
  obtain ⟨k, f⟩ := lam_int h0 h1 le_rfl
  have := coef_unique (r := 3 / 10) (by norm_num) n (c'.add (c.smul (-1))) k fun v hv => by
    rw [ser_add c' (c.smul (-1)) hv, ser_smul, ← e' v hv, ← e v hv, f v hv]; ring
  have p : 0 ≤ ∫ μ in l..3 / 5, bb μ n := intervalIntegral.integral_nonneg h1 fun μ hμ =>
    bb_nonneg (h0.trans hμ.1) hμ.2 hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← this] at p
  simp only [aco] at p ⊢; linarith

end KeplerHand.Ch17
