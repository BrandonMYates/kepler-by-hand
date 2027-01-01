module

public import KeplerHand.Strip
public import KeplerHand.FacePerm
public import KeplerHand.OuterSquare.Core
public import KeplerHand.OuterSquare.Paper

/-! Section 16 ("One diagonal across the strip"), statement by statement as printed. Nothing depends on
this file. The coverage list is `coverage/Sec16.md`. Here `K = 11/27 = .5 - k`, `k = 5/54`. -/

@[expose] public section

namespace KeplerHand.StripPrinted
open Real Strip StripBern Ch9

/-! ### The strip and its functions, in the printed variables -/

/-- "The dots are `t=.5-x`, `v=.5-y`, `T=(1+u)/2`, with `k ≤ x ≤ .707`, `0 ≤ y ≤ k`, `0 ≤ u ≤ .26`." -/
structure Str (x y u : ℝ) : Prop where
  x0 : 5/54 ≤ x
  x1 : x ≤ 0.707
  y0 : 0 ≤ y
  y1 : y ≤ 5/54
  u0 : 0 ≤ u
  u1 : u ≤ 0.26

/-- The same range in the dots. -/
structure Dots (t v T : ℝ) : Prop where
  t0 : -0.207 ≤ t
  t1 : t ≤ 11/27
  v0 : 11/27 ≤ v
  v1 : v ≤ 1/2
  T0 : 1/2 ≤ T
  T1 : T ≤ 0.63

/-- `P = (a - d v)/((1-v²)F)` with `a = 1-T`, `d = v-t` -/
noncomputable def Pp (x y u : ℝ) : ℝ :=
  ((1 - (1 + u) / 2) - (x - y) * (0.5 - y)) /
    ((1 - (0.5 - y) ^ 2) * √(gramD (0.5 - x) (0.5 - y) ((1 + u) / 2)))
/-- `Q = (a + d t)/((1-t²)F)` -/
noncomputable def Qq (x y u : ℝ) : ℝ :=
  ((1 - (1 + u) / 2) + (x - y) * (0.5 - x)) /
    ((1 - (0.5 - x) ^ 2) * √(gramD (0.5 - x) (0.5 - y) ((1 + u) / 2)))
/-- `p = .71 - .94x + (.26-u)/2` -/
noncomputable def pl (x u : ℝ) : ℝ := 0.71 - 0.94 * x + (0.26 - u) / 2
/-- `q = .664 - .276x + (.531 - .75x)(.26-u)` -/
noncomputable def ql (x u : ℝ) : ℝ := 0.664 - 0.276 * x + (0.531 - 0.75 * x) * (0.26 - u)

variable {x y u t v T : ℝ}

theorem Str.dots (h : Str x y u) : Dots (0.5 - x) (0.5 - y) ((1 + u) / 2) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  norm_num at b f
  constructor <;> norm_num <;> linarith
theorem Str.box (h : Str x y u) : Box (x - 5/54) y u := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  norm_num at b f
  constructor <;> norm_num <;> linarith
theorem Dots.rg (h : Dots t v T) : Rg t v T := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  norm_num at a f
  exact ⟨by linarith, b, c, d, e, by linarith⟩

theorem Pp_eq (x y u : ℝ) : Pp x y u = spP (x - 5/54) y u := by
  unfold Pp spP dD
  rw [show 11/27 - (x - 5/54) = 0.5 - x by norm_num; ring, show (1/2 : ℝ) - y = 0.5 - y by norm_num]
  congr 1; ring
theorem Qq_eq (x y u : ℝ) : Qq x y u = spQ (x - 5/54) y u := by
  unfold Qq spQ dD
  rw [show 11/27 - (x - 5/54) = 0.5 - x by norm_num; ring, show (1/2 : ℝ) - y = 0.5 - y by norm_num]
  congr 1; ring
theorem pl_eq (x u : ℝ) : pl x u = lowP (x - 5/54) u := by unfold pl lowP; ring
theorem ql_eq (x u : ℝ) : ql x u = lowQ (x - 5/54) u := by unfold ql lowQ; ring

/-- "`k = 5/54`, `K = .5 - k`", "`c = 1 - K`" (also `= .5 + k`) and "`d = x - y = v - t`" -/
theorem constants (x y : ℝ) : (0.5 - 5/54 : ℝ) = 11/27 ∧ (1 - 11/27 : ℝ) = 16/27 ∧ (0.5 + 5/54 : ℝ) = 16/27 ∧
    (0.5 - y) - (0.5 - x) = x - y := ⟨by norm_num, by norm_num, by norm_num, by ring⟩

/-- "`F² = 1+2tvT-t²-v²-T²`. This exceeds `.179` by separate concavity and the corners." -/
theorem F2_gt (h : Dots t v T) : 0.179 < gramD t v T := by
  refine lt_of_lt_of_le (b := 0.1798) (by norm_num) ?_
  exact gramBox 0.1798 _ _ _ _ _ _ t v T h.t0 h.t1 h.v0 h.v1 h.T0 h.T1 (by unfold gramD; norm_num)
    (by unfold gramD; norm_num) (by unfold gramD; norm_num) (by unfold gramD; norm_num)
    (by unfold gramD; norm_num) (by unfold gramD; norm_num) (by unfold gramD; norm_num)
    (by unfold gramD; norm_num)
/-- The smallest corner of `F²`: `x = .707, y = 0, u = .26` gives `.179841`. -/
theorem F2_corner : gramD (0.5 - 0.707) (0.5 - 0) ((1 + 0.26) / 2) = 0.179841 := by unfold gramD; norm_num
theorem F2_pos (h : Dots t v T) : 0 < gramD t v T := lt_trans (by norm_num) (F2_gt h)

/-! ### The two angular speeds -/

/-- (16.1), first line: "`p = .71-.94x+(.26-u)/2 ≤ P ≤ 1.2`" -/
theorem eq16_1P (h : Str x y u) : pl x u ≤ Pp x y u ∧ Pp x y u ≤ 1.2 := by
  rw [pl_eq, Pp_eq]; exact ⟨P_lo h.box, by have := P_hi h.box; norm_num at *; exact this⟩
/-- (16.1), second line: "`q = .664-.276x+(.531-.75x)(.26-u) ≤ Q ≤ 1.2`" -/
theorem eq16_1Q (h : Str x y u) : ql x u ≤ Qq x y u ∧ Qq x y u ≤ 1.2 := by
  rw [ql_eq, Qq_eq]; exact ⟨Q_lo h.box, by have := Q_hi h.box; norm_num at *; exact this⟩
/-- "affine bounds in `x` at fixed `u`" -/
theorem pq_affine (x u : ℝ) : pl x u = (0.71 + (0.26 - u) / 2) + (-0.94) * x ∧
    ql x u = (0.664 + 0.531 * (0.26 - u)) + (-0.276 - 0.75 * (0.26 - u)) * x := by
  unfold pl ql; constructor <;> ring

/-- "By the derivative identities of Section 11 both speeds decrease in `T`." Here `P = sp t v T`,
`Q = sp v t T`; the identities are `Strip.sp_T`, `Strip.sp_t`. -/
theorem speeds_decrease (h : Dots t v T) {T' : ℝ} (h1 : 1/2 ≤ T') (h2 : T' ≤ T) :
    sp t v T ≤ sp t v T' ∧ sp v t T ≤ sp v t T' := ⟨P_dec h.rg h1 h2, Q_dec h.rg h1 h2⟩

/-- "At `T=.5` one has `F² > .353` by the corners" -/
theorem F2_half (h : Dots t v 0.5) : 0.353 < gramD t v 0.5 := by
  refine lt_of_lt_of_le (b := 0.3536) (by norm_num) ?_
  exact gramBox 0.3536 _ _ _ _ 0.5 0.5 t v 0.5 h.t0 h.t1 h.v0 h.v1 le_rfl le_rfl (by unfold gramD; norm_num)
    (by unfold gramD; norm_num) (by unfold gramD; norm_num) (by unfold gramD; norm_num)
    (by unfold gramD; norm_num) (by unfold gramD; norm_num) (by unfold gramD; norm_num)
    (by unfold gramD; norm_num)
/-- "and the numerators are at most `.5, .5625`" (at `T = .5`) -/
theorem numerators_half (h : Dots t v 0.5) :
    1 - 0.5 - (v - t) * v ≤ 0.5 ∧ 1 - 0.5 + (v - t) * t ≤ 0.5625 := by
  have := mul_nonneg (by linarith [h.t1, h.v0] : 0 ≤ v - t) (by linarith [h.v0] : 0 ≤ v)
  constructor
  · norm_num at *; linarith
  · have := h.v1; have := h.v0
    norm_num; nlinarith [sq_nonneg (v - 2 * t)]
/-- "giving the upper bounds": the two quotients of these numbers are below `1.2`. -/
theorem upper_arith : 0.5 / (3/4 * √0.353) < 1.2 ∧ 0.5625 / ((1 - (11/27) ^ 2) * √0.353) < 1.2 := by
  have h : 0.594 < √(0.353 : ℝ) := by apply lt_sqrt_of_sq_lt; norm_num
  constructor
  · rw [div_lt_iff₀ (by positivity)]; norm_num at *; linarith
  · rw [div_lt_iff₀ (by norm_num at *)]; norm_num at *; linarith
theorem denominators (h : Dots t v T) : 3/4 ≤ 1 - v ^ 2 ∧ 1 - (11/27) ^ 2 ≤ 1 - t ^ 2 := by
  obtain ⟨a, b, c, d, -, -⟩ := h
  norm_num at a
  constructor <;> nlinarith

/-- "`F² ≤ a(2-a)(1-K²)`", `a = 1-T` -/
theorem F2_le (h : Dots t v T) : gramD t v T ≤ (1 - T) * (2 - (1 - T)) * (1 - (11/27) ^ 2) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  norm_num at f
  have : 0 ≤ (v ^ 2 - (11/27) ^ 2) * (1 - T ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
  unfold gramD; nlinarith [sq_nonneg (t - v * T)]
/-- "`F³ ≤ a`" -/
theorem F3_le_a (h : Dots t v T) : √(gramD t v T) ^ 3 ≤ 1 - T := F3_le h.rg
/-- "`a(2-a)³(1-K²)³` ... largest at `a=.5`" (for every `a ≤ .5`) -/
theorem a_largest {a : ℝ} (h1 : a ≤ 0.5) :
    a * (2 - a) ^ 3 * (1 - (11/27) ^ 2) ^ 3 ≤ 0.5 * (2 - 0.5) ^ 3 * (1 - (11/27) ^ 2) ^ 3 := by
  refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
  have : 0.5 * (2 - 0.5) ^ 3 - a * (2 - a) ^ 3 =
    (0.5 - a) ^ 2 * (9/2 + 4 * (0.5 - a) + (0.5 - a) ^ 2) := by norm_num; ring
  have : 0 ≤ (0.5 - a) ^ 2 * (9/2 + 4 * (0.5 - a) + (0.5 - a) ^ 2) := by
    have : 0 ≤ 0.5 - a := by linarith
    positivity
  linarith
/-- "by `a(2-a)³(1-K²)³ < 1`" -/
theorem a_lt_one {a : ℝ} (h1 : a ≤ 0.5) : a * (2 - a) ^ 3 * (1 - (11/27) ^ 2) ^ 3 < 1 :=
  (a_largest h1).trans_lt (by norm_num)

/-- "For `Q` take `v=K` since `t+v>0`": `t+v>0`, the `v` derivative of `Q` has this sign, and `Q` at `v`
is at least its value at `K`. -/
theorem Q_v (h : Dots t v T) : 0 < t + v ∧
    HasDerivAt (fun v => sp v t T) ((1 - T) * (t + v) / √(gramD t v T) ^ 3) v ∧
    0 < (1 - T) * (t + v) / √(gramD t v T) ^ 3 ∧ sp (11/27) t T ≤ sp v t T := by
  have g : ∀ v, Dots t v T → HasDerivAt (fun v => sp v t T) ((1 - T) * (t + v) / √(gramD t v T) ^ 3) v ∧
      0 < (1 - T) * (t + v) / √(gramD t v T) ^ 3 := fun v h => by
    have := sp_t (t := v) (v := t) (T := T) (tt h.rg) (by rw [det_swap]; exact F2_pos h)
    rw [det_swap, add_comm v t] at this
    have h0 := h.t0; have h1 := h.v0; have h2 := h.T1
    norm_num at h0 h2
    have a : 0 < t + v := by linarith
    have b : 0 < 1 - T := by linarith
    have c := sqrt_pos.2 (F2_pos h)
    exact ⟨this, by positivity⟩
  have h0 := h.t0
  norm_num at h0
  refine ⟨by linarith [h.v0], (g v h).1, (g v h).2, ?_⟩
  exact mono_of (f := fun v => sp v t T) h.v0 (fun σ a b => (g σ ⟨h.t0, h.t1, a, b.trans h.v1, h.T0, h.T1⟩).1)
    (fun σ a b => (g σ ⟨h.t0, h.t1, a, b.trans h.v1, h.T0, h.T1⟩).2.le)

/-- "There `-Q_T ≥ 1-Ks/.37 ≥ 2(.531-.75x)`", at `v=K`, `s = x-k = K-t` -/
theorem Q_T (h : Dots t (11/27) T) : ∃ q', HasDerivAt (fun T => sp (11/27) t T) q' T ∧
    1 - 11/27 * (11/27 - t) / 0.37 ≤ -q' ∧
    2 * (0.531 - 0.75 * (1/2 - t)) ≤ 1 - 11/27 * (11/27 - t) / 0.37 := by
  have hD := F2_pos h
  refine ⟨_, sp_T (tt h.rg) (by rw [det_swap]; exact hD), ?_, by norm_num; linarith [h.t1]⟩
  have hF := pow_pos (sqrt_pos.2 hD) 3
  have h0 := h.t0; have h2 := h.T1; have h1 := h.t1
  norm_num at h0 h2
  have k := F3_le_a h
  have a0 : 0 < 1 - T := by linarith
  have n : 0 ≤ 1 - 11/27 * (11/27 - t) / (1 - T) := by
    rw [sub_nonneg, div_le_one a0]; linarith
  rw [neg_div, neg_neg, det_swap, le_div_iff₀ hF]
  calc (1 - 11/27 * (11/27 - t) / 0.37) * √(gramD t (11/27) T) ^ 3
      ≤ (1 - 11/27 * (11/27 - t) / (1 - T)) * √(gramD t (11/27) T) ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ hF.le
        have : 11/27 * (11/27 - t) / (1 - T) ≤ 11/27 * (11/27 - t) / 0.37 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num; linarith)
        linarith
    _ ≤ (1 - 11/27 * (11/27 - t) / (1 - T)) * (1 - T) := mul_le_mul_of_nonneg_left k n
    _ = _ := by field_simp; ring

/-- "Also `-P_T ≥ 1` for `t ≥ 0`" and "This proves `-P_T ≥ 1` throughout." -/
theorem P_T (h : Dots t v T) : ∃ p', HasDerivAt (fun T => sp t v T) p' T ∧ 1 ≤ -p' := by
  have hD := F2_pos h
  refine ⟨_, sp_T (vv h.rg) hD, ?_⟩
  rw [neg_div, neg_neg, le_div_iff₀ (pow_pos (sqrt_pos.2 hD) 3), one_mul]
  exact F3_le' h.rg

/-- `B = a(2-a) - K² + .01 - (K+.2)z`, for `t = -z` -/
noncomputable def Bz (T z : ℝ) : ℝ := (1 - T) * (2 - (1 - T)) - (11/27) ^ 2 + 0.01 - (11/27 + 0.2) * z

/-- "For `t=-z≤0`, `F² ≤ B`", using "`z² ≥ .2z - .01`" -/
theorem F2_le_B {z : ℝ} (h : Dots (-z) v T) (hz : 0 ≤ z) :
    0.2 * z - 0.01 ≤ z ^ 2 ∧ gramD (-z) v T ≤ Bz T z := by
  have k0 : 0.2 * z - 0.01 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 0.1)]
  refine ⟨k0, ?_⟩
  have k1 : 0 ≤ z * (2 * v * T - 11/27) := mul_nonneg hz (by nlinarith [h.v0, h.T0])
  have := h.v0
  unfold gramD Bz; nlinarith
/-- "`.32 ≤ B ≤ .595`" -/
theorem B_range {z : ℝ} (h : Dots (-z) v T) (hz : 0 ≤ z) : 0.32 ≤ Bz T z ∧ Bz T z ≤ 0.595 := by
  have := h.t0; have := h.T0; have := h.T1
  unfold Bz; constructor <;> norm_num at * <;> nlinarith
/-- "`B^{3/2} ≤ B - .128`" by "convexity at `.32 ≤ B ≤ .595`" -/
theorem B_pow {B : ℝ} (h0 : 0.32 ≤ B) (h1 : B ≤ 0.595) : B ^ (3/2 : ℝ) ≤ B - 0.128 := by
  have c := (convexOn_rpow (p := 3/2) (by norm_num)).sub (concaveOn_id (convex_Ici (0:ℝ)))
  have ends : ∀ b m : ℝ, 0 ≤ b → 0 ≤ m → b ^ 3 ≤ m ^ 2 → b ^ (3/2 : ℝ) ≤ m := fun b m hb hm h => by
    rw [show (3/2 : ℝ) = 3 * (1/2) by norm_num, rpow_mul hb, ← sqrt_eq_rpow,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
    exact sqrt_le_iff.2 ⟨hm, h⟩
  have e0 := ends 0.32 (0.32 - 0.128) (by norm_num) (by norm_num) (by norm_num)
  have e1 := ends 0.595 (0.595 - 0.128) (by norm_num) (by norm_num) (by norm_num)
  have := c.le_max_of_mem_Icc (x := 0.32) (y := 0.595) (by simp; norm_num) (by simp; norm_num) ⟨h0, h1⟩
  simp only [Pi.sub_apply, id] at this
  have := this.trans (max_le (c := -0.128) (by linarith) (by linarith))
  linarith
/-- "`F³ ≤ B^{3/2} ≤ B - .128 ≤ a - .707z`"; the last by "`a²-a ≥ -.25`, `z ≤ .207`" -/
theorem F3_chain {z : ℝ} (h : Dots (-z) v T) (hz : 0 ≤ z) :
    √(gramD (-z) v T) ^ 3 ≤ Bz T z ^ (3/2 : ℝ) ∧ Bz T z ^ (3/2 : ℝ) ≤ Bz T z - 0.128 ∧
    -0.25 ≤ (1 - T) ^ 2 - (1 - T) ∧ z ≤ 0.207 ∧ Bz T z - 0.128 ≤ (1 - T) - 0.707 * z := by
  obtain ⟨b0, b1⟩ := B_range h hz
  have a1 : -0.25 ≤ (1 - T) ^ 2 - (1 - T) := by nlinarith [sq_nonneg (1 - T - 0.5)]
  have z1 : z ≤ 0.207 := by linarith [h.t0]
  refine ⟨?_, B_pow b0 b1, a1, z1, by unfold Bz; norm_num at *; linarith⟩
  rw [show (3/2 : ℝ) = 1/2 * (3:ℕ) by norm_num, rpow_mul (by linarith), ← sqrt_eq_rpow, rpow_natCast]
  exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (F2_le_B h hz).2) 3
/-- the numerator of `-P_T` for `t = -z`: `a + dt ≥ a - .707z` -/
theorem num_z {z : ℝ} (h : Dots (-z) v T) (hz : 0 ≤ z) :
    (1 - T) - 0.707 * z ≤ (1 - T) + (v - -z) * -z := by
  have : (v + z) * z ≤ 0.707 * z := mul_le_mul_of_nonneg_right (by linarith [h.v1, h.t0]) hz
  linarith

/-! ### The three checks at `T = .63` -/

/-- `D = F²` at `v = K`, `T = .63` -/
noncomputable def Dk (t : ℝ) : ℝ := gramD t (11/27) 0.63

/-- "the tangent `1/F ≥ (D+(v-K)(K-Tt))/D^{3/2}` in `v`" -/
theorem tangent_v (h : Dots t v 0.63) :
    (Dk t + (v - 11/27) * (11/27 - 0.63 * t)) / √(Dk t) ^ 3 ≤ 1 / √(gramD t v 0.63) := by
  have h0 : Dots t (11/27) 0.63 := ⟨h.t0, h.t1, le_rfl, by norm_num, h.T0, h.T1⟩
  have p0 : 0 < Dk t := F2_pos h0
  have p1 := F2_pos h
  have := tan_aux (D0 := Dk t) (D1 := gramD t v 0.63) (e := (v - 11/27) * (11/27 - 0.63 * t)) (m := v - 11/27)
    p0.le (mul_nonneg (by linarith [h.v0]) (by norm_num; linarith [h.t1])) (sqrt_nonneg (Dk t)) (sq_sqrt p0.le)
    (sq_sqrt p1.le) (by unfold Dk gramD; norm_num; ring)
  rw [div_le_div_iff₀ (pow_pos (sqrt_pos.2 p0) 3) (sqrt_pos.2 p1)]
  linarith
/-- it is the tangent: `1/F` and the bound agree at `v = K`, with equal derivatives -/
theorem tangent_v_is (h : Dots t (11/27) 0.63) :
    HasDerivAt (fun v => 1 / √(gramD t v 0.63)) ((11/27 - 0.63 * t) / √(Dk t) ^ 3) (11/27) ∧
    1 / √(gramD t (11/27) 0.63) = Dk t / √(Dk t) ^ 3 := by
  have p0 : 0 < Dk t := F2_pos h
  have s0 := sqrt_pos.2 p0
  have e := sq_sqrt p0.le
  have d : HasDerivAt (fun v => gramD t v 0.63) (2 * (t * 0.63) - 2 * (11/27)) (11/27) := by
    unfold gramD
    refine (((((((hasDerivAt_id (11/27 : ℝ)).const_mul (2 * t)).mul_const (0.63 : ℝ)).const_add 1).sub_const
      (t ^ 2)).sub ((hasDerivAt_id (11/27 : ℝ)).pow 2)).sub_const ((0.63 : ℝ) ^ 2)).congr_deriv ?_
    simp; ring
  constructor
  · have := (d.sqrt p0.ne').inv s0.ne'
    simp only [one_div]
    refine this.congr_deriv ?_
    change -((2 * (t * 0.63) - 2 * (11/27)) / (2 * √(Dk t))) / √(Dk t) ^ 2 = _
    field_simp; ring
  · change 1 / √(Dk t) = _
    rw [div_eq_div_iff s0.ne' (by positivity)]
    calc 1 * √(Dk t) ^ 3 = √(Dk t) ^ 2 * √(Dk t) := by ring
      _ = _ := by rw [e]

/-- "`a-dv` is concave decreasing, its multiplier positive increasing, and `p√D < 1`" -/
theorem concave_reasons (h : Dots t (11/27) 0.63) :
    ConcaveOn ℝ (Set.Icc (11/27) (1/2)) (fun v => 1 - 0.63 - (v - t) * v) ∧
    StrictAntiOn (fun v => 1 - 0.63 - (v - t) * v) (Set.Icc (11/27) (1/2)) ∧
    (∀ v ∈ Set.Icc (11/27 : ℝ) (1/2), 0 < Dk t + (v - 11/27) * (11/27 - 0.63 * t)) ∧
    StrictMonoOn (fun v => Dk t + (v - 11/27) * (11/27 - 0.63 * t)) (Set.Icc (11/27) (1/2)) ∧
    pl (0.5 - t) 0.26 * √(Dk t) < 1 := by
  have p0 : 0 < Dk t := F2_pos h
  have t1 := h.t1; have t0 := h.t0
  have c0 : 0 < 11/27 - 0.63 * t := by norm_num; linarith
  refine ⟨⟨convex_Icc _ _, fun a _ b _ m n hm hn hmn => ?_⟩, fun a ha b hb hab => ?_, fun v hv => ?_,
    fun a _ b _ hab => ?_, ?_⟩
  · obtain rfl : m = 1 - n := by linarith
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg hm hn) (sq_nonneg (a - b))]
  · dsimp only
    nlinarith [mul_pos (by linarith : 0 < b - a) (by linarith [ha.1] : 0 < a + b - t)]
  · have := mul_nonneg (by linarith [hv.1] : 0 ≤ v - 11/27) c0.le
    linarith
  · dsimp only; nlinarith
  · have hD1 : √(Dk t) ≤ 1 := by
      rw [sqrt_le_one]; unfold Dk gramD; norm_num at *; nlinarith
    have : pl (0.5 - t) 0.26 ≤ 0.65 := by unfold pl; norm_num at *; linarith
    have p2 : 0 ≤ pl (0.5 - t) 0.26 := by unfold pl; norm_num at *; linarith
    nlinarith [sqrt_nonneg (Dk t)]

/-- "After clearing denominators the difference is concave in `v`" -/
theorem cleared_concave (h : Dots t (11/27) 0.63) :
    ConcaveOn ℝ (Set.Icc (11/27) (1/2)) (fun v => (1 - 0.63 - (v - t) * v) *
      (Dk t + (v - 11/27) * (11/27 - 0.63 * t)) - pl (0.5 - t) 0.26 * (1 - v ^ 2) * √(Dk t) ^ 3) := by
  have p0 : 0 < Dk t := F2_pos h
  have t1 := h.t1
  have c0 : 0 < 11/27 - 0.63 * t := by norm_num; linarith
  have key := (concave_reasons h).2.2.2.2
  have e := sq_sqrt p0.le
  refine ⟨convex_Icc _ _, fun a ha b hb m n hm hn hmn => ?_⟩
  obtain rfl : m = 1 - n := by linarith
  simp only [smul_eq_mul]
  generalize 11/27 - 0.63 * t = C at *
  generalize pl (0.5 - t) 0.26 = p at *
  have e3 : √(Dk t) ^ 3 = Dk t * √(Dk t) := by rw [pow_succ, e]
  rw [e3]
  generalize √(Dk t) = q at *
  generalize Dk t = D at *
  have k1 : 0 ≤ D * (1 - p * q) := mul_nonneg p0.le (by linarith)
  have k2 : 0 ≤ C * (a + b + ((1 - n) * a + n * b) - 11/27 - t) := by
    refine mul_nonneg c0.le ?_
    have : 0 ≤ (1 - n) * a + n * b := add_nonneg (mul_nonneg hm (by linarith [ha.1])) (mul_nonneg hn (by linarith [hb.1]))
    have := ha.1; have := hb.1
    linarith
  have k3 := mul_nonneg (mul_nonneg (mul_nonneg hm hn) (sq_nonneg (a - b))) (add_nonneg k1 k2)
  linear_combination k3

theorem chkD (t : ℝ) : Dk t = 1 + 2 * (11/27) * (63/100) * t - t ^ 2 - (11/27) ^ 2 - (63/100) ^ 2 := by
  unfold Dk gramD; norm_num; ring

/-- the first check: "`.37-Ks ≥ (1-K²)p√D`", `t = K-s`, on `0 ≤ s ≤ .615` -/
theorem check1 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.615) :
    (1 - (11/27) ^ 2) * pl (5/54 + s) 0.26 * √(Dk (11/27 - s)) ≤ 0.37 - 11/27 * s := by
  have c := chk1 h0 (by norm_num at h1 ⊢; exact h1)
  csimp at c
  have p0 : 0 ≤ Dk (11/27 - s) := by rw [chkD]; norm_num at *; nlinarith
  apply le_of_sq_le_sq _ (by norm_num at *; linarith)
  rw [mul_pow, sq_sqrt p0, chkD]; unfold pl; norm_num at *; nlinarith [c]
/-- the second check: "`(.37-x/2)(D+k(K-Tt)) ≥ .75pD^{3/2}`" -/
theorem check2 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.615) :
    0.75 * pl (5/54 + s) 0.26 * √(Dk (11/27 - s)) ^ 3 ≤
      (0.37 - (5/54 + s) / 2) * (Dk (11/27 - s) + 5/54 * (11/27 - 0.63 * (11/27 - s))) := by
  have c := chk2 h0 (by norm_num at h1 ⊢; exact h1)
  csimp at c
  have p0 : 0 ≤ Dk (11/27 - s) := by rw [chkD]; norm_num at *; nlinarith
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num at *; linarith) (by norm_num at *; linarith))
  rw [mul_pow, show (√(Dk (11/27 - s)) ^ 3) ^ 2 = (√(Dk (11/27 - s)) ^ 2) ^ 3 by ring, sq_sqrt p0, chkD]
  unfold pl; norm_num at *; nlinarith [c]
/-- the third check: "`.37+ts ≥ (1-t²)q√D`" -/
theorem check3 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.615) :
    (1 - (11/27 - s) ^ 2) * ql (5/54 + s) 0.26 * √(Dk (11/27 - s)) ≤ 0.37 + (11/27 - s) * s := by
  have c := chk3 h0 (by norm_num at h1 ⊢; exact h1)
  csimp at c
  have p0 : 0 ≤ Dk (11/27 - s) := by rw [chkD]; norm_num at *; nlinarith
  apply le_of_sq_le_sq _ (by norm_num at *; nlinarith)
  rw [mul_pow, sq_sqrt p0, chkD]; unfold ql; norm_num at *; nlinarith [c]

/-! ### The Bernstein coefficients -/

/-- "replace `s^j` in entry `i` of degree `n` by `.615^j C(i,j)/C(n,j)`" -/
def entry (c : List ℚ) (n i : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), c.getD j 0 * ((615/1000) ^ j * (i.choose j) / (n.choose j))
/-- a polynomial from its coefficients -/
noncomputable def polyval (c : List ℚ) (n : ℕ) (s : ℝ) : ℝ := ∑ j ∈ Finset.range (n + 1), (c.getD j 0 : ℝ) * s ^ j

/-- The rule for the entries: they are the Bernstein coefficients on `0 ≤ s ≤ .615`. -/
theorem entry_rule (c : List ℚ) (n : ℕ) (r : ℝ) : polyval c n (0.615 * r) =
    ∑ i ∈ Finset.range (n + 1), (entry c n i : ℝ) * (n.choose i * r ^ i * (1 - r) ^ (n - i)) := by
  have key : ∀ j ≤ n, r ^ j = ∑ i ∈ Finset.range (n + 1),
      ((i.choose j : ℝ) / (n.choose j)) * (n.choose i * r ^ i * (1 - r) ^ (n - i)) := by
    intro j hj
    have hc : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    have b := add_pow r (1 - r) (n - j)
    rw [show r + (1 - r) = 1 by ring, one_pow] at b
    have s1 : n + 1 = j + (n - j + 1) := by omega
    rw [s1, Finset.sum_range_add, Finset.sum_eq_zero (fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]; simp), zero_add]
    calc r ^ j = r ^ j * ∑ m ∈ Finset.range (n - j + 1), r ^ m * (1 - r) ^ (n - j - m) * ((n - j).choose m) := by
          rw [← b, mul_one]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' : m ≤ n - j := by have := Finset.mem_range.1 hm; omega
          have e := Nat.choose_mul (n := n) (k := j + m) (s := j) (by omega)
          rw [show j + m - j = m by omega] at e
          have e' : (n.choose (j + m) : ℝ) * ((j + m).choose j) = n.choose j * (n - j).choose m := by exact_mod_cast e
          rw [show n - (j + m) = n - j - m by omega, pow_add]
          field_simp
          linear_combination (-(r ^ j * r ^ m * (1 - r) ^ (n - j - m))) * e'
  unfold polyval entry
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by have := Finset.mem_range.1 hj; omega
  rw [mul_pow, key j hj', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num; ring

/-- coefficients in `s` of the three differences of squares -/
def dif1 : List ℚ := [12801117482561321/1765184603006250000, 22858199195539/2724050313281250, 58467533899609/151336128515625, -224190264704/224201671875, 204146944/332150625]
def dif2 : List ℚ := [1772181955427533032155681/1255242384360000000000000000, -333847461379050107652427/23245229340000000000000000, 104645405196780711806609/1721868840000000000000000, 621092024013130711/318864600000000000000, -96237780863483681/236196000000000000, 10643831267987/21870000000000, 15666374719/32400000000, -6649889/6000000, 19881/40000]
def dif3 : List ℚ := [3569937370462841/4903290563906250000, 768003289848164/11350209638671875, 472535625557641/26904200625000000, -154234057291583/996451875000000, -30674413925279/147622500000000, -68601581141/273375000000, 51259165229/50625000000, -4683053/9375000, 4761/62500]
/-- They are the differences "after squaring and subtracting". -/
theorem dif_eq (s : ℝ) :
    polyval dif1 4 s = (0.37 - 11/27 * s) ^ 2 - ((1 - (11/27) ^ 2) * pl (5/54 + s) 0.26) ^ 2 * Dk (11/27 - s) ∧
    polyval dif2 8 s = ((0.37 - (5/54 + s) / 2) * (Dk (11/27 - s) + 5/54 * (11/27 - 0.63 * (11/27 - s)))) ^ 2
      - (0.75 * pl (5/54 + s) 0.26) ^ 2 * Dk (11/27 - s) ^ 3 ∧
    polyval dif3 8 s = (0.37 + (11/27 - s) * s) ^ 2
      - ((1 - (11/27 - s) ^ 2) * ql (5/54 + s) 0.26) ^ 2 * Dk (11/27 - s) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [chkD] <;>
    simp [polyval, dif1, dif2, dif3, Finset.sum_range_succ, pl, ql] <;> ring
/-- "the least Bernstein coefficients on `0 ≤ s ≤ .615` in degrees 4, 8, 8 are at least 7251, 2, 728
millionths": they are these numbers, rounded down. -/
theorem bernstein_least :
    ((∀ i ≤ 4, 7251 ≤ 10 ^ 6 * entry dif1 4 i) ∧ ∃ i ≤ 4, ⌊10 ^ 6 * entry dif1 4 i⌋ = 7251) ∧
    ((∀ i ≤ 8, 2 ≤ 10 ^ 6 * entry dif2 8 i) ∧ ∃ i ≤ 8, ⌊10 ^ 6 * entry dif2 8 i⌋ = 2) ∧
    ((∀ i ≤ 8, 728 ≤ 10 ^ 6 * entry dif3 8 i) ∧ ∃ i ≤ 8, ⌊10 ^ 6 * entry dif3 8 i⌋ = 728) := by
  decide +kernel

/-- "This proves (16.1)": the lower bounds at `T = .63` follow from the three checks -/
theorem lower63 (h : Dots t v 0.63) :
    pl (0.5 - t) 0.26 ≤ sp t v 0.63 ∧ ql (0.5 - t) 0.26 ≤ sp (11/27) t 0.63 := by
  have h' := h.rg
  have h0 := h.t0
  norm_num at h' h0 ⊢
  have a := P63 h' (by linarith)
  have b := Q63 (h'.atv le_rfl (by norm_num)) (by linarith)
  unfold pl ql
  norm_num at a b ⊢
  constructor <;> linarith

/-! ### Where clipping matters -/

/-- "using `cos(A_*+G) = 17/81`" -/
theorem cos_AG : cos (Astar + Ggap) = 17/81 := by rw [AG]; exact cos_arccos (by norm_num) (by norm_num)

/-- `clip` is `γ = min G [α-A_*]₊` -/
theorem clip_def (α : ℝ) : clip α = min Ggap (max (α - Astar) 0) := rfl
/-- "As in Section 11, `γ₃ = 0`." -/
theorem gamma3 (h : Str x y u) : clip (ang ((1 + u) / 2) (0.5 - x) (0.5 - y)) = 0 := by
  have := ang3_le h.box
  rw [show 11/27 - (x - 5/54) = 0.5 - x by norm_num; ring, show (1/2 : ℝ) - y = 0.5 - y by norm_num] at this
  exact clip_lo this

/-- First row: "`t ≥ Tv + (17/81)√((1-T²)(1-v²)) ≥ K + .137u - .408y`, by separate concavity and the corners" -/
theorem row1_chain (h : Str x y u) (ha : ang (0.5 - x) (0.5 - y) ((1 + u) / 2) ≤ Astar + Ggap) :
    (1 + u) / 2 * (0.5 - y) + 17/81 * √((1 - ((1 + u) / 2) ^ 2) * (1 - (0.5 - y) ^ 2)) ≤ 0.5 - x ∧
    11/27 + 0.137 * u - 0.408 * y ≤
      (1 + u) / 2 * (0.5 - y) + 17/81 * √((1 - ((1 + u) / 2) ^ 2) * (1 - (0.5 - y) ^ 2)) := by
  have hb := h.box
  have td := triDots hb
  have e1 : 11/27 - (x - 5/54) = 0.5 - x := by norm_num; ring
  have e2 : (1/2 : ℝ) - y = 0.5 - y := by norm_num
  rw [e1, e2] at td
  rw [AG] at ha
  have a := of_ang_le (by norm_num) (by norm_num) td ha
  have T0 : 0 ≤ 1 - ((1 + u) / 2) ^ 2 := by nlinarith [hb.u0, hb.u1]
  have b := row1_aux (v := 1/2 - y) (T := (1 + u) / 2) (by linarith [h.y1]) (by linarith [h.y0])
    (by linarith [h.u0]) (by linarith [hb.u1])
  rw [← sqrt_mul T0, e2] at b
  rw [mul_comm (1 - (0.5 - y) ^ 2)] at a
  constructor
  · linarith
  · norm_num at b ⊢; linarith
/-- the first-row bound as printed: "`Y = (s+.137u)/.408`" -/
theorem row1_Y (h : Str x y u) (ha : ang (0.5 - x) (0.5 - y) ((1 + u) / 2) ≤ Astar + Ggap) :
    ((x - 5/54) + 0.137 * u) / 0.408 ≤ y := by
  obtain ⟨a, b⟩ := row1_chain h ha
  have := b.trans a
  rw [div_le_iff₀ (by norm_num)]; norm_num at this ⊢; linarith

/-- "If `α₂ ≥ A_*` then `v ≤ Tt + √((1-T²)(1-t²))/3`." -/
theorem row2_start (h : Str x y u) (ha : Astar ≤ ang (0.5 - y) ((1 + u) / 2) (0.5 - x)) :
    0.5 - y ≤ (1 + u) / 2 * (0.5 - x) + √((1 - ((1 + u) / 2) ^ 2) * (1 - (0.5 - x) ^ 2)) / 3 := by
  have td := triDots h.box
  rw [show 11/27 - (x - 5/54) = 0.5 - x by norm_num; ring, show (1/2 : ℝ) - y = 0.5 - y by norm_num] at td
  have := of_le_ang (by norm_num) (by norm_num) td.rot ha
  linarith
/-- "for `t ≤ .24` the right side is at most `√((1+8(.24)²)/9) < K` by Cauchy's inequality" -/
theorem row2_cauchy (h : Dots t v T) (ht : t ≤ 0.24) :
    T * t + √((1 - T ^ 2) * (1 - t ^ 2)) / 3 ≤ √((1 + 8 * 0.24 ^ 2) / 9) ∧
    √((1 + 8 * 0.24 ^ 2) / 9) < 11/27 := by
  have t0 := h.t0; have T0 := h.T0; have T1 := h.T1
  norm_num at t0 T1
  have hT : 0 ≤ 1 - T ^ 2 := by nlinarith
  have ht' : 0 ≤ 1 - t ^ 2 := by norm_num at ht; nlinarith
  constructor
  · apply le_sqrt_of_sq_le
    rw [sqrt_mul hT]
    have a := sq_sqrt hT
    have b := sq_sqrt ht'
    generalize √(1 - T ^ 2) = A at *
    generalize √(1 - t ^ 2) = B at *
    have c : (T * t + A * B / 3) ^ 2 ≤ (T ^ 2 + A ^ 2) * (t ^ 2 + (B / 3) ^ 2) := by
      nlinarith [sq_nonneg (T * (B / 3) - A * t)]
    rw [a, show T ^ 2 + (1 - T ^ 2) = 1 by ring, one_mul, div_pow, b] at c
    have : t ^ 2 ≤ 0.24 ^ 2 := by norm_num at *; nlinarith
    norm_num at *; linarith
  · rw [sqrt_lt' (by norm_num)]; norm_num
/-- "This requires `t > .24`" -/
theorem row2_t (h : Dots t v T) (hv : v ≤ T * t + √((1 - T ^ 2) * (1 - t ^ 2)) / 3) : 0.24 < t := by
  by_contra hn
  obtain ⟨a, b⟩ := row2_cauchy h (not_lt.1 hn)
  linarith [h.v0]
/-- "use `√(1-T²)/3 ≤ .259+.271(.63-T)` by its tangent, and `√(1-t²) ≤ 1-t²/2`, with
`.259(.24)²/2 > .031(.13)`" -/
theorem row2_tools (hT1 : T ≤ 0.63) (ht : t ^ 2 ≤ 1) :
    √(1 - T ^ 2) / 3 ≤ 0.259 + 0.271 * (0.63 - T) ∧ √(1 - t ^ 2) ≤ 1 - t ^ 2 / 2 ∧
    (0.031 * 0.13 : ℝ) < 0.259 * 0.24 ^ 2 / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [div_le_iff₀ (by norm_num), sqrt_le_iff]
    norm_num at hT1
    constructor
    · norm_num; linarith
    · norm_num; nlinarith [sq_nonneg (63/100 - T)]
  · rw [sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg (t ^ 2)]
/-- "For `t > .24` the right side is at most `.63t + .259`." -/
theorem row2_right (h : Dots t v T) (ht : 0.24 < t) :
    T * t + √((1 - T ^ 2) * (1 - t ^ 2)) / 3 ≤ 0.63 * t + 0.259 := by
  have t1 := h.t1; have T0 := h.T0; have T1 := h.T1
  have t2 : t ^ 2 ≤ 1 := by norm_num at ht; nlinarith
  obtain ⟨a, b, -⟩ := row2_tools T1 t2
  have hT : 0 ≤ 1 - T ^ 2 := by norm_num at T1; nlinarith
  rw [sqrt_mul hT]
  have k : √(1 - T ^ 2) / 3 * √(1 - t ^ 2) ≤ (0.259 + 0.271 * (0.63 - T)) * (1 - t ^ 2 / 2) :=
    mul_le_mul a b (sqrt_nonneg _) (by linarith)
  have k4 : 0 ≤ (0.63 - T) * (t - 0.24) := mul_nonneg (by linarith) (by linarith)
  have k5 : 0 ≤ (0.63 - T) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
  have k6 : (0.24 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht.le 2
  norm_num at *
  nlinarith
/-- "This gives the second row.": "`Y = .63x - .074`" -/
theorem row2_Y (h : Str x y u) (ha : Astar ≤ ang (0.5 - y) ((1 + u) / 2) (0.5 - x)) :
    0.63 * x - 0.074 ≤ y := by
  have a := row2_start h ha
  have b := row2_right h.dots (row2_t h.dots a)
  have := a.trans b
  norm_num at this ⊢; linarith

/-- The clipping table: `χ₁ χ₂ | Y`. -/
def IsRow (χ₁ χ₂ : ℚ) (Y : ℝ → ℝ → ℝ) : Prop :=
  (χ₁ = 1 ∧ χ₂ = 1 ∧ Y = fun x u => ((x - 5/54) + 0.137 * u) / 0.408) ∨
  (χ₁ = 0 ∧ χ₂ = 1 ∧ Y = fun x _ => 0.63 * x - 0.074) ∨
  (χ₁ = 0 ∧ χ₂ = 0 ∧ Y = fun _ _ => 0)

theorem clip_abs (α β : ℝ) : |clip β - clip α| ≤ |β - α| := by
  rcases le_total α β with h | h
  · have m : clip α ≤ clip β := by unfold clip Ch9.pos; gcongr
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact clip_lip h
  · have m : clip β ≤ clip α := by unfold clip Ch9.pos; gcongr
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith [clip_lip h]
/-- `∂γ ≤ ∂α` when `∂α ≥ 0` -/
theorem clip_slope {f : ℝ → ℝ} {f' g' σ : ℝ} (hf : HasDerivAt f f' σ)
    (hg : HasDerivAt (fun σ => clip (f σ)) g' σ) (h0 : 0 ≤ f') : g' ≤ f' := by
  have a := (hasDerivAt_iff_tendsto_slope.1 hf).abs
  have b := (hasDerivAt_iff_tendsto_slope.1 hg).abs
  have := le_of_tendsto_of_tendsto' b a fun τ => by
    simp only [slope_def_field, abs_div]
    exact div_le_div_of_nonneg_right (clip_abs _ _) (abs_nonneg _)
  rw [abs_of_nonneg h0] at this
  exact (le_abs_self _).trans this
/-- "`γ₁` is constant" above `A_*+G`, and `γ₂` below `A_*` -/
theorem clip_const {f : ℝ → ℝ} {f' g' σ : ℝ} (hf : HasDerivAt f f' σ)
    (hg : HasDerivAt (fun σ => clip (f σ)) g' σ) (h : Astar + Ggap < f σ ∨ f σ < Astar) : g' = 0 := by
  rcases h with h | h
  · have : (fun σ => clip (f σ)) =ᶠ[nhds σ] fun _ => Ggap :=
      (hf.continuousAt.eventually (lt_mem_nhds h)).mono fun τ hτ => clip_hi (le_of_lt hτ)
    exact hg.unique ((hasDerivAt_const σ Ggap).congr_of_eventuallyEq this)
  · have : (fun σ => clip (f σ)) =ᶠ[nhds σ] fun _ => (0:ℝ) :=
      (hf.continuousAt.eventually (gt_mem_nhds h)).mono fun τ hτ => clip_lo (le_of_lt hτ)
    exact hg.unique ((hasDerivAt_const σ (0:ℝ)).congr_of_eventuallyEq this)

/-- The angles along the diagonal `σ ↦ (x+σ, y+σ)`. -/
noncomputable def al1 (x y u σ : ℝ) : ℝ := ang (0.5 - (x + σ)) (0.5 - (y + σ)) ((1 + u) / 2)
noncomputable def al2 (x y u σ : ℝ) : ℝ := ang (0.5 - (y + σ)) ((1 + u) / 2) (0.5 - (x + σ))
noncomputable def al3 (x y u σ : ℝ) : ℝ := ang ((1 + u) / 2) (0.5 - (x + σ)) (0.5 - (y + σ))
theorem al1_eq (x y u σ : ℝ) : al1 x y u σ = A1 (x - 5/54 + σ) (y + σ) u := by
  unfold al1 A1; congr 1 <;> ring
theorem al2_eq (x y u σ : ℝ) : al2 x y u σ = A2 (x - 5/54 + σ) (y + σ) u := by
  unfold al2 A2; congr 1 <;> ring
theorem al3_eq (x y u σ : ℝ) : al3 x y u σ = A3 (x - 5/54 + σ) (y + σ) u := by
  unfold al3 A3; congr 1 <;> ring
/-- "For `P, Q` of Section 11": `∂α₁ = P`, `∂α₂ = Q`, `∂α₃ = -vP - tQ` with `∂ = ∂ₓ + ∂_y` -/
theorem dal (h : Str x y u) : HasDerivAt (al1 x y u) (Pp x y u) 0 ∧ HasDerivAt (al2 x y u) (Qq x y u) 0 ∧
    HasDerivAt (al3 x y u) (-(0.5 - y) * Pp x y u - (0.5 - x) * Qq x y u) 0 := by
  have hb : Box (x - 5/54 + 0) (y + 0) u := by simpa using h.box
  have a := dA1 0 hb
  have b := dA2 0 hb
  have c := dA3 0 hb
  rw [Pp_eq, Qq_eq]
  simp only [add_zero] at a b c
  refine ⟨a.congr_of_eventuallyEq (Filter.Eventually.of_forall (al1_eq x y u)),
    b.congr_of_eventuallyEq (Filter.Eventually.of_forall (al2_eq x y u)),
    (c.congr_of_eventuallyEq (Filter.Eventually.of_forall (al3_eq x y u))).congr_deriv ?_⟩
  rw [show (0.5 : ℝ) = 1/2 by norm_num]; ring

/-- "Bound `∂γᵢ` by `χᵢ ∂αᵢ` at the first two positions, with `χᵢ ∈ {0,1}`. The following three rows cover the
possibilities and give a lower bound `Y` on `y`." (wherever `γ₁, γ₂` have derivatives `g₁, g₂` along the diagonal) -/
theorem clip_table (h : Str x y u) : ∃ χ₁ χ₂ Y, IsRow χ₁ χ₂ Y ∧ Y x u ≤ y ∧
    ∀ g₁ g₂, HasDerivAt (fun σ => clip (al1 x y u σ)) g₁ 0 → HasDerivAt (fun σ => clip (al2 x y u σ)) g₂ 0 →
      g₁ ≤ χ₁ * Pp x y u ∧ g₂ ≤ χ₂ * Qq x y u := by
  obtain ⟨d1, d2, -⟩ := dal h
  have hP : 0 ≤ Pp x y u := by rw [Pp_eq]; exact (lowP_nn h.box).trans (P_lo h.box)
  have hQ : 0 ≤ Qq x y u := by rw [Qq_eq]; exact (lowQ_nn h.box).trans (Q_lo h.box)
  have z1 : al1 x y u 0 = ang (0.5 - x) (0.5 - y) ((1 + u) / 2) := by unfold al1; simp
  have z2 : al2 x y u 0 = ang (0.5 - y) ((1 + u) / 2) (0.5 - x) := by unfold al2; simp
  rcases le_or_gt (al1 x y u 0) (Astar + Ggap) with g | g
  · refine ⟨1, 1, _, Or.inl ⟨rfl, rfl, rfl⟩, row1_Y h (z1 ▸ g), fun g₁ g₂ h1 h2 => ?_⟩
    simpa using ⟨clip_slope d1 h1 hP, clip_slope d2 h2 hQ⟩
  rcases le_or_gt Astar (al2 x y u 0) with g' | g'
  · refine ⟨0, 1, _, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), row2_Y h (z2 ▸ g'), fun g₁ g₂ h1 h2 => ?_⟩
    simpa using ⟨(clip_const d1 h1 (Or.inl g)).le, clip_slope d2 h2 hQ⟩
  · refine ⟨0, 0, _, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), h.y0, fun g₁ g₂ h1 h2 => ?_⟩
    simpa using ⟨(clip_const d1 h1 (Or.inl g)).le, (clip_const d2 h2 (Or.inr g')).le⟩

/-! ### The edge -/

/-- "Only side 1 can have an angular edge term." -/
theorem edge_only_side1 (h : Str x y u) : edgeT (sqDots x y u) 1 = 0 ∧ edgeT (sqDots x y u) 2 = 0 ∧
    edgeT (sqDots x y u) 0 = -((x - 5/54) ^ 2 * ((1 - (1 + u) / 2) - (x - y)) /
      √(2 * (1 - (1 + u) / 2) * (0.5 + x) * (0.5 + y))) := by
  have e1 : (0.5 - (0.5 - y) - 5/54 : ℝ) ≤ 0 := by linarith [h.y1]
  have e2 : (0.5 - (1 + u) / 2 - 5/54 : ℝ) ≤ 0 := by have := h.u0; norm_num; linarith
  have e0 : (0.5 - (0.5 - x) - 5/54 : ℝ) = x - 5/54 := by ring
  have p0 : 0 ≤ x - 5/54 := by linarith [h.x0]
  refine ⟨?_, ?_, ?_⟩
  · unfold edgeT Ch9.pos
    simp only [sqDots, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [max_eq_right e1]; simp
  · unfold edgeT Ch9.pos
    simp only [sqDots, Matrix.cons_val]
    rw [max_eq_right e2]; simp
  · unfold edgeT Ch9.pos
    simp only [sqDots, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add]
    rw [e0, max_eq_left p0]
    congr 3
    · ring
    · ring

/-- the factor of "`-A₁s` times `(a-d)/√(2a(.5+x)(.5+y)) (2 - (s/2)(1/(.5+x)+1/(.5+y)))`" -/
noncomputable def facP (x y u : ℝ) : ℝ :=
  ((1 - (1 + u) / 2) - (x - y)) / √(2 * (1 - (1 + u) / 2) * (0.5 + x) * (0.5 + y)) *
    (2 - (x - 5/54) / 2 * (1 / (0.5 + x) + 1 / (0.5 + y)))
theorem fac_alg {B J q a s : ℝ} (hB : 0 < B) (hJ : 0 < J) (hq : 0 < q) :
    a / q * (2 - s / 2 * (1 / J + 1 / B)) = a * (4 * B * J - s * (B + J)) / (2 * B * J * q) := by
  field_simp; ring
theorem facP_eq (h : Str x y u) : facP x y u = fac (x - 5/54) y u := by
  have hB : 0 < 1/2 + y := by linarith [h.y0]
  have hJ : 0 < 1/2 + x := by linarith [h.x0]
  have e : 2 * (1 - (1 + u) / 2) * (0.5 + x) * (0.5 + y) = fX (x - 5/54) y u := by unfold fX; norm_num; ring
  unfold facP
  rw [e, show (0.5 : ℝ) = 1/2 by norm_num, fac_alg hB hJ (sqrt_pos.2 (fX_pos h.box))]
  unfold fac fr
  rw [show 5/54 + (x - 5/54) = x by ring, show 1/2 * (1 - u) - x + y = 1 - (1 + u) / 2 - (x - y) by ring]

/-- "Its derivative is `-A₁s` times" the factor: derivative of `A₁` times the edge term along the diagonal. -/
theorem edge_derivative (h : Str x y u) (hx : 5/54 < x) (A₁ : ℝ) :
    HasDerivAt (fun σ => A₁ * edgeT (sqDots (x + σ) (y + σ) u) 0) (-A₁ * (x - 5/54) * facP x y u) 0 := by
  have hb : Box (x - 5/54 + 0) (y + 0) u := by simpa using h.box
  have d := (dEd 0 hb).const_mul (-A₁)
  rw [facP_eq h]
  simp only [add_zero] at d
  refine (d.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  have : ∀ᶠ σ in nhds (0:ℝ), 5/54 < x + σ :=
    (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by simpa using hx))
  refine this.mono fun σ hσ => ?_
  have e0 : (0.5 - (0.5 - (x + σ)) - 5/54 : ℝ) = x + σ - 5/54 := by ring
  simp only [edgeT, Ch9.pos, sqDots, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add]
  rw [e0, max_eq_left (by linarith)]
  unfold Ed fr fX
  rw [show 2 * ((1 - (0.5 - (x + σ))) * (1 - (0.5 - (y + σ))) * (1 - (1 + u) / 2)) =
      (1 - u) * (1/2 + (y + σ)) * (1/2 + (5/54 + (x - 5/54 + σ))) by norm_num; ring,
    show (1 + (0.5 - (x + σ)) - (0.5 - (y + σ)) - (1 + u) / 2) =
      1/2 * (1 - u) - (5/54 + (x - 5/54 + σ)) + (y + σ) by norm_num; ring]
  ring

/-- "`C = 2 - s/(2j) - s/(2b) > 1`", "`d-a < .34` and `s/b < 1.23`", with `b = .5+y`, `j = .5+x` -/
theorem edge_consts (h : Str x y u) :
    1 < 2 - (x - 5/54) / (2 * (0.5 + x)) - (x - 5/54) / (2 * (0.5 + y)) ∧
    (x - y) - (1 - (1 + u) / 2) < 0.34 ∧ (x - 5/54) / (0.5 + y) < 1.23 := by
  have x0 := h.x0; have x1 := h.x1; have y0 := h.y0; have u1 := h.u1
  have hB : (0:ℝ) < 0.5 + y := by norm_num; linarith
  have hJ : (0:ℝ) < 0.5 + x := by norm_num; linarith
  have c : (x - 5/54) / (0.5 + y) < 1.23 := by rw [div_lt_iff₀ hB]; norm_num at *; linarith
  refine ⟨?_, by norm_num at *; linarith, c⟩
  have a : (x - 5/54) / (2 * (0.5 + x)) < 0.3 := by rw [div_lt_iff₀ (by positivity)]; norm_num at *; linarith
  have b : (x - 5/54) / (2 * (0.5 + y)) = (x - 5/54) / (0.5 + y) / 2 := by field_simp
  rw [b]; norm_num at *; linarith

/-- "This factor increases with `y` at fixed `x`. Indeed ... the derivative has the sign of
`C(2b-a+d) + (a-d)s/b`. For `a-d<0` use `2bC > (d-a)s/b`." -/
theorem edge_increases (h : Str x y u) :
    let a := 1 - (1 + u) / 2; let d := x - y; let b := 0.5 + y; let j := 0.5 + x; let s := x - 5/54
    let C := 2 - s / (2 * j) - s / (2 * b)
    HasDerivAt (fun y => facP x y u) (1 / (2 * b * √(2 * a * j * b)) * (C * (2 * b - a + d) + (a - d) * s / b)) y ∧
    0 < 1 / (2 * b * √(2 * a * j * b)) ∧ (d - a) * s / b < 2 * b * C ∧
    0 < C * (2 * b - a + d) + (a - d) * s / b := by
  intro a d b j s C
  obtain ⟨c1, c2, c3⟩ := edge_consts h
  have hb : 0 < b := by have := h.y0; simp only [b]; norm_num; linarith
  have hb2 : 0.5 ≤ b := by have := h.y0; simp only [b]; linarith
  have hj : 0 < j := by have := h.x0; simp only [j]; norm_num; linarith
  have ha : 0 < a := by have := h.box.u1; simp only [a]; linarith
  have hs : 0 ≤ s := by have := h.x0; simp only [s]; linarith
  have hC : 1 < C := c1
  have hda : d - a < 0.34 := c2
  have hsb : s / b < 1.23 := c3
  have sb0 : 0 ≤ s / b := by positivity
  have hq : 0 < √(2 * a * j * b) := sqrt_pos.2 (by positivity)
  have k1 : (d - a) * s / b < 2 * b * C := by
    rw [mul_div_assoc]
    rcases le_total (d - a) 0 with g | g
    · have : (d - a) * (s / b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg g sb0
      have : 0 < 2 * b * C := by positivity
      linarith
    · have k2 : (d - a) * (s / b) ≤ 0.34 * 1.23 := mul_le_mul hda.le hsb.le sb0 (by norm_num)
      have : 0.5 * 1 ≤ b * C := mul_le_mul hb2 hC.le (by norm_num) hb.le
      norm_num at *; linarith
  refine ⟨?_, by positivity, k1, ?_⟩
  · have e1 : HasDerivAt (fun y : ℝ => 0.5 + y) 1 y := (hasDerivAt_id y).const_add _
    have d0 : HasDerivAt (fun y => a - (x - y)) 1 y := by
      have := ((hasDerivAt_id y).const_sub x).const_sub a
      simpa using this
    have d1 : HasDerivAt (fun y => 2 * a * j * (0.5 + y)) (2 * a * j) y := by simpa using e1.const_mul (2 * a * j)
    have d2 := d1.sqrt (by positivity : 2 * a * j * (0.5 + y) ≠ 0)
    have d3 : HasDerivAt (fun y => 2 - s / 2 * (1 / j + 1 / (0.5 + y))) (s / 2 * (1 / b ^ 2)) y := by
      have := (((e1.inv hb.ne').const_add (1 / j)).const_mul (s / 2)).const_sub 2
      simp only [one_div] at this ⊢
      refine this.congr_deriv ?_
      change -(s / 2 * (-1 / b ^ 2)) = _
      ring
    refine ((d0.div d2 hq.ne').mul d3).congr_deriv ?_
    have hq2 : √(2 * a * j * b) ^ 2 = 2 * a * j * b := sq_sqrt (by positivity)
    change (1 * √(2 * a * j * b) - (a - d) * (2 * a * j / (2 * √(2 * a * j * b)))) / √(2 * a * j * b) ^ 2 *
      (2 - s / 2 * (1 / j + 1 / b)) + (a - d) / √(2 * a * j * b) * (s / 2 * (1 / b ^ 2)) =
      1 / (2 * b * √(2 * a * j * b)) * ((2 - s / (2 * j) - s / (2 * b)) * (2 * b - a + d) + (a - d) * s / b)
    have e : 2 * a * j = √(2 * a * j * b) ^ 2 / b := by rw [hq2]; field_simp
    generalize √(2 * a * j * b) = q at *
    rw [e]
    field_simp
    ring
  · have : C * (2 * b - a + d) + (a - d) * s / b = 2 * b * C + C * (d - a) - (d - a) * s / b := by ring
    rw [this]
    rcases le_total (d - a) 0 with g | g
    · -- `a - d ≥ 0`: here `a - d < 2b`
      have m0 : 0 ≤ (a - d) * (s / b) := mul_nonneg (by linarith) sb0
      have m1 : 0 < C * (2 * b - (a - d)) := by
        refine mul_pos (by linarith) ?_
        have := h.x0; have := h.y1; have := h.y0; have := h.u0
        simp only [a, b, d]; norm_num; linarith
      rw [mul_div_assoc]; nlinarith
    · have : 0 ≤ C * (d - a) := mul_nonneg (by linarith) g
      linarith

/-- "At `y=k` the factor becomes `(a-s)/√a V(s)`, `V(s) = (2-(s/2)(1/c+1/(c+s)))/√(2c(c+s))`." -/
theorem V_def (s : ℝ) : V s = (2 - s / 2 * (1 / (16/27) + 1 / (16/27 + s))) / √(2 * (16/27) * (16/27 + s)) := rfl
theorem factor_at_k (h : Str x y u) : facP x (5/54) u =
    ((1 - (1 + u) / 2) - (x - 5/54)) / √(1 - (1 + u) / 2) * V (x - 5/54) := by
  have ha : 0 < 1 - (1 + u) / 2 := by have := h.box.u1; linarith
  unfold facP V
  rw [show (0.5 + x : ℝ) = 16/27 + (x - 5/54) by norm_num; ring, show (0.5 + 5/54 : ℝ) = 16/27 by norm_num,
    show 2 * (1 - (1 + u) / 2) * (16/27 + (x - 5/54)) * (16/27) =
      (1 - (1 + u) / 2) * (2 * (16/27) * (16/27 + (x - 5/54))) by ring, sqrt_mul ha.le,
    add_comm (1 / (16/27 + (x - 5/54)))]
  rw [div_mul_div_comm, div_mul_eq_mul_div]

/-- "`L = (.37-s)/√.37 + (.26-u)(.37+s)/(4(.37)^{3/2})`" -/
theorem L_def (s u : ℝ) : L s u = (0.37 - s) / √0.37 + (0.26 - u) * (0.37 + s) / (4 * 0.37 ^ (3/2 : ℝ)) := by
  unfold L
  rw [show (0.37 : ℝ) ^ (3/2 : ℝ) = √0.37 ^ 3 by
    rw [show (3/2 : ℝ) = 1/2 * (3:ℕ) by norm_num, rpow_mul (by norm_num), ← sqrt_eq_rpow, rpow_natCast]]
/-- "Replace `(a-s)/√a` by its upper tangent in `a` at `.37`, namely `L`": it is an upper bound, and
it is the tangent line. -/
theorem L_upper {s : ℝ} (hs : 0 ≤ s) (hu : u ≤ 0.26) :
    ((1 - (1 + u) / 2) - s) / √(1 - (1 + u) / 2) ≤ L s u := by
  have := tan_L (u := u) hs (by norm_num at hu; linarith)
  rwa [show (1 - u) / 2 = 1 - (1 + u) / 2 by ring] at this
theorem L_tangent (s : ℝ) : ∃ m, HasDerivAt (fun a : ℝ => (a - s) / √a) m 0.37 ∧
    ∀ u, L s u = (0.37 - s) / √0.37 + ((1 - (1 + u) / 2) - 0.37) * m := by
  have h0 : 0 < √(0.37 : ℝ) := sqrt_pos.2 (by norm_num)
  have e0 : √(0.37 : ℝ) ^ 2 = 0.37 := sq_sqrt (by norm_num)
  refine ⟨_, ((hasDerivAt_id (0.37:ℝ)).sub_const s).div (hasDerivAt_sqrt (by norm_num)) h0.ne', fun u => ?_⟩
  unfold L
  simp only [id]
  have k : (0.26 - u) = 2 * ((1 - (1 + u) / 2) - 0.37) := by ring
  rw [k]
  generalize (1 - (1 + u) / 2) - 0.37 = δ
  congr 1
  have : (0.37 : ℝ) = √0.37 ^ 2 := e0.symm
  generalize √(0.37 : ℝ) = r at *
  rw [this]; field_simp; ring
/-- "Indeed `L` has positive intercept and negative slope" -/
theorem L_affine (h0 : 0 ≤ u) (h1 : u ≤ 0.26) : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ s, L s u = α - β * s := by
  have r0 : 0 < √(0.37 : ℝ) := sqrt_pos.2 (by norm_num)
  have e0 : √(0.37 : ℝ) ^ 2 = 0.37 := sq_sqrt (by norm_num)
  have g : 0 ≤ 0.26 - u := by linarith
  refine ⟨0.37 / √0.37 + (0.26 - u) * 0.37 / (4 * √0.37 ^ 3), (4 * 0.37 - (0.26 - u)) / (4 * √0.37 ^ 3),
    by positivity, div_pos (by norm_num; linarith) (by positivity), fun s => ?_⟩
  unfold L
  have : (0.37 : ℝ) = √0.37 ^ 2 := e0.symm
  generalize √(0.37 : ℝ) = r at *
  rw [this]; field_simp; ring

/-- `4(c+s)^{-1/2} + c(c+s)^{-3/2} - (c+s)^{1/2}/c` -/
noncomputable def Vx (s : ℝ) : ℝ := 4 * (16/27 + s) ^ (-1/2 : ℝ) + 16/27 * (16/27 + s) ^ (-3/2 : ℝ)
  - (16/27 + s) ^ (1/2 : ℝ) / (16/27)
/-- "expand `V` up to a positive factor as `4(c+s)^{-1/2}+c(c+s)^{-3/2}-(c+s)^{1/2}/c`" -/
theorem V_expand : ∃ κ : ℝ, 0 < κ ∧ ∀ s, 0 ≤ s → V s = κ * Vx s := by
  have hk : 0 < √(2 * (16/27) : ℝ) := sqrt_pos.2 (by norm_num)
  refine ⟨1 / (2 * √(2 * (16/27))), by positivity, fun s hs => ?_⟩
  have w0 : 0 < 16/27 + s := by linarith
  have hr := sqrt_pos.2 w0
  rw [V_eq hs]
  have a1 : (16/27 + s) ^ (-1/2 : ℝ) = 1 / √(16/27 + s) := by
    rw [show (-1/2 : ℝ) = -(1/2) by norm_num, rpow_neg w0.le, ← sqrt_eq_rpow, one_div]
  have a2 : (16/27 + s) ^ (-3/2 : ℝ) = 1 / √(16/27 + s) ^ 3 := by
    rw [show (-3/2 : ℝ) = -(1/2 * (3:ℕ)) by norm_num, rpow_neg w0.le, rpow_mul w0.le, ← sqrt_eq_rpow, rpow_natCast,
      one_div]
  have a3 : (16/27 + s) ^ (1/2 : ℝ) = √(16/27 + s) := (sqrt_eq_rpow _).symm
  unfold Vx W
  rw [a1, a2, a3]
  generalize √(16/27 + s) = r at *
  field_simp
/-- "`V'' ≥ 0`, `(sV)'' ≤ 0`" (for `V` up to the positive factor), on `s > -c` -/
theorem V_second : ∃ V₁ V₂ W₁ W₂ : ℝ → ℝ, ∀ s, -(16/27) < s →
    HasDerivAt Vx (V₁ s) s ∧ HasDerivAt V₁ (V₂ s) s ∧ 0 ≤ V₂ s ∧
    HasDerivAt (fun s => s * Vx s) (W₁ s) s ∧ HasDerivAt W₁ (W₂ s) s ∧ W₂ s ≤ 0 := by
  have pw : ∀ (e s : ℝ), -(16/27) < s →
      HasDerivAt (fun s => (16/27 + s) ^ e) (e * (16/27 + s) ^ (e - 1)) s := fun e s hs => by
    have := ((hasDerivAt_id s).const_add (16/27)).rpow_const (p := e) (Or.inl (by simp only [id]; linarith))
    simpa using this
  refine ⟨fun s => 4 * (-1/2 * (16/27 + s) ^ (-1/2 - 1 : ℝ)) + 16/27 * (-3/2 * (16/27 + s) ^ (-3/2 - 1 : ℝ))
      - 1/2 * (16/27 + s) ^ (1/2 - 1 : ℝ) / (16/27),
    fun s => 4 * (-1/2 * ((-1/2 - 1) * (16/27 + s) ^ (-1/2 - 1 - 1 : ℝ)))
      + 16/27 * (-3/2 * ((-3/2 - 1) * (16/27 + s) ^ (-3/2 - 1 - 1 : ℝ)))
      - 1/2 * ((1/2 - 1) * (16/27 + s) ^ (1/2 - 1 - 1 : ℝ)) / (16/27),
    fun s => 5 * (1/2 * (16/27 + s) ^ (1/2 - 1 : ℝ)) - 3 * (16/27) * (-1/2 * (16/27 + s) ^ (-1/2 - 1 : ℝ))
      - (16/27) ^ 2 * (-3/2 * (16/27 + s) ^ (-3/2 - 1 : ℝ)) - 3/2 * (16/27 + s) ^ (3/2 - 1 : ℝ) / (16/27),
    fun s => 5 * (1/2 * ((1/2 - 1) * (16/27 + s) ^ (1/2 - 1 - 1 : ℝ)))
      - 3 * (16/27) * (-1/2 * ((-1/2 - 1) * (16/27 + s) ^ (-1/2 - 1 - 1 : ℝ)))
      - (16/27) ^ 2 * (-3/2 * ((-3/2 - 1) * (16/27 + s) ^ (-3/2 - 1 - 1 : ℝ)))
      - 3/2 * ((3/2 - 1) * (16/27 + s) ^ (3/2 - 1 - 1 : ℝ)) / (16/27), fun s hs => ?_⟩
  have w0 : 0 < 16/27 + s := by linarith
  have P : ∀ e : ℝ, 0 < (16/27 + s) ^ e := fun e => rpow_pos_of_pos w0 e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((pw _ s hs).const_mul 4).add ((pw _ s hs).const_mul (16/27))).sub ((pw _ s hs).div_const _)
  · exact ((((pw _ s hs).const_mul _).const_mul 4).add (((pw _ s hs).const_mul _).const_mul (16/27))).sub
      (((pw _ s hs).const_mul _).div_const _)
  · have a := P (-1/2 - 1 - 1); have b := P (-3/2 - 1 - 1); have c := P (1/2 - 1 - 1)
    norm_num at a b c ⊢; linarith
  · have d := (((pw (1/2) s hs).const_mul 5).sub ((pw (-1/2) s hs).const_mul (3 * (16/27)))).sub
      ((pw (-3/2) s hs).const_mul ((16/27) ^ 2)) |>.sub ((pw (3/2) s hs).div_const (16/27))
    refine d.congr_of_eventuallyEq ?_
    refine (lt_mem_nhds hs).mono fun σ hσ => ?_
    have w1 : 0 < 16/27 + σ := by linarith
    have r1 : (16/27 + σ) ^ (1/2 : ℝ) = (16/27 + σ) ^ (-1/2 : ℝ) * (16/27 + σ) := by
      rw [← rpow_add_one w1.ne']; norm_num
    have r2 : (16/27 + σ) ^ (-1/2 : ℝ) = (16/27 + σ) ^ (-3/2 : ℝ) * (16/27 + σ) := by
      rw [← rpow_add_one w1.ne']; norm_num
    have r3 : (16/27 + σ) ^ (3/2 : ℝ) = (16/27 + σ) ^ (1/2 : ℝ) * (16/27 + σ) := by
      rw [← rpow_add_one w1.ne']; norm_num
    simp only [Pi.sub_apply]
    unfold Vx
    rw [r3, r1, r2]; ring
  · exact ((((pw _ s hs).const_mul _).const_mul 5).sub (((pw _ s hs).const_mul _).const_mul (3 * (16/27)))).sub
      (((pw _ s hs).const_mul _).const_mul ((16/27) ^ 2)) |>.sub (((pw _ s hs).const_mul _).div_const (16/27))
  · have a := P (-1/2 - 1 - 1); have b := P (-3/2 - 1 - 1); have c := P (1/2 - 1 - 1); have e := P (3/2 - 1 - 1)
    norm_num at a b c e ⊢; linarith
/-- "use `s < 4c`"; there also `V > 0` -/
theorem s_lt (h : Str x y u) : x - 5/54 < 4 * (16/27) ∧ 0 < Vx (x - 5/54) := by
  have := h.box.s1; have := h.box.s0
  have hs : x - 5/54 < 4 * (16/27) := by linarith
  refine ⟨hs, ?_⟩
  have w : 0 < 16/27 + (x - 5/54) := by linarith
  have a := rpow_pos_of_pos w (-1/2); have b := rpow_pos_of_pos w (-3/2)
  have r1 : (16/27 + (x - 5/54)) ^ (1/2 : ℝ) = (16/27 + (x - 5/54)) ^ (-1/2 : ℝ) * (16/27 + (x - 5/54)) := by
    rw [← rpow_add_one w.ne']; norm_num
  unfold Vx
  rw [r1]
  have : (16/27 + (x - 5/54)) ^ (-1/2 : ℝ) * (16/27 + (x - 5/54)) / (16/27) ≤
      (16/27 + (x - 5/54)) ^ (-1/2 : ℝ) * 4 := by
    rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ a.le
    rw [div_le_iff₀ (by norm_num)]; linarith
  have : 0 < 16/27 * (16/27 + (x - 5/54)) ^ (-3/2 : ℝ) := by positivity
  linarith
/-- "The product `LV` is convex in `s`." -/
theorem LV_convex (h0 : 0 ≤ u) (h1 : u ≤ 0.26) : ConvexOn ℝ (Set.Ici 0) (fun s => L s u * V s) := by
  obtain ⟨α, β, ha, hb, hL⟩ := L_affine h0 h1
  obtain ⟨κ, hk, hV⟩ := V_expand
  obtain ⟨V₁, V₂, W₁, W₂, H⟩ := V_second
  have m : ∀ s ∈ Set.Ici (0:ℝ), -(16/27) < s := fun s hs => by have := Set.mem_Ici.1 hs; linarith
  have key : ConvexOn ℝ (Set.Ici 0) (fun s => κ * (α * Vx s - β * (s * Vx s))) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) (f' := fun s => κ * (α * V₁ s - β * W₁ s))
      (f'' := fun s => κ * (α * V₂ s - β * W₂ s)) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨a, -, -, d, -⟩ := H s (m s hs)
      exact (((a.const_mul α).sub (d.const_mul β)).const_mul κ).continuousAt.continuousWithinAt
    all_goals obtain ⟨a, b, c, d, e, f⟩ := H s (m s (interior_subset hs))
    · exact (((a.const_mul α).sub (d.const_mul β)).const_mul κ).hasDerivWithinAt
    · exact (((b.const_mul α).sub (e.const_mul β)).const_mul κ).hasDerivWithinAt
    · have := mul_nonneg ha.le c
      have := mul_nonneg hb.le (neg_nonneg.2 f)
      exact mul_nonneg hk.le (by linarith)
  refine key.congr fun s hs => ?_
  dsimp only
  rw [hL, hV s hs]; ring

/-- lower side of the rounding, by squaring -/
theorem lt_frac {N M B : ℝ} (hM : 0 < M) (h : (0 ≤ B ∧ 0 < N ∧ B ^ 2 * M < N ^ 2) ∨ (B < 0 ∧ N ^ 2 < B ^ 2 * M)) :
    B < N / √M := by
  have hs := sqrt_pos.2 hM
  have e := sq_sqrt hM.le
  rw [lt_div_iff₀ hs]
  rcases h with ⟨h0, h1, h⟩ | ⟨h0, h⟩
  · exact lt_of_pow_lt_pow_left₀ 2 h1.le (by rw [mul_pow, e]; exact h)
  · have : -N < -B * √M := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) hs.le) (by
      rw [mul_pow, e]; linarith)
    linarith
/-- The table, "in thousandths rounded up by squaring". Columns `s = 0, .19, .615`, rows `u = 0, .26`. -/
theorem edge_table :
    (⌈1000 * (L 0 0 * V 0)⌉ = 1707 ∧ ⌈1000 * (L 0.19 0 * V 0.19)⌉ = 817 ∧
      ⌈1000 * (L 0.615 0 * V 0.615)⌉ = -121) ∧
    (⌈1000 * (L 0 0.26 * V 0)⌉ = 1452 ∧ ⌈1000 * (L 0.19 0.26 * V 0.19)⌉ = 528 ∧
      ⌈1000 * (L 0.615 0.26 * V 0.615)⌉ = -412) := by
  obtain ⟨a, b, c, d, e, f⟩ := tab
  have l1 : 1.706 < L 0 0 * V 0 := by rw [LV_eq]; apply lt_frac (by norm_num); norm_num
  have l2 : 0.816 < L 0.19 0 * V 0.19 := by rw [LV_eq]; apply lt_frac (by norm_num); norm_num
  have l3 : -0.122 < L 0.615 0 * V 0.615 := by rw [LV_eq]; apply lt_frac (by norm_num); norm_num
  have l4 : 1.451 < L 0 0.26 * V 0 := by rw [LV_eq]; apply lt_frac (by norm_num); norm_num
  have l5 : 0.527 < L 0.19 0.26 * V 0.19 := by rw [LV_eq]; apply lt_frac (by norm_num); norm_num
  have l6 : -0.413 < L 0.615 0.26 * V 0.615 := by rw [LV_eq]; apply lt_frac (by norm_num); norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rw [Int.ceil_eq_iff] <;> push_cast <;> constructor <;> linarith

/-- `B`: "linear interpolation in `u` and then between consecutive columns" of the table -/
noncomputable def Bint (s u : ℝ) : ℝ :=
  let r := fun e₀ e₁ : ℝ => (1 - u / 0.26) * e₀ + u / 0.26 * e₁
  if s ≤ 0.19 then (1 - s / 0.19) * r 1.707 1.452 + s / 0.19 * r 0.817 0.528
  else (1 - (s - 0.19) / (0.615 - 0.19)) * r 0.817 0.528 + (s - 0.19) / (0.615 - 0.19) * r (-0.121) (-0.412)
theorem Bint_lo {s : ℝ} (hs : s ≤ 0.19) (y u : ℝ) : Bint s u = Bt0.val s y u := by
  unfold Bint Bt0; rw [ite_eq_left hs]; pgoal; push_cast; ring
theorem Bint_hi {s : ℝ} (hs : 0.19 ≤ s) (y u : ℝ) : Bint s u = Bt1.val s y u := by
  rcases hs.eq_or_lt with rfl | h
  · unfold Bint Bt1; rw [ite_eq_left le_rfl]; pgoal; push_cast; ring
  · unfold Bint Bt1; rw [ite_eq_right (not_le.2 h)]; pgoal; push_cast; ring
/-- "Thus an upper bound `B` is obtained" for the edge factor. -/
theorem factor_le_B (h : Str x y u) : facP x y u ≤ L (x - 5/54) u * V (x - 5/54) ∧ facP x y u ≤ Bint (x - 5/54) u := by
  rw [facP_eq h]
  refine ⟨fac_le h.box, ?_⟩
  rcases le_total (x - 5/54) 0.19 with g | g
  · rw [Bint_lo g y u]; exact edge0 h.box (by norm_num at g ⊢; exact g)
  · rw [Bint_hi g y u]; exact edge1 h.box (by norm_num at g ⊢; exact g)

/-! ### A quadratic test -/

/-- "Set `U=w₁-χ₁g₁-w₃/2`, `V=w₂-χ₂g₂-Kw₃`, and `lᵢ=sᵢ+χᵢmᵢ`." -/
def UU (d : SD) (χ₁ : ℚ) : ℚ := d.w₁ - χ₁ * d.g₁ - d.w₃ / 2
def VV (d : SD) (χ₂ : ℚ) : ℚ := d.w₂ - χ₂ * d.g₂ - 11/27 * d.w₃
def l1 (d : SD) (χ₁ : ℚ) : ℚ := d.s₁ + χ₁ * d.m₁
def l2 (d : SD) (χ₂ : ℚ) : ℚ := d.s₂ + χ₂ * d.m₂
/-- The right side of the displayed lower bound for `∂R`. -/
noncomputable def low (d : SD) (χ₁ χ₂ : ℚ) (Y : ℝ → ℝ → ℝ) (x u : ℝ) : ℝ :=
  min (UU d χ₁ * pl x u) (1.2 * UU d χ₁) + min (VV d χ₂ * ql x u) (1.2 * VV d χ₂)
    + d.w₃ * (Y x u * pl x u + (x - 5/54) * ql x u)
    + u * min (d.L₂ + l1 d χ₁ * pl x u) (d.L₁ + l2 d χ₂ * ql x u)
    + d.D₁ + d.D₂ + d.E₁ + 2 * d.H₁ * (x - 5/54) - d.A * (x - 5/54) * Bint (x - 5/54) u

/-- "Using `yP ≥ yp ≥ Yp`" -/
theorem yP_chain (h : Str x y u) {Y : ℝ} (hY : Y ≤ y) : y * pl x u ≤ y * Pp x y u ∧ Y * pl x u ≤ y * pl x u := by
  have p0 : 0 ≤ pl x u := by rw [pl_eq]; exact lowP_nn h.box
  exact ⟨mul_le_mul_of_nonneg_left (eq16_1P h).1 h.y0, mul_le_mul_of_nonneg_right hY p0⟩

/-- the score along the diagonal, the lift at the first (`l = true`) or second position -/
noncomputable def Rd (a b c : Lab) (l : Bool) (x y u σ : ℝ) : ℝ :=
  score (face a b c) (sqDots (x + σ) (y + σ) u) (if l then sqLift u else sqLift' u)

/-- inside the strip -/
structure Inn (x y u : ℝ) : Prop where
  x0 : 5/54 < x
  x1 : x < 0.707
  y0 : 0 < y
  y1 : y < 5/54
  u0 : 0 ≤ u
  u1 : u ≤ 0.26
theorem Inn.str (h : Inn x y u) : Str x y u := ⟨h.x0.le, h.x1.le, h.y0.le, h.y1.le, h.u0, h.u1⟩
theorem Inn.near (h : Inn x y u) : ∀ᶠ σ in nhds (0:ℝ), Str (x + σ) (y + σ) u := by
  have c : ∀ z : ℝ, ContinuousAt (fun σ : ℝ => z + σ) 0 := fun z => continuousAt_const.add continuousAt_id
  filter_upwards [(c x).eventually (lt_mem_nhds (by simpa using h.x0)), (c x).eventually (gt_mem_nhds (by simpa using h.x1)),
    (c y).eventually (lt_mem_nhds (by simpa using h.y0)), (c y).eventually (gt_mem_nhds (by simpa using h.y1))]
    with σ a b c d using ⟨a.le, b.le, c.le, d.le, h.u0, h.u1⟩

/-- The score is, up to a constant, `PhiF` (angles, edge, transfers) less the two credits. -/
theorem Rd_form (a b c : Lab) (l : Bool) (u : ℝ) : ∃ C : ℝ, ∀ x y σ : ℝ, Str (x + σ) (y + σ) u →
    Rd a b c l x y u σ = C + PhiF (sd a b c) 0 0 l (x - 5/54 + σ) (y + σ) u
      - ((sd a b c).g₁ - (sd a b c).m₁ * (if l then u else 0)) * clip (al1 x y u σ)
      - ((sd a b c).g₂ - (sd a b c).m₂ * (if l then 0 else u)) * clip (al2 x y u σ) := by
  obtain ⟨C, hC⟩ := score_form a b c l u
  refine ⟨C, fun x y σ h => ?_⟩
  have := hC (x - 5/54 + σ) (y + σ) (by have := h.box; rwa [show x + σ - 5/54 = x - 5/54 + σ by ring] at this)
  rw [show 5/54 + (x - 5/54 + σ) = x + σ by ring] at this
  unfold Rd; rw [this, al1_eq, al2_eq]; unfold Psi; ring

/-- the lower bound for the derivative with the credits charged by `χ` -/
theorem dPhi_low (a b c : Lab) (l : Bool) (h : Str x y u) {χ₁ χ₂ : ℚ} {Y : ℝ → ℝ → ℝ} (c1 : 0 ≤ χ₁) (c2 : 0 ≤ χ₂)
    (hY : Y x u ≤ y) : low (sd a b c) χ₁ χ₂ Y x u ≤ dPhi (sd a b c) χ₁ χ₂ l (x - 5/54) y u := by
  have sg := signs a b c
  dsimp only at sg
  generalize sd a b c = d at *
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -⟩ := sg
  have G1 : (0:ℝ) ≤ d.w₃ := by exact_mod_cast g1
  have G6 : (0:ℝ) ≤ d.A := by exact_mod_cast g6
  have L1 : (0:ℝ) ≤ l1 d χ₁ := by
    have : 0 ≤ l1 d χ₁ := by unfold l1; positivity
    exact_mod_cast this
  have L2 : (0:ℝ) ≤ l2 d χ₂ := by
    have : 0 ≤ l2 d χ₂ := by unfold l2; positivity
    exact_mod_cast this
  obtain ⟨p1, p2⟩ := eq16_1P h
  obtain ⟨q1, q2⟩ := eq16_1Q h
  obtain ⟨y1, y2⟩ := yP_chain h hY
  have s0 : 0 ≤ x - 5/54 := h.box.s0
  have aux : ∀ W r R : ℝ, r ≤ R → R ≤ 1.2 → min (W * r) (1.2 * W) ≤ W * R := fun W r R h1 h2 => by
    rcases le_total 0 W with g | g
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 g)
    · exact (min_le_right _ _).trans (by nlinarith)
  have hU := aux (UU d χ₁) _ _ p1 p2
  have hV := aux (VV d χ₂) _ _ q1 q2
  have h3 : (d.w₃ : ℝ) * (Y x u * pl x u + (x - 5/54) * ql x u) ≤ d.w₃ * (y * Pp x y u + (x - 5/54) * Qq x y u) :=
    mul_le_mul_of_nonneg_left (add_le_add (y2.trans y1) (mul_le_mul_of_nonneg_left q1 s0)) G1
  have h4 : (d.A : ℝ) * (x - 5/54) * fac (x - 5/54) y u ≤ d.A * (x - 5/54) * Bint (x - 5/54) u := by
    rw [← facP_eq h]; exact mul_le_mul_of_nonneg_left (factor_le_B h).2 (mul_nonneg G6 s0)
  have u0 := h.u0
  unfold low dPhi
  rw [← Pp_eq, ← Qq_eq]
  unfold UU VV l1 l2 at *
  push_cast at hU hV L1 L2 ⊢
  cases l
  · have h5 := mul_le_mul_of_nonneg_left ((min_le_right ((d.L₂ : ℝ) + (d.s₁ + χ₁ * d.m₁) * pl x u)
      (d.L₁ + (d.s₂ + χ₂ * d.m₂) * ql x u)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left q1 L2))) u0
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have h5 := mul_le_mul_of_nonneg_left ((min_le_left ((d.L₂ : ℝ) + (d.s₁ + χ₁ * d.m₁) * pl x u)
      (d.L₁ + (d.s₂ + χ₂ * d.m₂) * ql x u)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left p1 L1))) u0
    simp only [ite_true]
    linarith

/-- "one obtains `∂R ≥ min(Up,1.2U) + min(Vq,1.2V) + w₃(Yp+sq) + u min{L₂+l₁p, L₁+l₂q} + D₁+D₂+E₁+2H₁s-A₁sB`",
for one of the three rows of the clipping table, where the two credits are differentiable. -/
theorem dR_ge (a b c : Lab) (l : Bool) (h : Inn x y u) : ∃ χ₁ χ₂ Y, IsRow χ₁ χ₂ Y ∧ Y x u ≤ y ∧
    ∀ g₁ g₂, HasDerivAt (fun σ => clip (al1 x y u σ)) g₁ 0 → HasDerivAt (fun σ => clip (al2 x y u σ)) g₂ 0 →
      ∃ R', HasDerivAt (Rd a b c l x y u) R' 0 ∧ low (sd a b c) χ₁ χ₂ Y x u ≤ R' := by
  obtain ⟨χ₁, χ₂, Y, hr, hY, hg⟩ := clip_table h.str
  refine ⟨χ₁, χ₂, Y, hr, hY, fun g₁ g₂ h1 h2 => ?_⟩
  obtain ⟨k1, k2⟩ := hg g₁ g₂ h1 h2
  have c1 : 0 ≤ χ₁ ∧ 0 ≤ χ₂ := by
    rcases hr with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> norm_num
  obtain ⟨C, hC⟩ := Rd_form a b c l u
  have hb : Box (x - 5/54 + 0) (y + 0) u := by simpa using h.str.box
  have D := (((dPhi_eq (sd a b c) 0 0 l 0 hb).const_add C).sub (h1.const_mul
    ((sd a b c).g₁ - (sd a b c).m₁ * (if l then u else 0) : ℝ))).sub (h2.const_mul
    ((sd a b c).g₂ - (sd a b c).m₂ * (if l then 0 else u) : ℝ))
  refine ⟨_, D.congr_of_eventuallyEq (h.near.mono fun σ hσ => hC x y σ hσ), ?_⟩
  refine (dPhi_low a b c l h.str c1.1 c1.2 hY).trans ?_
  have sg := signs a b c
  dsimp only at sg
  generalize sd a b c = d at *
  obtain ⟨-, -, -, g4, g5, -, g7, g8⟩ := sg
  have G4 : (0:ℝ) ≤ d.m₁ := by exact_mod_cast g4
  have G5 : (0:ℝ) ≤ d.m₂ := by exact_mod_cast g5
  have G7 : (26/100 * d.m₁ : ℝ) ≤ d.g₁ := by
    have : ((26/100 * d.m₁ : ℚ) : ℝ) ≤ d.g₁ := by exact_mod_cast g7
    push_cast at this; exact this
  have G8 : (26/100 * d.m₂ : ℝ) ≤ d.g₂ := by
    have : ((26/100 * d.m₂ : ℚ) : ℝ) ≤ d.g₂ := by exact_mod_cast g8
    push_cast at this; exact this
  have u0 := h.str.box.u0
  have u1 := h.str.box.u1
  have m1 : 0 ≤ (d.g₁ - d.m₁ * (if l then u else 0) : ℝ) := by split_ifs <;> nlinarith
  have m2 : 0 ≤ (d.g₂ - d.m₂ * (if l then 0 else u) : ℝ) := by split_ifs <;> nlinarith
  have e1 := mul_le_mul_of_nonneg_left k1 m1
  have e2 := mul_le_mul_of_nonneg_left k2 m2
  simp only [add_zero]
  unfold dPhi
  rw [← Pp_eq, ← Qq_eq]
  push_cast
  linarith

/-- "`Y` is nondecreasing and `p, q` are nonincreasing in `u`" -/
theorem mono_in_u {χ₁ χ₂ : ℚ} {Y : ℝ → ℝ → ℝ} (hr : IsRow χ₁ χ₂ Y) (x : ℝ) (hx : x ≤ 0.707) :
    Monotone (Y x) ∧ Antitone (pl x) ∧ Antitone (ql x) := by
  refine ⟨?_, fun u v h => by unfold pl; linarith, fun u v h => ?_⟩
  · rcases hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> intro u v h <;> dsimp only <;> gcongr
  · unfold ql
    have : 0 ≤ 0.531 - 0.75 * x := by norm_num at *; linarith
    nlinarith

theorem conc2 (A B C : ℝ) (hC : C ≤ 0) : ConcaveOn ℝ (Set.Icc (0:ℝ) 0.26) (fun u => A + B * u + C * u ^ 2) := by
  refine ⟨convex_Icc _ _, fun a _ b _ m n hm hn hmn => ?_⟩
  obtain rfl : m = 1 - n := by linarith
  simp only [smul_eq_mul]
  have := mul_nonneg (mul_nonneg (mul_nonneg hm hn) (sq_nonneg (a - b))) (neg_nonneg.2 hC)
  linear_combination this
theorem Bint_affine (s : ℝ) : ∃ A B, ∀ u, Bint s u = A + B * u := by
  unfold Bint; dsimp only
  split_ifs
  · exact ⟨(1 - s / 0.19) * 1.707 + s / 0.19 * 0.817,
      ((1 - s / 0.19) * (1.452 - 1.707) + s / 0.19 * (0.528 - 0.817)) / 0.26, fun u => by ring⟩
  · exact ⟨(1 - (s - 0.19) / (0.615 - 0.19)) * 0.817 + (s - 0.19) / (0.615 - 0.19) * (-0.121),
      ((1 - (s - 0.19) / (0.615 - 0.19)) * (0.528 - 0.817)
        + (s - 0.19) / (0.615 - 0.19) * (-0.412 - -0.121)) / 0.26, fun u => by ring⟩
/-- "This is concave in `u`" -/
theorem low_concave (a b c : Lab) {χ₁ χ₂ : ℚ} {Y : ℝ → ℝ → ℝ} (hr : IsRow χ₁ χ₂ Y) (x : ℝ) (hx : x ≤ 0.707) :
    ConcaveOn ℝ (Set.Icc 0 0.26) (low (sd a b c) χ₁ χ₂ Y x) := by
  have sg := signs a b c
  dsimp only at sg
  generalize sd a b c = d at *
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -⟩ := sg
  have G1 : (0:ℝ) ≤ d.w₃ := by exact_mod_cast g1
  have cc : 0 ≤ χ₁ ∧ 0 ≤ χ₂ := by
    rcases hr with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> norm_num
  have L1 : (0:ℝ) ≤ l1 d χ₁ := by
    have : 0 ≤ l1 d χ₁ := by unfold l1; have := cc.1; positivity
    exact_mod_cast this
  have L2 : (0:ℝ) ≤ l2 d χ₂ := by
    have : 0 ≤ l2 d χ₂ := by unfold l2; have := cc.2; positivity
    exact_mod_cast this
  have qs : 0 ≤ 0.531 - 0.75 * x := by norm_num at *; linarith
  obtain ⟨α, β, hβ, hY⟩ : ∃ α β : ℝ, 0 ≤ β ∧ ∀ u, Y x u = α + β * u := by
    rcases hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨(x - 5/54) / 0.408, 0.137 / 0.408, by norm_num, fun u => by ring⟩
    · exact ⟨0.63 * x - 0.074, 0, le_rfl, fun u => by ring⟩
    · exact ⟨0, 0, le_rfl, fun u => by ring⟩
  obtain ⟨A, B, hB⟩ := Bint_affine (x - 5/54)
  have t1 := (conc2 (UU d χ₁ * pl x 0) (UU d χ₁ * (-1/2)) 0 le_rfl).inf (conc2 (1.2 * UU d χ₁) 0 0 le_rfl)
  have t2 := (conc2 (VV d χ₂ * ql x 0) (VV d χ₂ * -(0.531 - 0.75 * x)) 0 le_rfl).inf
    (conc2 (1.2 * VV d χ₂) 0 0 le_rfl)
  have t3 := conc2 (d.w₃ * (α * pl x 0)) (d.w₃ * (β * pl x 0 - α / 2)) (-(d.w₃ * β / 2))
    (neg_nonpos.2 (by positivity))
  have t4 := (conc2 0 (d.L₂ + l1 d χ₁ * pl x 0) (-(l1 d χ₁ / 2)) (neg_nonpos.2 (by positivity))).inf
    (conc2 0 (d.L₁ + l2 d χ₂ * ql x 0) (-(l2 d χ₂ * (0.531 - 0.75 * x))) (neg_nonpos.2 (mul_nonneg L2 qs)))
  have t5 := conc2 (d.w₃ * ((x - 5/54) * ql x 0) + d.D₁ + d.D₂ + d.E₁ + 2 * d.H₁ * (x - 5/54) - d.A * (x - 5/54) * A)
    (d.w₃ * ((x - 5/54) * -(0.531 - 0.75 * x)) - d.A * (x - 5/54) * B) 0 le_rfl
  refine ((((t1.add t2).add t3).add t4).add t5).congr fun u hu => ?_
  simp only [Pi.add_apply, Pi.inf_apply]
  unfold low
  rw [mul_min_of_nonneg _ _ hu.1, hY, hB]
  have e1 : pl x u = pl x 0 - u / 2 := by unfold pl; ring
  have e2 : ql x u = ql x 0 - (0.531 - 0.75 * x) * u := by unfold ql; ring
  rw [e1, e2]
  have r1 : UU d χ₁ * pl x 0 + UU d χ₁ * (-1/2) * u + 0 * u ^ 2 = (UU d χ₁ : ℝ) * (pl x 0 - u / 2) := by ring
  have r2 : VV d χ₂ * ql x 0 + VV d χ₂ * -(0.531 - 0.75 * x) * u + 0 * u ^ 2 =
    (VV d χ₂ : ℝ) * (ql x 0 - (0.531 - 0.75 * x) * u) := by ring
  have r3 : 0 + (d.L₂ + l1 d χ₁ * pl x 0) * u + -(l1 d χ₁ / 2) * u ^ 2 =
    u * (d.L₂ + l1 d χ₁ * (pl x 0 - u / 2) : ℝ) := by ring
  have r4 : 0 + (d.L₁ + l2 d χ₂ * ql x 0) * u + -(l2 d χ₂ * (0.531 - 0.75 * x)) * u ^ 2 =
    u * (d.L₁ + l2 d χ₂ * (ql x 0 - (0.531 - 0.75 * x) * u) : ℝ) := by ring
  have r5 : (1.2 * UU d χ₁ : ℝ) + 0 * u + 0 * u ^ 2 = 1.2 * UU d χ₁ := by ring
  have r6 : (1.2 * VV d χ₂ : ℝ) + 0 * u + 0 * u ^ 2 = 1.2 * VV d χ₂ := by ring
  rw [r1, r2, r3, r4, r5, r6]
  ring

/-- the row of the clipping table, as an expression in `s = x-k` -/
def rowE (χ₁ χ₂ : ℚ) : E := if χ₁ = 1 then Y11 else if χ₂ = 1 then Y01 else Y00
theorem rowE_val {χ₁ χ₂ : ℚ} {Y : ℝ → ℝ → ℝ} (hr : IsRow χ₁ χ₂ Y) (x y u : ℝ) :
    (rowE χ₁ χ₂).val (x - 5/54) y u = Y x u := by
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [rowE, Y11, Y01, Y00, Yr] <;> pgoal <;> push_cast <;> ring

/-- "each choice in the lift minimum": the lower bound is the smaller of the two expressions of the table (`fin'`),
in which "the smaller multiple in the first two terms" is used "according to the sign of `U, V`". -/
theorem low_eq (h : Str x y u) (d : SD) {χ₁ χ₂ : ℚ} {Y : ℝ → ℝ → ℝ} (hr : IsRow χ₁ χ₂ Y) (B : E)
    (hB : Bint (x - 5/54) u = B.val (x - 5/54) y u) :
    low d χ₁ χ₂ Y x u = min ((fin' d χ₁ χ₂ (rowE χ₁ χ₂) B true).val (x - 5/54) y u)
      ((fin' d χ₁ χ₂ (rowE χ₁ χ₂) B false).val (x - 5/54) y u) := by
  have hp : E.val (x - 5/54) y u P.p = pl x u := by pgoal; push_cast; unfold pl; ring
  have hq : E.val (x - 5/54) y u P.qq = ql x u := by pgoal; push_cast; unfold ql; ring
  have p2 : pl x u ≤ 1.2 := (eq16_1P h).1.trans (eq16_1P h).2
  have q2 : ql x u ≤ 1.2 := (eq16_1Q h).1.trans (eq16_1Q h).2
  have aux : ∀ (W : ℚ) (e : E) (r : ℝ), e.val (x - 5/54) y u = r → r ≤ 1.2 →
      min ((W : ℝ) * r) (1.2 * W) = W * (if 0 ≤ W then e else P.q (12/10)).val (x - 5/54) y u := by
    intro W e r he hr
    split_ifs with g
    · have : (0:ℝ) ≤ W := by exact_mod_cast g
      rw [he, min_eq_left (by nlinarith)]
    · have : (W:ℝ) ≤ 0 := by exact_mod_cast (not_le.1 g).le
      rw [min_eq_right (by nlinarith)]; simp [P.q]; norm_num; ring
  have e1 := aux (d.w₁ - χ₁ * d.g₁ - d.w₃ / 2) _ _ hp p2
  have e2 := aux (d.w₂ - χ₂ * d.g₂ - 11/27 * d.w₃) _ _ hq q2
  unfold low UU VV l1 l2
  rw [e1, e2, hB, ← rowE_val hr x y u]
  simp only [fin', E.val_add, E.val_sub, E.val_mul, hq, hp, P.q, P.s, P.u, E.val_c, E.val_x, E.val_z,
    Bool.false_eq_true, ite_false, ite_true]
  push_cast
  generalize E.val (x - 5/54) y u (if 0 ≤ d.w₁ - χ₁ * d.g₁ - d.w₃ / 2 then P.p else E.c (12/10)) = m1
  generalize E.val (x - 5/54) y u (if 0 ≤ d.w₂ - χ₂ * d.g₂ - 11/27 * d.w₃ then P.qq else E.c (12/10)) = m2
  rcases le_total ((d.L₂ : ℝ) + (d.s₁ + χ₁ * d.m₁) * pl x u) (d.L₁ + (d.s₂ + χ₂ * d.m₂) * ql x u) with g | g
  · have g' := mul_le_mul_of_nonneg_left g h.u0
    rw [min_eq_left g, min_eq_left (by linarith)]; ring
  · have g' := mul_le_mul_of_nonneg_left g h.u0
    rw [min_eq_right g, min_eq_right (by linarith)]; ring

/-- "At `u=0,.26` each choice ... gives a quadratic in `s` on either interval of the edge table", with its
"left, mixed and right coefficients, the mixed one being twice the midpoint value less the mean of the ends". -/
theorem mixed_def (e : E) (s₀ s₁ u : ℚ) : co e s₀ s₁ u 0 = ev s₀ u e ∧ co e s₀ s₁ u 2 = ev s₁ u e ∧
    co e s₀ s₁ u 1 = 2 * ev ((s₀ + s₁) / 2) u e - (ev s₀ u e + ev s₁ u e) / 2 := ⟨rfl, rfl, rfl⟩
theorem quadratic (d : SD) {χ₁ χ₂ : ℚ} {Y : ℝ → ℝ → ℝ} (hr : IsRow χ₁ χ₂ Y) (l : Bool) (v : ℚ) (y r : ℝ) :
    (∀ (B : E) (s₀ s₁ : ℚ), (B, s₀, s₁) = (Bt0, 0, 19/100) ∨ (B, s₀, s₁) = (Bt1, 19/100, 615/1000) →
      (fin' d χ₁ χ₂ (rowE χ₁ χ₂) B l).val ((1 - r) * s₀ + r * s₁) y v =
        co (fin' d χ₁ χ₂ (rowE χ₁ χ₂) B l) s₀ s₁ v 0 * (1 - r) ^ 2
        + 2 * co (fin' d χ₁ χ₂ (rowE χ₁ χ₂) B l) s₀ s₁ v 1 * (r * (1 - r))
        + co (fin' d χ₁ χ₂ (rowE χ₁ χ₂) B l) s₀ s₁ v 2 * r ^ 2) := by
  intro B s₀ s₁ hB
  have hY : ∃ y₀ y₁ y₂, rowE χ₁ χ₂ = Yr y₀ y₁ y₂ := by
    rcases hr with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨_, _, _, by simp only [rowE, ite_true]; rfl⟩
    · exact ⟨_, _, _, by unfold rowE; rw [ite_eq_right (by norm_num), ite_eq_left rfl]; rfl⟩
    · exact ⟨_, _, _, by unfold rowE; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; rfl⟩
  obtain ⟨y₀, y₁, y₂, e⟩ := hY
  rw [e]
  rcases hB with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · exact fin_s d χ₁ χ₂ y₀ y₁ y₂ _ _ _ _ _ _ v l y r
  · exact fin_s d χ₁ χ₂ y₀ y₁ y₂ _ _ _ _ _ _ v l y r

theorem foldr_mem : ∀ L : List ℚ, L.foldr min 10 < 10 → L.foldr min 10 ∈ L
  | [], h => by simp at h
  | z :: L, h => by
      simp only [List.foldr_cons] at h ⊢
      rcases min_choice z (L.foldr min 10) with e | e
      · rw [e]; exact List.mem_cons_self
      · rw [e] at h ⊢; exact List.mem_cons_of_mem _ (foldr_mem L h)
theorem col_small : ∀ a b c : Lab, IsFace a b c → ∀ i : Fin 3, col (sd a b c) Bt0 0 (19/100) i < 10 ∧
    col (sd a b c) Bt1 (19/100) (615/1000) i < 10 := by decide +kernel
theorem tests_length (d : SD) (B : E) : (tests d B).length = 12 := by
  simp only [tests, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons, List.length_nil]
/-- "Take the minimum in each column over the three rows, the two lift choices and the two endpoints in `u`": the
twelve quadratics of `Strip.tests`; `Strip.col` is attained by one of them and is at most all (`Strip.col_le`). -/
theorem col_min (a b c : Lab) (hf : IsFace a b c) (i : Fin 3) :
    (∃ t ∈ tests (sd a b c) Bt0, co t.1 0 (19/100) t.2 i = col (sd a b c) Bt0 0 (19/100) i) ∧
    (∃ t ∈ tests (sd a b c) Bt1, co t.1 (19/100) (615/1000) t.2 i = col (sd a b c) Bt1 (19/100) (615/1000) i) := by
  obtain ⟨h0, h1⟩ := col_small a b c hf i
  exact ⟨List.mem_map.1 (foldr_mem _ h0), List.mem_map.1 (foldr_mem _ h1)⟩

/-- "For 30 of the 33 orders every entry is at least `.0178`." -/
theorem thirty_of_33 :
    ((Finset.univ : Finset (Lab × Lab × Lab)).filter fun t => IsFace t.1 t.2.1 t.2.2).card = 33 ∧
    ((Finset.univ : Finset (Lab × Lab × Lab)).filter fun t => IsFace t.1 t.2.1 t.2.2 ∧
      ∀ z ∈ five t.1 t.2.1 t.2.2, 178/10000 ≤ z).card = 30 := by decide +kernel
/-- the least of them, in units of `10⁻⁴` rounded down, is 178 -/
theorem least_178 : ∃ a b c : Lab, IsFace a b c ∧ (∀ z ∈ five a b c, 178/10000 ≤ z) ∧
    ∃ z ∈ five a b c, ⌊10000 * z⌋ = 178 := by decide +kernel
/-- The table of the other three orders, "rounded down in units of `10⁻⁴`", columns `0, ., .19, ., .615`. -/
theorem table3 :
    (five .B .C .A).map (fun x => ⌊10000 * x⌋) = [159, -114, 208, -539, 2267] ∧
    (five .D .B .B).map (fun x => ⌊10000 * x⌋) = [1959, -158, 320, -420, 3721] ∧
    (five .E .B .A).map (fun x => ⌊10000 * x⌋) = [43, -2, 469, -7, 2657] ∧
    IsFace .B .C .A ∧ IsFace .D .B .B ∧ IsFace .E .B .A :=
  ⟨special.1, special.2.1, special.2.2, by decide, by decide, by decide⟩
/-- "The central endpoint is shared, so this leaves five numbers per order." -/
theorem five_numbers (a b c : Lab) (hf : IsFace a b c) : (five a b c).length = 5 ∧
    col (sd a b c) Bt1 (19/100) (615/1000) 0 = col (sd a b c) Bt0 0 (19/100) 2 := ⟨by simp only [five, List.length_cons, List.length_nil], central a b c hf⟩
def nbr (L : List ℚ) : Bool := decide (0 < L.getD 0 0) && decide (0 < L.getD 2 0) && decide (0 < L.getD 4 0) &&
  decide (L.getD 1 0 < 0 → L.getD 1 0 ^ 2 < L.getD 0 0 * L.getD 2 0) &&
  decide (L.getD 3 0 < 0 → L.getD 3 0 ^ 2 < L.getD 2 0 * L.getD 4 0)
theorem nbr_all : ∀ a b c : Lab, IsFace a b c → nbr (five a b c) = true := by decide +kernel
/-- "Each negative entry squared is less than the product of its two neighbors." In all orders, the ends being positive. -/
theorem neg_sq_lt : ∀ a b c : Lab, IsFace a b c → ∀ e₀ e₁ e₂ e₃ e₄ : ℚ, five a b c = [e₀, e₁, e₂, e₃, e₄] →
    0 < e₀ ∧ 0 < e₂ ∧ 0 < e₄ ∧ (e₁ < 0 → e₁ ^ 2 < e₀ * e₂) ∧ (e₃ < 0 → e₃ ^ 2 < e₂ * e₄) := by
  intro a b c hf e₀ e₁ e₂ e₃ e₄ h
  have := nbr_all a b c hf
  rw [h] at this
  simpa only [nbr, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using this

/-- "The two-draw test of Section 15 therefore gives" that the lower bound is nonnegative. -/
theorem low_nonneg (a b c : Lab) (hf : IsFace a b c) (h : Str x y u) {χ₁ χ₂ : ℚ} {Y : ℝ → ℝ → ℝ} (hr : IsRow χ₁ χ₂ Y) :
    0 ≤ low (sd a b c) χ₁ χ₂ Y x u := by
  obtain ⟨o0, o1⟩ := five_good a b c hf
  obtain ⟨w3, g1, g2, g3, g4, -, -, -⟩ := signs a b c
  have mem : ∀ v ∈ [(0:ℚ), 26/100], ∀ (B : E) (l : Bool),
      (fin' (sd a b c) χ₁ χ₂ (rowE χ₁ χ₂) B l, v) ∈ tests (sd a b c) B := by
    intro v hv B l
    unfold tests
    refine List.mem_flatMap.2 ⟨l, by cases l <;> simp, List.mem_flatMap.2 ⟨v, hv, ?_⟩⟩
    rcases hr with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [rowE]
  obtain ⟨y₀, y₁, y₂, e, hy2⟩ : ∃ y₀ y₁ y₂, rowE χ₁ χ₂ = Yr y₀ y₁ y₂ ∧ 0 ≤ y₂ := by
    rcases hr with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨0, 1000/408, 137/408, by simp only [rowE, ite_true]; rfl, by norm_num⟩
    · exact ⟨63/100 * (5/54) - 74/1000, 63/100, 0, by unfold rowE; rw [ite_eq_right (by norm_num), ite_eq_left rfl]; rfl, le_rfl⟩
    · exact ⟨0, 0, 0, by unfold rowE; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; rfl, le_rfl⟩
  have cc : 0 ≤ χ₁ ∧ 0 ≤ χ₂ := by
    rcases hr with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> norm_num
  have m1 : 0 ≤ (sd a b c).s₁ + χ₁ * (sd a b c).m₁ := by have := cc.1; positivity
  have m2 : 0 ≤ (sd a b c).s₂ + χ₂ * (sd a b c).m₂ := by have := cc.2; positivity
  have hb := h.box
  rcases le_total (x - 5/54) 0.19 with g | g
  · rw [low_eq h _ hr Bt0 (Bint_lo g y u)]
    refine le_min ?_ ?_ <;> rw [e] <;>
    exact fin_nn _ χ₁ χ₂ _ _ _ _ _ _ _ 0 (19/100) _ _ y u (by norm_num) (by simpa using hb.s0)
      (by push_cast; norm_num at g ⊢; exact g) hb.s1 hb.u0 hb.u1 hy2 w3 m1 m2 (o0 0 rfl)
      (fun v hv => e ▸ mem v hv Bt0 _)
  · rw [low_eq h _ hr Bt1 (Bint_hi g y u)]
    refine le_min ?_ ?_ <;> rw [e] <;>
    exact fin_nn _ χ₁ χ₂ _ _ _ _ _ _ _ (19/100) (615/1000) _ _ y u (by norm_num)
      (by push_cast; norm_num at g ⊢; exact g) (by push_cast; exact hb.s1) hb.s1 hb.u0 hb.u1 hy2 w3 m1 m2 (o1 0 rfl)
      (fun v hv => e ▸ mem v hv Bt1 _)
/-- "therefore gives `∂R ≥ 0`" -/
theorem dR_nonneg (a b c : Lab) (hf : IsFace a b c) (l : Bool) (h : Inn x y u) {g₁ g₂ : ℝ}
    (h1 : HasDerivAt (fun σ => clip (al1 x y u σ)) g₁ 0) (h2 : HasDerivAt (fun σ => clip (al2 x y u σ)) g₂ 0) :
    ∃ R', HasDerivAt (Rd a b c l x y u) R' 0 ∧ 0 ≤ R' := by
  obtain ⟨χ₁, χ₂, Y, hr, -, hg⟩ := dR_ge a b c l h
  obtain ⟨R', hR, hl⟩ := hg g₁ g₂ h1 h2
  exact ⟨R', hR, (low_nonneg a b c hf h.str hr).trans hl⟩

/-! ### The motion -/

/-- the three angles are smooth along the diagonal -/
theorem ang_path_smooth (n : ℕ) (h : Str x y u) : ContDiffAt ℝ n (al1 x y u) 0 ∧ ContDiffAt ℝ n (al2 x y u) 0 ∧
    ContDiffAt ℝ n (al3 x y u) 0 := by
  have td := triDots h.box
  rw [show 11/27 - (x - 5/54) = 0.5 - x by norm_num; ring, show (1/2 : ℝ) - y = 0.5 - y by norm_num] at td
  have cx : ∀ z : ℝ, ContDiffAt ℝ n (fun σ : ℝ => 0.5 - (z + σ)) 0 := fun z =>
    contDiffAt_const.sub (contDiffAt_const.add contDiffAt_id)
  have ct : ContDiffAt ℝ n (fun _ : ℝ => (1 + u) / 2) 0 := contDiffAt_const
  have go : ∀ (f : ℝ → ℝ × ℝ × ℝ) (p q r : ℝ), ContDiffAt ℝ n f 0 → f 0 = (p, q, r) → TriDots p q r →
      ContDiffAt ℝ n (fun σ => ang (f σ).1 (f σ).2.1 (f σ).2.2) 0 := fun f p q r hf e ht =>
    ContDiffAt.comp (g := fun p : ℝ × ℝ × ℝ => ang p.1 p.2.1 p.2.2) (0:ℝ) (by rw [e]; exact angSmooth n p q r ht) hf
  exact ⟨go (fun σ => (0.5 - (x + σ), 0.5 - (y + σ), (1 + u) / 2)) _ _ _ ((cx x).prodMk ((cx y).prodMk ct))
      (by simp only [add_zero]) td,
    go (fun σ => (0.5 - (y + σ), (1 + u) / 2, 0.5 - (x + σ))) _ _ _ ((cx y).prodMk (ct.prodMk (cx x)))
      (by simp only [add_zero]) td.rot,
    go (fun σ => ((1 + u) / 2, 0.5 - (x + σ), 0.5 - (y + σ))) _ _ _ (ct.prodMk ((cx x).prodMk (cx y)))
      (by simp only [add_zero]) td.rot.rot⟩
theorem clip_smooth {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (h1 : f 0 ≠ Astar) (h2 : f 0 ≠ Astar + Ggap) :
    ContDiffAt ℝ n (fun σ => clip (f σ)) 0 := by
  have G := Ggap_pos
  have c := hf.continuousAt
  rcases lt_or_gt_of_ne h1 with g | g
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      ((c.eventually (gt_mem_nhds g)).mono fun τ hτ => clip_lo (le_of_lt hτ))
  rcases lt_or_gt_of_ne h2 with g' | g'
  · refine (hf.sub (contDiffAt_const (c := Astar))).congr_of_eventuallyEq ?_
    filter_upwards [c.eventually (lt_mem_nhds g), c.eventually (gt_mem_nhds g')] with τ a b
    unfold clip Ch9.pos
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  · exact (contDiffAt_const (c := Ggap)).congr_of_eventuallyEq
      ((c.eventually (lt_mem_nhds g')).mono fun τ hτ => clip_hi (le_of_lt hτ))
/-- "The score is ... piecewise smooth" (1): inside the strip the score is smooth along the diagonal wherever neither
`α₁` nor `α₂` equals `A_*` or `A_*+G`. -/
theorem score_smooth (a b c : Lab) (l : Bool) (n : ℕ) (h : Inn x y u)
    (h1 : al1 x y u 0 ≠ Astar ∧ al1 x y u 0 ≠ Astar + Ggap) (h2 : al2 x y u 0 ≠ Astar ∧ al2 x y u 0 ≠ Astar + Ggap) :
    ContDiffAt ℝ n (Rd a b c l x y u) 0 := by
  obtain ⟨C, hC⟩ := Rd_form a b c l u
  obtain ⟨s1, s2, s3⟩ := ang_path_smooth n h.str
  have k1 := clip_smooth s1 h1.1 h1.2
  have k2 := clip_smooth s2 h2.1 h2.2
  refine ContDiffAt.congr_of_eventuallyEq ?_ (h.near.mono fun σ hσ => hC x y σ hσ)
  refine ((contDiffAt_const.add ?_).sub (contDiffAt_const.mul k1)).sub (contDiffAt_const.mul k2)
  have t1 : ContDiffAt ℝ n (fun σ => A1 (x - 5/54 + σ) (y + σ) u) 0 := by simpa only [funext (al1_eq x y u)] using s1
  have t2 : ContDiffAt ℝ n (fun σ => A2 (x - 5/54 + σ) (y + σ) u) 0 := by simpa only [funext (al2_eq x y u)] using s2
  have t3 : ContDiffAt ℝ n (fun σ => A3 (x - 5/54 + σ) (y + σ) u) 0 := by simpa only [funext (al3_eq x y u)] using s3
  have lx : ContDiffAt ℝ n (fun σ : ℝ => x - 5/54 + σ) 0 := contDiffAt_const.add contDiffAt_id
  have ly : ContDiffAt ℝ n (fun σ : ℝ => y + σ) 0 := contDiffAt_const.add contDiffAt_id
  have hb : Box (x - 5/54 + 0) (y + 0) u := by simpa using h.str.box
  have tE : ContDiffAt ℝ n (fun σ => Ed (x - 5/54 + σ) (y + σ) u) 0 := by
    unfold Ed
    have fx : ContDiffAt ℝ n (fun σ => fX (x - 5/54 + σ) (y + σ) u) 0 := by
      unfold fX
      exact (contDiffAt_const.mul (contDiffAt_const.add ly)).mul (contDiffAt_const.add (contDiffAt_const.add lx))
    refine ContDiffAt.div ((lx.pow 2).mul ?_) (fx.sqrt (fX_pos hb).ne') (sqrt_pos.2 (fX_pos hb)).ne'
    unfold fr
    exact (contDiffAt_const.sub (contDiffAt_const.add lx)).add ly
  unfold PhiF
  exact ((((((contDiffAt_const.mul t1).add (contDiffAt_const.mul t2)).add (contDiffAt_const.mul t3)).sub
    (contDiffAt_const.mul tE)).add ((contDiffAt_const.mul lx).add (contDiffAt_const.mul ly))).add
      (contDiffAt_const.mul (lx.pow 2)))
/-- "piecewise smooth" (2): along a diagonal in the strip there are at most two such exceptional points for each of
`α₁, α₂`, because both angles strictly increase. -/
theorem exceptional_finite (x y u : ℝ) : {σ | Str (x + σ) (y + σ) u ∧ (al1 x y u σ = Astar ∨ al1 x y u σ = Astar + Ggap ∨
    al2 x y u σ = Astar ∨ al2 x y u σ = Astar + Ggap)}.Finite := by
  have conv : ∀ a b σ, Str (x + a) (y + a) u → Str (x + b) (y + b) u → a ≤ σ → σ ≤ b → Box (x - 5/54 + σ) (y + σ) u := by
    intro a b σ ha hb h1 h2
    have := (⟨by linarith [ha.x0], by linarith [hb.x1], by linarith [ha.y0], by linarith [hb.y1], ha.u0, ha.u1⟩ :
      Str (x + σ) (y + σ) u).box
    rwa [show x + σ - 5/54 = x - 5/54 + σ by ring] at this
  have pp : ∀ s y u, Box s y u → 0 < lowP s u ∧ 0 < lowQ s u := fun s y u h => by
    have := h.s1; have := h.u1
    refine ⟨by unfold lowP; linarith, ?_⟩
    have : 0 ≤ (531/1000 - 3/4 * (5/54 + s)) * (26/100 - u) := mul_nonneg (by linarith) (by linarith)
    unfold lowQ; linarith
  have inj : ∀ (f f' : ℝ → ℝ), (∀ σ, Box (x - 5/54 + σ) (y + σ) u → HasDerivAt f (f' σ) σ ∧ 0 < f' σ) →
      ∀ z, {σ | Str (x + σ) (y + σ) u ∧ f σ = z}.Finite := by
    intro f f' hf z
    refine Set.Subsingleton.finite fun a ha b hb => ?_
    have key : ∀ a b, Str (x + a) (y + a) u → Str (x + b) (y + b) u → a < b → f a < f b := fun a b ha hb hab => by
      refine strictMonoOn_of_deriv_pos (convex_Icc a b)
        (fun σ hσ => (hf σ (conv a b σ ha hb hσ.1 hσ.2)).1.continuousAt.continuousWithinAt) (fun σ hσ => ?_)
        ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
      have := hf σ (conv a b σ ha hb (interior_subset hσ).1 (interior_subset hσ).2)
      rw [this.1.deriv]; exact this.2
    rcases lt_trichotomy a b with h | h | h
    · have := key a b ha.1 hb.1 h; rw [ha.2, hb.2] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := key b a hb.1 ha.1 h; rw [ha.2, hb.2] at this; exact absurd this (lt_irrefl _)
  have i1 := inj (al1 x y u) (fun σ => spP (x - 5/54 + σ) (y + σ) u) (fun σ h =>
    ⟨(dA1 σ h).congr_of_eventuallyEq (Filter.Eventually.of_forall (al1_eq x y u)), (pp _ _ _ h).1.trans_le (P_lo h)⟩)
  have i2 := inj (al2 x y u) (fun σ => spQ (x - 5/54 + σ) (y + σ) u) (fun σ h =>
    ⟨(dA2 σ h).congr_of_eventuallyEq (Filter.Eventually.of_forall (al2_eq x y u)), (pp _ _ _ h).2.trans_le (Q_lo h)⟩)
  refine (((i1 Astar).union (i1 (Astar + Ggap))).union ((i2 Astar).union (i2 (Astar + Ggap)))).subset ?_
  rintro σ ⟨h, e | e | e | e⟩
  · exact Or.inl (Or.inl ⟨h, e⟩)
  · exact Or.inl (Or.inr ⟨h, e⟩)
  · exact Or.inr (Or.inl ⟨h, e⟩)
  · exact Or.inr (Or.inr ⟨h, e⟩)
/-- "The score is continuous": along each diagonal, on the whole closed strip. -/
theorem score_continuous (a b c : Lab) (l : Bool) (x y u : ℝ) :
    ContinuousOn (Rd a b c l x y u) {σ | Str (x + σ) (y + σ) u} := by
  obtain ⟨C, hC⟩ := Rd_form a b c l u
  refine ContinuousOn.congr ?_ (fun σ hσ => hC x y σ hσ)
  intro σ hσ
  have hb : Box (x - 5/54 + σ) (y + σ) u := by have := hσ.box; rwa [show x + σ - 5/54 = x - 5/54 + σ by ring] at this
  have c0 := (dPhi_eq (sd a b c) 0 0 l σ hb).continuousAt
  have c1 := ((dA1 σ hb).congr_of_eventuallyEq (Filter.Eventually.of_forall (al1_eq x y u))).continuousAt
  have c2 := ((dA2 σ hb).congr_of_eventuallyEq (Filter.Eventually.of_forall (al2_eq x y u))).continuousAt
  have cc : Continuous clip := by
    unfold clip Ch9.pos
    exact continuous_const.min ((continuous_id.sub continuous_const).max continuous_const)
  exact (((continuousAt_const.add c0).sub (continuousAt_const.mul (cc.continuousAt.comp c1))).sub
    (continuousAt_const.mul (cc.continuousAt.comp c2))).continuousWithinAt

/-- "so both gaps can be decreased together to `y=0` or `x=k`" -/
theorem decrease_together (a b c : Lab) (hf : IsFace a b c) (h : Str x y u) :
    ∃ e, 0 ≤ e ∧ (y - e = 0 ∨ x - e = 5/54) ∧ Str (x - e) (y - e) u ∧
      score (face a b c) (sqDots (x - e) (y - e) u) (sqLift u) ≤ score (face a b c) (sqDots x y u) (sqLift u) ∧
      score (face a b c) (sqDots (x - e) (y - e) u) (sqLift' u) ≤ score (face a b c) (sqDots x y u) (sqLift' u) := by
  have x0 := h.x0; have x1 := h.x1; have y0 := h.y0; have y1 := h.y1
  rcases le_total y (x - 5/54) with g | g
  · exact ⟨y, y0, Or.inl (by ring), ⟨by linarith, by linarith, by linarith, by linarith, h.u0, h.u1⟩,
      stripMotion a b c x y u y hf h.u0 h.u1 x1 y1 y0 g le_rfl⟩
  · exact ⟨x - 5/54, by linarith, Or.inr (by ring), ⟨by linarith, by linarith, by linarith, by linarith, h.u0, h.u1⟩,
      stripMotion a b c x y u (x - 5/54) hf h.u0 h.u1 x1 y1 (by linarith) le_rfl g⟩
/-- "At `x=k` continue by Section 11. The final gap is `x-y` in the original coordinates." The motion of Section 11 is
the hypothesis `hI` (proved as `innerSquareMotion`); it is used for either position of the lift. -/
theorem final_gap (hI : InnerSquareMotion) (a b c : Lab) (hf : IsFace a b c) (h : Str x y u) :
    score (face a b c) (sqDots (x - y) 0 u) (sqLift u) ≤ score (face a b c) (sqDots x y u) (sqLift u) ∧
    score (face a b c) (sqDots (x - y) 0 u) (sqLift' u) ≤ score (face a b c) (sqDots x y u) (sqLift' u) := by
  have x0 := h.x0; have x1 := h.x1; have y0 := h.y0; have y1 := h.y1
  have sw : ∀ x y : ℝ, score (face b a c) (sqDots y x u) (sqLift u) = score (face a b c) (sqDots x y u) (sqLift' u) :=
    fun x y => score_swap a b c _ _ _ _ _ _
  obtain ⟨e, e0, he, hs, m1, m2⟩ := decrease_together a b c hf h
  have r : ∀ z : ℝ, x - e - (y - e) = x - y := fun _ => by ring
  have n1 := hI a b c (x - e) (y - e) u (y - e) hf h.u0 h.u1
  have n2 := hI b a c (y - e) (x - e) u (y - e) (isFace_swap hf) h.u0 h.u1
  rw [sub_self, r 0] at n1 n2
  rw [sw, sw] at n2
  rcases he with he | he
  · rw [he, show x - e = x - y by linarith] at m1 m2
    exact ⟨m1, m2⟩
  · exact ⟨(n1 he.le hs.y1 hs.y0 (by linarith [hs.y1]) le_rfl).trans m1,
      (n2 hs.y1 he.le hs.y0 le_rfl (by linarith [hs.y1])).trans m2⟩

/-! ### The remaining gap -/

/-- `b = (1+r-y)/2`, `r = u/2`: "The mean of directions 2 and 3 has dot `b` with direction 1 and dot `h` with the
normal. Projection onto their span gives `(1.5-x)/2 ≥ b²+h²(1-b)²/(1-h²)`." Direction 1 is `e₁`, the dots of
directions 2, 3 with it are `(1+u)/2` and `.5-y`, and `.5-x` is the dot of directions 2 and 3. -/
theorem projection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n e₁ e₂ e₃ : V} {h : ℝ}
    (hn : ‖n‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1) (n1 : inner ℝ e₁ n = h) (n2 : inner ℝ e₂ n = h)
    (n3 : inner ℝ e₃ n = h) (hh : h ^ 2 < 1) (d12 : inner ℝ e₁ e₂ = (1 + u) / 2) (d13 : inner ℝ e₁ e₃ = 0.5 - y)
    (d23 : inner ℝ e₂ e₃ = 0.5 - x) :
    let m := (1/2 : ℝ) • (e₂ + e₃); let b := (1 + u / 2 - y) / 2
    inner ℝ e₁ m = b ∧ inner ℝ m n = h ∧ ‖m‖ ^ 2 = (1.5 - x) / 2 ∧
    b ^ 2 + h ^ 2 * (1 - b) ^ 2 / (1 - h ^ 2) ≤ (1.5 - x) / 2 := by
  intro m b
  have a1 : inner ℝ e₁ m = b := by
    simp only [m, b, inner_smul_right, inner_add_right, d12, d13]; norm_num; ring
  have a2 : inner ℝ m n = h := by
    simp only [m, real_inner_smul_left, inner_add_left, n2, n3]; ring
  have a3 : ‖m‖ ^ 2 = (1.5 - x) / 2 := by
    simp only [m]
    rw [norm_smul, mul_pow, norm_add_sq_real, h2, h3, d23]; norm_num; ring
  refine ⟨a1, a2, a3, ?_⟩
  -- subtract the projection onto the span of `n` and `e₁`
  have hp : 0 < 1 - h ^ 2 := by linarith
  set β := (b - h ^ 2) / (1 - h ^ 2) with hβ
  have key : 0 ≤ ‖m - h • n - β • (e₁ - h • n)‖ ^ 2 := by positivity
  have nn : inner ℝ n n = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have ee : inner ℝ e₁ e₁ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have mm' : inner ℝ m m = (1.5 - x) / 2 := by rw [real_inner_self_eq_norm_sq, a3]
  have a1' : inner ℝ m e₁ = b := by rw [real_inner_comm]; exact a1
  have a2' : inner ℝ n m = h := by rw [real_inner_comm]; exact a2
  have n1' : inner ℝ n e₁ = h := by rw [real_inner_comm]; exact n1
  rw [← real_inner_self_eq_norm_sq] at key
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right, nn, ee, mm', a1, a1', a2, a2', n1,
    n1'] at key
  have e : b ^ 2 + h ^ 2 * (1 - b) ^ 2 / (1 - h ^ 2) = h ^ 2 + (b - h ^ 2) ^ 2 / (1 - h ^ 2) := by
    field_simp; ring
  have e' : (b - h ^ 2) ^ 2 / (1 - h ^ 2) = β * (b - h ^ 2) := by rw [hβ]; ring
  have e'' : β * (1 - h ^ 2) = b - h ^ 2 := by rw [hβ]; field_simp
  rw [e, e']
  have k2 : β * β * (1 - h ^ 2) = β * (b - h ^ 2) := by rw [mul_assoc, e'']
  linarith

/-- "Use `h ≥ .63`": the right side of the projection inequality increases with `h`. -/
theorem height_mono {h b : ℝ} (h0 : 0.63 ≤ h) (h1 : h < 1) :
    b ^ 2 + 0.63 ^ 2 * (1 - b) ^ 2 / (1 - 0.63 ^ 2) ≤ b ^ 2 + h ^ 2 * (1 - b) ^ 2 / (1 - h ^ 2) := by
  have a : (0.63 : ℝ) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
  have b1 : 0 < 1 - h ^ 2 := by nlinarith
  have : 0.63 ^ 2 * (1 - b) ^ 2 / (1 - 0.63 ^ 2) ≤ h ^ 2 * (1 - b) ^ 2 / (1 - h ^ 2) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right a (sq_nonneg _)) b1 (by linarith)
  linarith
/-- The same inequality at `h = .63` from the height condition on the dots. -/
theorem projection_dots (h : Str x y u) (hh : HeightGe 0.63 (0.5 - x) (0.5 - y) ((1 + u) / 2)) :
    ((1 + u / 2 - y) / 2) ^ 2 + 0.63 ^ 2 * (1 - (1 + u / 2 - y) / 2) ^ 2 / (1 - 0.63 ^ 2) ≤ (1.5 - x) / 2 := by
  have x0 := h.x0; have y0 := h.y0; have y1 := h.y1; have u0 := h.u0; have u1 := h.box.u1
  have hb : (1 + u / 2 - y) / 2 + ((1 + u) / 2 - (0.5 - y)) / 2 = (1 + u) / 2 := by ring
  have hb' : (1 + u / 2 - y) / 2 - ((1 + u) / 2 - (0.5 - y)) / 2 = 0.5 - y := by ring
  have key := proj (κ := 7938 / 6031) (t := 0.5 - x) (b := (1 + u / 2 - y) / 2)
    (δ := ((1 + u) / 2 - (0.5 - y)) / 2) (by norm_num) (by linarith)
    (by nlinarith [mul_nonneg u0 y0, mul_nonneg u0 u0, mul_nonneg y0 y0]) (by
      rw [hb, hb']
      have e : gramD (0.5 - x) ((1 + u) / 2) (0.5 - y) = gramD (0.5 - x) (0.5 - y) ((1 + u) / 2) := by
        unfold gramD; ring
      have hh := hh.2
      rw [e]; norm_num at hh ⊢; linarith)
  norm_num at key ⊢; linarith

/-- "`x-y ≤ .7062-y-(.2062+r-y)²/1.2062 ≤ .7062-(.2062+r)²/1.2062 ≤ k+.6(1-r)`", from the projection
inequality at `h = .63` and "then `y ≥ 0`" -/
theorem gap_chain (h : Str x y u)
    (hp : ((1 + u / 2 - y) / 2) ^ 2 + 0.63 ^ 2 * (1 - (1 + u / 2 - y) / 2) ^ 2 / (1 - 0.63 ^ 2) ≤ (1.5 - x) / 2) :
    x - y ≤ 0.7062 - y - (0.2062 + u / 2 - y) ^ 2 / 1.2062 ∧
    0.7062 - y - (0.2062 + u / 2 - y) ^ 2 / 1.2062 ≤ 0.7062 - (0.2062 + u / 2) ^ 2 / 1.2062 ∧
    0.7062 - (0.2062 + u / 2) ^ 2 / 1.2062 ≤ 5/54 + 0.6 * (1 - u / 2) := by
  have y0 := h.y0; have y1 := h.y1; have u0 := h.u0; have u1 := h.box.u1
  refine ⟨?_, ?_, ?_⟩
  · norm_num at hp ⊢; linarith
  · norm_num; nlinarith [mul_nonneg y0 (by linarith : 0 ≤ 1 - u), mul_nonneg y0 y0]
  · norm_num; nlinarith [mul_nonneg u0 (by linarith : 0 ≤ 26/100 - u)]
/-- "The middle expression decreases in `y`" (on the strip) -/
theorem middle_decreases {r : ℝ} (hr : r ≤ 0.13) :
    StrictAntiOn (fun y => 0.7062 - y - (0.2062 + r - y) ^ 2 / 1.2062) (Set.Ici 0) := by
  intro a ha b hb hab
  have := Set.mem_Ici.1 ha
  dsimp only
  norm_num at hr ⊢
  nlinarith [mul_pos (by linarith : 0 < b - a) (by linarith : 0 < 6031/5000 - (2 * (1031/5000 + r) - a - b))]
/-- "and the last test is tightest at `r=.13`": the difference of the two sides decreases on `r ≤ .13`, and is
positive at `.13`. -/
theorem tightest :
    StrictAntiOn (fun r : ℝ => 5/54 + 0.6 * (1 - r) - (0.7062 - (0.2062 + r) ^ 2 / 1.2062)) (Set.Icc 0 0.13) ∧
    0 < 5/54 + 0.6 * (1 - 0.13) - (0.7062 - (0.2062 + 0.13) ^ 2 / 1.2062 : ℝ) := by
  refine ⟨fun a ha b hb hab => ?_, by norm_num⟩
  have a1 := ha.2; have b1 := hb.2
  dsimp only
  norm_num at a1 b1 ⊢
  nlinarith [mul_pos (by linarith : 0 < b - a) (by linarith : 0 < 3/5 * (6031/5000) - (2 * (1031/5000) + a + b))]
/-- "The final gap": `x-y ≤ k+.6(1-r)`, "only here is the initial height `h ≥ .63` used". -/
theorem gap_final (h : Str x y u) (hh : HeightGe 0.63 (0.5 - x) (0.5 - y) ((1 + u) / 2)) :
    x - y ≤ 5/54 + 0.6 * (1 - u / 2) := by
  obtain ⟨a, b, c⟩ := gap_chain h (projection_dots h hh)
  linarith

end KeplerHand.StripPrinted
