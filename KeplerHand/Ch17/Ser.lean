module

public import KeplerHand.Ch17.Calc

/-! Chapter 17, `PureLift.tex`. Real power series on `|v| < r`: derivative, product, uniqueness,
and the interpolation bound (1) of Section 1. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set

/-- the series with coefficients `a` converges absolutely on `|v| < r` -/
def Conv (a : ℕ → ℝ) (r : ℝ) : Prop := ∀ v : ℝ, |v| < r → Summable fun n => |a n| * |v| ^ n
/-- its sum -/
noncomputable def ser (a : ℕ → ℝ) (v : ℝ) : ℝ := ∑' n, a n * v ^ n
/-- coefficients of the derivative -/
def dco (a : ℕ → ℝ) (n : ℕ) : ℝ := (n + 1) * a (n + 1)
/-- coefficients of the product -/
def mco (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

variable {a b : ℕ → ℝ} {r v : ℝ}

theorem Conv.norm (h : Conv a r) (hv : |v| < r) : Summable fun n => ‖a n * v ^ n‖ := by
  simpa [abs_mul, abs_pow] using h v hv
theorem Conv.sum (h : Conv a r) (hv : |v| < r) : HasSum (fun n => a n * v ^ n) (ser a v) :=
  (h.norm hv).of_norm.hasSum

theorem conv_of_geom {C q : ℝ} (hq : 0 ≤ q) (hqr : q * r ≤ 1) (h : ∀ n, |a n| ≤ C * q ^ n) :
    Conv a r := by
  intro v hv
  have r0 : 0 < r := (abs_nonneg v).trans_lt hv
  have h1 : q * |v| < 1 := by
    rcases hq.eq_or_lt with rfl | hq
    · simp
    · exact (mul_lt_mul_of_pos_left hv hq).trans_le hqr
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) h1).mul_left C)
  calc |a n| * |v| ^ n ≤ C * q ^ n * |v| ^ n := mul_le_mul_of_nonneg_right (h n) (by positivity)
    _ = C * (q * |v|) ^ n := by rw [mul_pow]; ring

theorem Conv.dbound (h : Conv a r) {s : ℝ} (s0 : 0 ≤ s) (hs : s < r) :
    Summable fun n => |dco a n| * s ^ n := by
  obtain ⟨s', h1, h2⟩ := exists_between hs
  have p : 0 < s' := s0.trans_lt h1
  have hb := h s' (by rwa [abs_of_pos p])
  rw [abs_of_pos p] at hb
  have hM : ∀ n, |a n| * s' ^ n ≤ ∑' n, |a n| * s' ^ n := fun n =>
    hb.le_tsum n (fun i _ => by positivity)
  set M := ∑' n, |a n| * s' ^ n
  have g : Summable fun n : ℕ => (n + 1 : ℝ) * (s / s') ^ n := by
    have q : ‖s / s'‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one p]; exact h1
    have g1 := summable_pow_mul_geometric_of_norm_lt_one 1 q
    have g0 := summable_geometric_of_norm_lt_one q
    refine (g1.add g0).congr fun n => ?_
    simp; ring
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (g.mul_left (M / s'))
  have := hM (n + 1)
  unfold dco
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), div_pow]
  have k : |a (n + 1)| ≤ M / s' ^ (n + 1) := by rwa [le_div_iff₀ (by positivity)]
  calc (n + 1 : ℝ) * |a (n + 1)| * s ^ n ≤ (n + 1 : ℝ) * (M / s' ^ (n + 1)) * s ^ n := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

theorem Conv.d (h : Conv a r) : Conv (dco a) r := fun v hv => h.dbound (abs_nonneg v) hv

/-- termwise differentiation -/
theorem Conv.hasDerivAt (h : Conv a r) (hv : |v| < r) : HasDerivAt (ser a) (ser (dco a) v) v := by
  obtain ⟨s, h1, h2⟩ := exists_between hv
  have s0 : 0 ≤ s := (abs_nonneg v).trans h1.le
  have hs := h.dbound s0 h2
  have hu : Summable fun n : ℕ => |a n| * n * s ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]
    refine hs.congr fun n => ?_
    unfold dco; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), Nat.add_sub_cancel]
    push_cast; ring
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n v => a n * v ^ n)
    (g' := fun n v => a n * (n * v ^ (n - 1))) (t := Metric.ball (0 : ℝ) s) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℝ) s).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (a n))
    (fun n y hy => by
      have : |y| ≤ s := by simpa using (mem_ball_zero_iff.1 hy).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, mul_assoc]
      gcongr)
    (by simpa using (abs_nonneg v).trans_lt h1)
    (h.norm (by simpa using (abs_nonneg v).trans_lt hv)).of_norm (by simpa using h1 : v ∈ _)
  refine key.congr_deriv ?_
  have hs' : Summable fun n : ℕ => a n * (n * v ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine (h.d.norm hv).of_norm.congr fun n => ?_
    unfold dco; rw [Nat.add_sub_cancel]; push_cast; ring
  rw [hs'.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add]
  unfold ser dco
  exact tsum_congr fun n => by rw [Nat.add_sub_cancel]; push_cast; ring

theorem ser_zero (a : ℕ → ℝ) : ser a 0 = a 0 := by
  unfold ser; rw [tsum_eq_single 0 (fun n hn => by simp [hn])]; simp

/-- Cauchy product -/
theorem Conv.mul (ha : Conv a r) (hb : Conv b r) : Conv (mco a b) r := by
  intro v hv
  have := summable_norm_sum_mul_range_of_summable_norm (ha.norm hv) (hb.norm hv)
  refine this.congr fun n => ?_
  rw [Real.norm_eq_abs, ← abs_pow, ← abs_mul]; congr 1
  unfold mco; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : v ^ n = v ^ i * v ^ (n - i) := by
    rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
  rw [this]; ring
theorem ser_mul (ha : Conv a r) (hb : Conv b r) (hv : |v| < r) :
    ser (mco a b) v = ser a v * ser b v := by
  unfold ser
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (ha.norm hv) (hb.norm hv)]
  refine tsum_congr fun n => ?_
  unfold mco; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : v ^ n = v ^ i * v ^ (n - i) := by
    rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
  rw [this]; ring
theorem mco_comm (a b : ℕ → ℝ) (n : ℕ) : mco a b n = mco b a n := by
  unfold mco
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [mul_comm]; congr 2; omega

theorem Conv.add (ha : Conv a r) (hb : Conv b r) : Conv (fun n => a n + b n) r := fun v hv =>
  Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => by rw [← add_mul]; gcongr; exact abs_add_le _ _) ((ha v hv).add (hb v hv))
theorem ser_add (ha : Conv a r) (hb : Conv b r) (hv : |v| < r) :
    ser (fun n => a n + b n) v = ser a v + ser b v :=
  (((ha.sum hv).add (hb.sum hv)).congr_fun fun n => by ring).tsum_eq
theorem Conv.smul (ha : Conv a r) (c : ℝ) : Conv (fun n => c * a n) r := fun v hv =>
  ((ha v hv).mul_left |c|).congr fun n => by rw [abs_mul]; ring
theorem ser_smul (a : ℕ → ℝ) (c v : ℝ) : ser (fun n => c * a n) v = c * ser a v := by
  unfold ser; rw [← tsum_mul_left]; exact tsum_congr fun n => by ring

/-- the geometric series -/
theorem conv_geom {u : ℝ} (hu : |u| * r ≤ 1) : Conv (fun n => u ^ n) r :=
  conv_of_geom (C := 1) (abs_nonneg u) hu fun n => by rw [abs_pow, one_mul]
theorem ser_geom {u : ℝ} (hu : |u| * r ≤ 1) (hv : |v| < r) :
    ser (fun n => u ^ n) v = (1 - u * v)⁻¹ := by
  unfold ser
  simp only [← mul_pow]
  refine tsum_geometric_of_norm_lt_one ?_
  rw [Real.norm_eq_abs, abs_mul]
  rcases (abs_nonneg u).eq_or_lt with h | h
  · rw [← h]; simp
  · exact (mul_lt_mul_of_pos_left hv h).trans_le hu

/-- the series `1` -/
theorem conv_one (r : ℝ) : Conv (fun n => if n = 0 then 1 else 0) r := fun v _ =>
  summable_of_ne_finset_zero (s := {0}) fun n hn => by simp at hn; simp [hn]
theorem ser_one (v : ℝ) : ser (fun n => if n = 0 then 1 else 0) v = 1 := by
  unfold ser; rw [tsum_eq_single 0 (fun n hn => by simp [hn])]; simp

/-- multiplication by `v` -/
def sh (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a n
theorem Conv.sh (h : Conv a r) : Conv (sh a) r := fun v hv => by
  rw [← summable_nat_add_iff 1]
  refine ((h v hv).mul_right |v|).congr fun n => ?_
  simp only [KeplerHand.Ch17.sh]; ring
theorem ser_sh (h : Conv a r) (hv : |v| < r) : ser (sh a) v = v * ser a v := by
  have := (h.sh.norm hv).of_norm
  unfold ser
  rw [this.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [sh, zero_mul, zero_add]
  exact tsum_congr fun n => by ring

/-- termwise integration -/
theorem conv_of_d (h : Conv (dco a) r) : Conv a r := fun v hv => by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((h v hv).mul_right |v|)
  unfold dco
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), pow_succ, ← mul_assoc]
  gcongr
  nlinarith [abs_nonneg (a (n + 1)), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- two functions with the same derivative on `|v| < r` and the same value at `0` -/
theorem eq_of_deriv {f g f' : ℝ → ℝ} (hf : ∀ v, |v| < r → HasDerivAt f (f' v) v)
    (hg : ∀ v, |v| < r → HasDerivAt g (f' v) v) (h0 : f 0 = g 0) (hv : |v| < r) : f v = g v := by
  have r0 : 0 < r := (abs_nonneg v).trans_lt hv
  have := (convex_ball (0 : ℝ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun v => f v - g v)
    (fun x hx => ((hf x (by simpa using hx)).sub (hg x (by simpa using hx))).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
      have := ((hf x (by simpa using hx)).sub (hg x (by simpa using hx))).hasFDerivAt.fderiv
      refine this.trans ?_
      ext; simp)
    (show v ∈ Metric.ball (0 : ℝ) r by simpa using hv) (show (0 : ℝ) ∈ Metric.ball (0 : ℝ) r by simpa using r0)
  linarith

/-- uniqueness of the coefficients -/
theorem coef_unique (r0 : 0 < r) (n : ℕ) : ∀ {a b : ℕ → ℝ}, Conv a r → Conv b r →
    (∀ v, |v| < r → ser a v = ser b v) → a n = b n := by
  induction n with
  | zero => intro a b _ _ h; simpa [ser_zero] using h 0 (by simpa using r0)
  | succ n ih =>
    intro a b ha hb h
    have := ih ha.d hb.d fun v hv => by
      refine (ha.hasDerivAt hv).unique ((hb.hasDerivAt hv).congr_of_eventuallyEq ?_)
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hv] with y hy
      exact h y hy
    unfold dco at this
    exact mul_left_cancel₀ (by positivity) this

/-! ### The interpolation bound (1) -/

theorem er_pow (n : ℕ) (x : ℝ) : Er (fun x => x ^ (n + 3)) 0 x =
    -(x ^ 2 * (1 - x) * ∑ i ∈ Finset.range (n + 1), x ^ i) := by
  have := mul_neg_geom_sum x (n + 1)
  have e : x ^ 2 * (1 - x) * ∑ i ∈ Finset.range (n + 1), x ^ i = x ^ 2 * (1 - x ^ (n + 1)) := by
    rw [← this]; ring
  rw [e]; simp [Er]; ring

/-- (1): if the coefficients of `g` from degree three on are at most those of `Q`, and these are
nonnegative, then `g` exceeds its quadratic by at least
`- x²(1-x) (Q'(0) + Q'(1) - 2 (Q(1) - Q(0)))`. -/
theorem interp {g : ℝ → ℝ} {a q : ℕ → ℝ} {Q1 Q1' x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h0 : g 0 = a 0) (h1 : HasSum a (g 1)) (hg : HasSum (fun n => a n * x ^ n) (g x))
    (hq : HasSum q Q1) (hq' : HasSum (fun n : ℕ => (n : ℝ) * q n) Q1')
    (le : ∀ n : ℕ, 3 ≤ n → a n ≤ q n) (nn : ∀ n : ℕ, 3 ≤ n → 0 ≤ q n) :
    -(x ^ 2 * (1 - x) * (q 1 + Q1' - 2 * (Q1 - q 0))) ≤ Er g (a 1) x := by
  have A := (hg.sub (h1.mul_right (x ^ 2)))
  have B := (hq'.sub (hq.mul_left 2)).mul_left (x ^ 2 * (1 - x))
  have A' := (hasSum_nat_add_iff' 3).2 A
  have B' := (hasSum_nat_add_iff' 3).2 B
  have C := hasSum_le (fun n => ?_) B'.neg A'
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero] at C
    simp only [Er]; rw [h0]; norm_num at C ⊢; linarith
  · have e := er_pow n x
    simp only [Er] at e
    have hs : ∑ i ∈ Finset.range (n + 1), x ^ i ≤ n + 1 := by
      calc _ ≤ ∑ i ∈ Finset.range (n + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => pow_le_one₀ hx.1 hx.2
        _ = _ := by simp
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), x ^ i :=
      Finset.sum_nonneg fun i _ => pow_nonneg hx.1 i
    set T := ∑ i ∈ Finset.range (n + 1), x ^ i
    have k := le (n + 3) (by omega)
    have k0 := nn (n + 3) (by omega)
    have w : 0 ≤ x ^ 2 * (1 - x) := mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx.2)
    have e' : x ^ (n + 3) - x ^ 2 = -(x ^ 2 * (1 - x) * T) := by rw [← e]; simp
    have e2 : a (n + 3) * x ^ (n + 3) - a (n + 3) * x ^ 2 = -(x ^ 2 * (1 - x) * (a (n + 3) * T)) := by
      rw [← mul_sub, e']; ring
    rw [e2]
    have m : a (n + 3) * T ≤ q (n + 3) * (n + 1) :=
      (mul_le_mul_of_nonneg_right k hs0).trans (mul_le_mul_of_nonneg_left hs k0)
    have := mul_le_mul_of_nonneg_left m w
    push_cast
    linarith

end KeplerHand.Ch17
