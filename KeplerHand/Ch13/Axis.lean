module

public import KeplerHand.Ch13.Hermite
public import KeplerHand.Numerics.Tactic

/-! Chapter 13, the first table (`AxisTable`), by the argument of the paper.
The derivatives in `s` of `α₁, α₂+α₃, α₃-α₂` are `1/F, -(T+K)/((1+t)F), (T-K)/((1-t)F)`. Each is, up to sign,
a product of reciprocal powers of affine functions, by `F² = ℓ₁ℓ₂`, `ℓ₁,₂ = R ∓ (t-TK)`, `R² = (1-T²)(1-K²)`.
`f₁` and `f₃-f₂` get the cubic with double nodes `0,1`; `f₂+f₃` and `f₂` the one with nodes `0,1/2,1/2,1`;
`f₃` the average of those for `f₂+f₃` and `f₃-f₂`; `f₄` the first cubic. The entries before rounding are
evaluated by `num_bound`. -/

@[expose] public section

set_option linter.style.longLine false
open Real
namespace KeplerHand.Ax

theorem T0 : ((1:ℝ)+0)/2 = 1/2 := by norm_num
theorem Th : ((1:ℝ)+0.26)/2 = 63/100 := by norm_num

noncomputable def RR (T : ℝ) : ℝ := √((1 - T^2) * (1 - (11/27)^2))
/-- logarithmic derivatives of the affine factors; `t = K - s` -/
noncomputable def wa (T s : ℝ) : ℝ := (RR T - (11/27 - s - T * (11/27)))⁻¹
noncomputable def wb (T s : ℝ) : ℝ := -(RR T + (11/27 - s - T * (11/27)))⁻¹
noncomputable def wc (s : ℝ) : ℝ := -(1 + (11/27 - s))⁻¹
noncomputable def wd (s : ℝ) : ℝ := (1 - (11/27 - s))⁻¹

theorem s_t {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) : -0.207 ≤ 11/27 - s ∧ 11/27 - s ≤ 11/27 := by
  unfold axm at h1; constructor <;> linarith

/-- the two affine factors of `F²` -/
theorem factors {T s : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    0 < RR T - (11/27 - s - T * (11/27)) ∧ 0 < RR T + (11/27 - s - T * (11/27)) ∧
    W (11/27 - s) T = (RR T - (11/27 - s - T * (11/27))) * (RR T + (11/27 - s - T * (11/27))) := by
  obtain ⟨a, b⟩ := s_t h0 h1
  have p : 0 ≤ (1 - T^2) * (1 - (11/27:ℝ)^2) := mul_nonneg (by nlinarith) (by norm_num)
  have hR : RR T ^ 2 = (1 - T^2) * (1 - (11/27)^2) := sq_sqrt p
  have hR0 : 0 ≤ RR T := sqrt_nonneg _
  have e : W (11/27 - s) T = (RR T - (11/27 - s - T * (11/27))) * (RR T + (11/27 - s - T * (11/27))) := by
    rw [W_eq]; linear_combination -hR
  have hW := W_lb a b hT hT1
  have k := abs_lt_of_sq_lt_sq (a := 11/27 - s - T * (11/27)) (b := RR T) (by nlinarith) hR0
  obtain ⟨k1, k2⟩ := abs_lt.1 k
  exact ⟨by linarith, by linarith, e⟩

theorem ds (s : ℝ) : HasDerivAt (fun s : ℝ => 11/27 - s) (-1) s := by
  simpa using (hasDerivAt_id s).const_sub (11/27)

theorem div_iv {T s : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (fun s => iv (11/27 - s) T) (-(1/2 * wa T s + 1/2 * wb T s) * iv (11/27 - s) T) s := by
  obtain ⟨f1, f2, e⟩ := factors hT hT1 h0 h1
  have hW : 0 < W (11/27 - s) T := by rw [e]; exact mul_pos f1 f2
  have hs := sqrt_pos.2 hW
  have dW : HasDerivAt (fun s => W (11/27 - s) T) (2 * (11/27 - s - T * (11/27))) s := by
    have := (((ds s).sub_const (11/27*T)).pow 2).const_sub ((1 - T^2) * (1 - (11/27)^2))
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => W_eq _ T)).congr_deriv ?_
    push_cast; ring
  refine ((dW.sqrt hW.ne').inv hs.ne').congr_deriv ?_
  have q : wa T s + wb T s = 2 * (11/27 - s - T * (11/27)) / W (11/27 - s) T := by
    unfold wa wb; rw [e]
    have n1 := f1.ne'
    have n2 := f2.ne'
    generalize 11/27 - s - T * (11/27) = δ at *
    field_simp; ring
  rw [show 1/2 * wa T s + 1/2 * wb T s = (wa T s + wb T s) / 2 by ring, q]
  have hq := sq_sqrt hW.le
  unfold iv
  rw [show W (11/27 - s) T = √(W (11/27 - s) T) ^ 2 from hq.symm]
  rw [sqrt_sq hs.le]
  field_simp

theorem dwa {T s : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (wa T) (-(wa T s)^2) s := by
  obtain ⟨f1, -, -⟩ := factors hT hT1 h0 h1
  refine ((((ds s).sub_const (T * (11/27))).const_sub (RR T)).inv f1.ne').congr_deriv ?_
  unfold wa; field_simp
theorem dwb {T s : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (wb T) (-(wb T s)^2) s := by
  obtain ⟨-, f2, -⟩ := factors hT hT1 h0 h1
  refine ((((ds s).sub_const (T * (11/27))).const_add (RR T)).inv f2.ne').neg.congr_deriv ?_
  unfold wb; field_simp
theorem dwc {s : ℝ} (h1 : s ≤ axm) : HasDerivAt wc (-(wc s)^2) s := by
  have : (0:ℝ) < 1 + (11/27 - s) := by unfold axm at h1; linarith
  refine (((ds s).const_add 1).inv this.ne').neg.congr_deriv ?_
  unfold wc; field_simp
theorem dwd {s : ℝ} (h0 : 0 ≤ s) : HasDerivAt wd (-(wd s)^2) s := by
  have : (0:ℝ) < 1 - (11/27 - s) := by linarith
  refine (((ds s).const_sub 1).inv this.ne').congr_deriv ?_
  unfold wd; field_simp

/-- `1/F` -/
theorem ker1 {T : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) :
    Ker 0 (fun s => iv (11/27 - s) T) (wa T) (wb T) wd where
  r0 := le_rfl
  pos s h0 h1 := by
    obtain ⟨f1, f2, e⟩ := factors hT hT1 h0 h1
    exact iv_pos (by rw [e]; exact mul_pos f1 f2)
  dP s h0 h1 := (div_iv hT hT1 h0 h1).congr_deriv (by ring)
  d1 _ h0 h1 := dwa hT hT1 h0 h1
  d2 _ h0 h1 := dwb hT hT1 h0 h1
  d3 _ h0 _ := dwd h0
/-- `1/((1+t)F)` -/
theorem ker2 {T : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) :
    Ker 1 (fun s => iv (11/27 - s) T * (1 + (11/27 - s))⁻¹) (wa T) (wb T) wc where
  r0 := zero_le_one
  pos s h0 h1 := mul_pos ((ker1 hT hT1).pos s h0 h1) (inv_pos.2 (by unfold axm at h1; linarith))
  dP s h0 h1 := by
    have : (0:ℝ) < 1 + (11/27 - s) := by unfold axm at h1; linarith
    refine ((div_iv hT hT1 h0 h1).mul (((ds s).const_add 1).inv this.ne')).congr_deriv ?_
    have n := this.ne'
    simp only [Pi.inv_apply, wc]
    generalize 11/27 - s = t at *
    field_simp; ring
  d1 _ h0 h1 := dwa hT hT1 h0 h1
  d2 _ h0 h1 := dwb hT hT1 h0 h1
  d3 _ _ h1 := dwc h1
/-- `1/((1-t)F)` -/
theorem ker3 {T : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) :
    Ker 1 (fun s => iv (11/27 - s) T * (1 - (11/27 - s))⁻¹) (wa T) (wb T) wd where
  r0 := zero_le_one
  pos s h0 h1 := mul_pos ((ker1 hT hT1).pos s h0 h1) (inv_pos.2 (by linarith))
  dP s h0 h1 := by
    have : (0:ℝ) < 1 - (11/27 - s) := by linarith
    refine ((div_iv hT hT1 h0 h1).mul (((ds s).const_sub 1).inv this.ne')).congr_deriv ?_
    have n := this.ne'
    simp only [Pi.inv_apply, wd]
    generalize 11/27 - s = t at *
    field_simp; ring
  d1 _ h0 h1 := dwa hT hT1 h0 h1
  d2 _ h0 h1 := dwb hT hT1 h0 h1
  d3 _ h0 _ := dwd h0

/-! ### Derivatives of the angles in `s` -/

theorem dsA (hd : AngDeriv) {T s : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (fun s => ang (11/27 - s) (11/27) T) (iv (11/27 - s) T) s ∧
    HasDerivAt (fun s => ang (11/27) T (11/27 - s)) (-(T - 11/27*(11/27 - s)) * iv (11/27 - s) T / (1 - (11/27 - s)^2)) s ∧
    HasDerivAt (fun s => ang T (11/27 - s) (11/27)) (-(11/27 - T*(11/27 - s)) * iv (11/27 - s) T / (1 - (11/27 - s)^2)) s := by
  obtain ⟨a, b⟩ := s_t h0 h1
  have H := tri a b hT hT1
  refine ⟨(hd _ _ _ _ _ _ s (ds s) (hasDerivAt_const s (11/27)) (hasDerivAt_const s T) H).congr_deriv ?_,
    (hd _ _ _ _ _ _ s (hasDerivAt_const s (11/27)) (hasDerivAt_const s T) (ds s) H.rot).congr_deriv ?_,
    (hd _ _ _ _ _ _ s (hasDerivAt_const s T) (ds s) (hasDerivAt_const s (11/27)) H.rot.rot).congr_deriv ?_⟩
  · unfold iv W; simp [div_eq_mul_inv]
  · rw [gramD_rot]; unfold iv W; simp only [div_eq_mul_inv]; ring
  · rw [gramD_rot, gramD_rot]; unfold iv W; simp only [div_eq_mul_inv]; ring

theorem dsum (hd : AngDeriv) {T s : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (fun s => ang (11/27) T (11/27 - s) + ang T (11/27 - s) (11/27))
      (-(T + 11/27) * (iv (11/27 - s) T * (1 + (11/27 - s))⁻¹)) s := by
  obtain ⟨-, a, b⟩ := dsA hd hT hT1 h0 h1
  have p1 : (0:ℝ) < 1 + (11/27 - s) := by unfold axm at h1; linarith
  have p2 : (0:ℝ) < 1 - (11/27 - s) := by linarith
  refine (a.add b).congr_deriv ?_
  rw [show 1 - (11/27 - s)^2 = (1 + (11/27 - s)) * (1 - (11/27 - s)) by ring]
  generalize 11/27 - s = t at *
  field_simp; ring
theorem ddiff (hd : AngDeriv) {T s : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (fun s => ang T (11/27 - s) (11/27) - ang (11/27) T (11/27 - s))
      ((T - 11/27) * (iv (11/27 - s) T * (1 - (11/27 - s))⁻¹)) s := by
  obtain ⟨-, a, b⟩ := dsA hd hT hT1 h0 h1
  have p1 : (0:ℝ) < 1 + (11/27 - s) := by unfold axm at h1; linarith
  have p2 : (0:ℝ) < 1 - (11/27 - s) := by linarith
  refine (b.sub a).congr_deriv ?_
  rw [show 1 - (11/27 - s)^2 = (1 + (11/27 - s)) * (1 - (11/27 - s)) by ring]
  generalize 11/27 - s = t at *
  field_simp; ring

theorem ddiff' (hd : AngDeriv) {T s : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (fun s => -(ang T (11/27 - s) (11/27) - ang (11/27) T (11/27 - s)))
      (-(T - 11/27) * (iv (11/27 - s) T * (1 - (11/27 - s))⁻¹)) s :=
  (ddiff hd hT hT1 h0 h1).neg.congr_deriv (neg_mul _ _).symm

/-! ### The cubics before rounding -/


theorem avg2 {L E U V L' E' U' V' x : ℝ} :
    axCubic L E U V x + axCubic L' E' U' V' x = 2 * axCubic ((L+L')/2) ((E+E')/2) ((U+U')/2) ((V+V')/2) x := by
  unfold axCubic; ring

theorem half_le {L E U V L' E' U' V' x c R : ℝ} (k : c * (2 * axCubic L E U V x) ≤ R) (hc : 0 ≤ c)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hL : L' ≤ L) (hE : E' ≤ E) (hU : U ≤ U') (hV : V ≤ V') :
    c * axCubic L' E' U' V' x ≤ R / 2 := by
  have := mul_le_mul_of_nonneg_left (cubic_mono h0 h1 hL hE hU hV) hc
  linarith

/-- `iv` and the three logarithmic derivatives, spelled out for the evaluation -/
syntax "axnum" : tactic
macro_rules
  | `(tactic| axnum) => `(tactic| (
      simp only [Kd, wa, wb, wc, wd, RR, iv, W, axm]
      num_bound (prec := 80)))

theorem f1_0 (hd : AngDeriv) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    axm * x * axCubic 1.308 1.312 0.145 0.163 x ≤ axA1 0 (axm * x) - axA1 0 0 := by
  unfold axA1; rw [T0]
  have k := avg_dbl (ker1 (T := 1/2) (by norm_num) (by norm_num)) zero_le_one
    (fun s a b => (dsA hd (by norm_num) (by norm_num) a b).1.congr_deriv (one_mul _).symm) h0 h1
  refine le_trans (mul_le_mul_of_nonneg_left (cubic_mono h0 h1 ?_ ?_ ?_ ?_) (mul_nonneg axm_pos.le h0)) k <;> axnum
theorem f1_h (hd : AngDeriv) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    axm * x * axCubic 1.442 1.508 0.205 0.290 x ≤ axA1 0.26 (axm * x) - axA1 0.26 0 := by
  unfold axA1; rw [Th]
  have k := avg_dbl (ker1 (T := 63/100) (by norm_num) (by norm_num)) zero_le_one
    (fun s a b => (dsA hd (by norm_num) (by norm_num) a b).1.congr_deriv (one_mul _).symm) h0 h1
  refine le_trans (mul_le_mul_of_nonneg_left (cubic_mono h0 h1 ?_ ?_ ?_ ?_) (mul_nonneg axm_pos.le h0)) k <;> axnum

theorem f2_0 (hd : AngDeriv) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    axm * x * axCubic (-0.525) (-0.630) (-0.111) (-0.151) x ≤ axA2 0 (axm * x) - axA2 0 0 := by
  unfold axA2; rw [T0]
  have k1 := avg_mid (ker2 (T := 1/2) (by norm_num) (by norm_num)) (κ := 1/2 + 11/27) (by norm_num)
    (fun s a b => dsum hd (by norm_num) (by norm_num) a b) h0 h1
  have k2 := avg_mid (ker3 (T := 1/2) (by norm_num) (by norm_num)) (κ := 1/2 - 11/27) (by norm_num)
    (fun s a b => ddiff' hd (by norm_num) (by norm_num) a b) h0 h1
  have k := add_le_add k1 k2
  rw [← mul_add, avg2] at k
  refine le_trans (half_le k (mul_nonneg axm_pos.le h0) h0 h1 ?_ ?_ ?_ ?_) (le_of_eq ?_)
  rotate_left 4
  · ring
  all_goals axnum
theorem f2_h (hd : AngDeriv) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    axm * x * axCubic (-0.803) (-0.932) (-0.204) (-0.284) x ≤ axA2 0.26 (axm * x) - axA2 0.26 0 := by
  unfold axA2; rw [Th]
  have k1 := avg_mid (ker2 (T := 63/100) (by norm_num) (by norm_num)) (κ := 63/100 + 11/27) (by norm_num)
    (fun s a b => dsum hd (by norm_num) (by norm_num) a b) h0 h1
  have k2 := avg_mid (ker3 (T := 63/100) (by norm_num) (by norm_num)) (κ := 63/100 - 11/27) (by norm_num)
    (fun s a b => ddiff' hd (by norm_num) (by norm_num) a b) h0 h1
  have k := add_le_add k1 k2
  rw [← mul_add, avg2] at k
  refine le_trans (half_le k (mul_nonneg axm_pos.le h0) h0 h1 ?_ ?_ ?_ ?_) (le_of_eq ?_)
  rotate_left 4
  · ring
  all_goals axnum

theorem f3_0 (hd : AngDeriv) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    axm * x * axCubic (-0.320) (-0.490) (-0.051) (-0.115) x ≤ axA3 0 (axm * x) - axA3 0 0 := by
  unfold axA3; rw [T0]
  have k1 := avg_mid (ker2 (T := 1/2) (by norm_num) (by norm_num)) (κ := 1/2 + 11/27) (by norm_num)
    (fun s a b => dsum hd (by norm_num) (by norm_num) a b) h0 h1
  have k2 := avg_dbl (ker3 (T := 1/2) (by norm_num) (by norm_num)) (κ := 1/2 - 11/27) (by norm_num)
    (fun s a b => ddiff hd (by norm_num) (by norm_num) a b) h0 h1
  have k := add_le_add k1 k2
  rw [← mul_add, avg2] at k
  refine le_trans (half_le k (mul_nonneg axm_pos.le h0) h0 h1 ?_ ?_ ?_ ?_) (le_of_eq ?_)
  rotate_left 4
  · ring
  all_goals axnum
theorem f3_h (hd : AngDeriv) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    axm * x * axCubic (-0.261) (-0.548) (-0.037) (-0.172) x ≤ axA3 0.26 (axm * x) - axA3 0.26 0 := by
  unfold axA3; rw [Th]
  have k1 := avg_mid (ker2 (T := 63/100) (by norm_num) (by norm_num)) (κ := 63/100 + 11/27) (by norm_num)
    (fun s a b => dsum hd (by norm_num) (by norm_num) a b) h0 h1
  have k2 := avg_dbl (ker3 (T := 63/100) (by norm_num) (by norm_num)) (κ := 63/100 - 11/27) (by norm_num)
    (fun s a b => ddiff hd (by norm_num) (by norm_num) a b) h0 h1
  have k := add_le_add k1 k2
  rw [← mul_add, avg2] at k
  refine le_trans (half_le k (mul_nonneg axm_pos.le h0) h0 h1 ?_ ?_ ?_ ?_) (le_of_eq ?_)
  rotate_left 4
  · ring
  all_goals axnum

/-! ### The edge function `f₄`: expand `s(s-a)/√(c+s)` in powers `3/2, 1/2, -1/2` of `c+s` -/

/-- `ρ = √(c+mx)`, `q = 1/ρ` -/
noncomputable def rho (x : ℝ) : ℝ := √(16/27 + axm * x)
theorem rho_pos {x : ℝ} (h : 0 ≤ x) : 0 < rho x :=
  sqrt_pos.2 (by have := mul_nonneg axm_pos.le h; linarith)
theorem rho_sq {x : ℝ} (h : 0 ≤ x) : rho x ^ 2 = 16/27 + axm * x :=
  sq_sqrt (by have := mul_nonneg axm_pos.le h; linarith)
theorem drho {x : ℝ} (h : 0 ≤ x) : HasDerivAt rho (axm / 2 * (rho x)⁻¹) x := by
  have hp : 0 < 16/27 + axm * x := by have := mul_nonneg axm_pos.le h; linarith
  have := (((hasDerivAt_id x).const_mul axm).const_add (16/27)).sqrt hp.ne'
  refine this.congr_deriv ?_
  unfold rho; simp only [id]; field_simp
theorem dq {x : ℝ} (h : 0 ≤ x) : HasDerivAt (fun x => (rho x)⁻¹) (-axm / 2 * (rho x)⁻¹ ^ 3) x := by
  have hp := rho_pos h
  refine ((drho h).inv hp.ne').congr_deriv ?_
  field_simp

/-- `f₄` up to the factor `1/√(2ac)`, with `b₁ = 2c+a`, `b₂ = c(c+a)` -/
theorem chain4 (b1 b2 C : ℝ) : Chain
    (fun x => C * (rho x ^ 3 - b1 * rho x + b2 * (rho x)⁻¹))
    (fun x => C * axm * (3/2 * rho x - b1/2 * (rho x)⁻¹ - b2/2 * (rho x)⁻¹ ^ 3))
    (fun x => C * axm^2 * (3/4 * (rho x)⁻¹ + b1/4 * (rho x)⁻¹ ^ 3 + 3/4 * b2 * (rho x)⁻¹ ^ 5))
    (fun x => C * axm^3 * (-3/8 * (rho x)⁻¹ ^ 3 - 3/8 * b1 * (rho x)⁻¹ ^ 5 - 15/8 * b2 * (rho x)⁻¹ ^ 7))
    (fun x => C * axm^4 * (9/16 * (rho x)⁻¹ ^ 5 + 15/16 * b1 * (rho x)⁻¹ ^ 7 + 105/16 * b2 * (rho x)⁻¹ ^ 9)) := by
  constructor <;> intro x a _
  · have hp := rho_pos a
    refine ((((drho a).pow 3).sub ((drho a).const_mul b1)).add ((dq a).const_mul b2) |>.const_mul C).congr_deriv ?_
    push_cast; field_simp; ring
  · refine ((((drho a).const_mul (3/2)).sub ((dq a).const_mul (b1/2))).sub (((dq a).pow 3).const_mul (b2/2)) |>.const_mul (C*axm)).congr_deriv ?_
    push_cast; ring
  · refine ((((dq a).const_mul (3/4)).add (((dq a).pow 3).const_mul (b1/4))).add (((dq a).pow 5).const_mul (3/4*b2)) |>.const_mul (C*axm^2)).congr_deriv ?_
    push_cast; ring
  · refine ((((dq a).pow 3).const_mul (-3/8) |>.sub (((dq a).pow 5).const_mul (3/8*b1))).sub (((dq a).pow 7).const_mul (15/8*b2)) |>.const_mul (C*axm^3)).congr_deriv ?_
    push_cast; ring

theorem f4_cubic {a : ℝ} (ha : 0 < a) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    let C := (√(2 * a * (16/27)))⁻¹
    let E := C * axm * (axm - a) * (rho 1)⁻¹
    let D0 := C * axm * (-a) * (rho 0)⁻¹
    let D1 := C * axm * (3/2 * rho 1 - (32/27 + a)/2 * (rho 1)⁻¹ - (16/27*(16/27 + a))/2 * (rho 1)⁻¹ ^ 3)
    axm * x * axCubic 0 E (E - D0) (D1 - E) x ≤
      (axm * x)^2 * (axm * x - a) / √(2 * a * (16/27) * (16/27 + axm * x)) := by
  intro C E D0 D1
  have hC : 0 < C := inv_pos.2 (sqrt_pos.2 (by positivity))
  have k := herm_dbl (chain4 (32/27 + a) (16/27*(16/27 + a)) C) (fun y a' _ => by
    have := rho_pos a'; have := axm_pos; positivity) h0 h1
  have form : ∀ y, 0 ≤ y → C * (rho y ^ 3 - (32/27 + a) * rho y + 16/27*(16/27 + a) * (rho y)⁻¹)
      = C * (axm * y) * (axm * y - a) * (rho y)⁻¹ := by
    intro y hy
    have hp := rho_pos hy
    have hs := rho_sq hy
    have : axm * y = rho y ^ 2 - 16/27 := by linarith
    rw [mul_assoc C, this]; field_simp; ring
  have d0 : C * axm * (3/2 * rho 0 - (32/27 + a)/2 * (rho 0)⁻¹ - (16/27*(16/27 + a))/2 * (rho 0)⁻¹ ^ 3) = D0 := by
    have hp := rho_pos (x := 0) le_rfl
    have hs := rho_sq (x := 0) le_rfl
    rw [mul_zero, add_zero] at hs
    simp only [D0]
    have e3 : (rho 0)⁻¹ ^ 3 = (rho 0)⁻¹ * (27/16) := by
      rw [pow_succ', inv_pow, hs]; norm_num
    have e1 : rho 0 = (rho 0)⁻¹ * (16/27) := by rw [← hs]; field_simp
    rw [e3]; nth_rw 1 [e1]; ring
  simp only [form 0 le_rfl, form 1 zero_le_one, form x h0, mul_zero, zero_mul, mul_one, sub_zero] at k
  rw [d0] at k
  have hx : (axm * x)^2 * (axm * x - a) / √(2 * a * (16/27) * (16/27 + axm * x))
      = axm * x * (C * (axm * x) * (axm * x - a) * (rho x)⁻¹) := by
    rw [sqrt_mul (by positivity), div_eq_mul_inv, mul_inv]
    simp only [C, rho]; ring
  rw [hx]
  exact mul_le_mul_of_nonneg_left k (mul_nonneg axm_pos.le h0)

theorem f4_0 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    axm * x * axCubic 0 0.083 0.602 0.426 x ≤ axE 0 (axm * x) := by
  have k := f4_cubic (a := 1/2) (by norm_num) h0 h1
  unfold axE
  rw [show ((1:ℝ) - 0)/2 = 1/2 by norm_num]
  refine le_trans (mul_le_mul_of_nonneg_left (cubic_mono h0 h1 le_rfl ?_ ?_ ?_) (mul_nonneg axm_pos.le h0)) k
  all_goals simp only [rho, axm]; num_bound (prec := 80)
theorem f4_h (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    axm * x * axCubic 0 0.206 0.653 0.467 x ≤ axE 0.26 (axm * x) := by
  have k := f4_cubic (a := 37/100) (by norm_num) h0 h1
  unfold axE
  rw [show ((1:ℝ) - 0.26)/2 = 37/100 by norm_num]
  refine le_trans (mul_le_mul_of_nonneg_left (cubic_mono h0 h1 le_rfl ?_ ?_ ?_) (mul_nonneg axm_pos.le h0)) k
  all_goals simp only [rho, axm]; num_bound (prec := 80)

theorem axisTable (hd : AngDeriv) : AxisTable :=
  ⟨f1_0 hd, f2_0 hd, f3_0 hd, f4_0, f1_h hd, f2_h hd, f3_h hd, f4_h⟩

end KeplerHand.Ax
