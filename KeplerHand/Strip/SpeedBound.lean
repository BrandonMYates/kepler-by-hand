module

public import KeplerHand.Strip.Bern
public import KeplerHand.Trig.Bounds

/-! Chapter 16, "The two angular speeds": the proof of (1) as in the text. With
`sp t v T = (a - d v)/((1-v²) F)`, `a = 1 - T`, `d = v - t`, one has `P = sp t v T`, `Q = sp v t T`. -/

@[expose] public section

namespace KeplerHand.Strip
open StripBern Real

noncomputable def sp (t v T : ℝ) : ℝ := (1 - T - (v - t) * v) / ((1 - v ^ 2) * √(gramD t v T))

/-- nonnegative derivative on a segment -/
theorem mono_of {f f' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hd : ∀ σ, p ≤ σ → σ ≤ q → HasDerivAt f (f' σ) σ)
    (h0 : ∀ σ, p ≤ σ → σ ≤ q → 0 ≤ f' σ) : f p ≤ f q := by
  have : MonotoneOn f (Set.Icc p q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
      (fun σ hσ => (hd σ hσ.1 hσ.2).continuousAt.continuousWithinAt)
      (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rw [interior_Icc] at hσ
      exact (hd σ hσ.1.le hσ.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hσ
      rw [(hd σ hσ.1.le hσ.2.le).deriv]; exact h0 σ hσ.1.le hσ.2.le
  exact this ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq

/-- quotient rule for `N / (c √D)` -/
theorem quot {N D : ℝ → ℝ} {N' D' c x : ℝ} (hc : 0 < c) (hD : 0 < D x) (h1 : HasDerivAt N N' x)
    (h2 : HasDerivAt D (2 * D') x) :
    HasDerivAt (fun x => N x / (c * √(D x))) ((N' * D x - N x * D') / (c * √(D x) ^ 3)) x := by
  have hs := sqrt_pos.2 hD
  have := h1.div ((h2.sqrt hD.ne').const_mul c) (by positivity)
  refine this.congr_deriv ?_
  have e := sq_sqrt hD.le
  generalize √(D x) = q at *
  rw [← e]; field_simp

/-- the derivative identities of Chapter 11: `F³ P_T = -(a + d t)` and `F³ P_t = a (t + v)` -/
theorem sp_T {t v T : ℝ} (hv : 0 < 1 - v ^ 2) (hD : 0 < gramD t v T) :
    HasDerivAt (fun T => sp t v T) (-(1 - T + (v - t) * t) / √(gramD t v T) ^ 3) T := by
  have h1 : HasDerivAt (fun T => 1 - T - (v - t) * v) (-1) T := by
    simpa using ((hasDerivAt_id T).const_sub 1).sub_const ((v - t) * v)
  have h2 : HasDerivAt (fun T => gramD t v T) (2 * (t * v - T)) T := by
    unfold gramD
    refine ((((((hasDerivAt_id T).const_mul (2 * t * v)).const_add 1).sub_const (t ^ 2)).sub_const
      (v ^ 2)).sub ((hasDerivAt_id T).pow 2)).congr_deriv ?_
    simp; ring
  refine (quot hv hD h1 h2).congr_deriv ?_
  have hs := sqrt_pos.2 hD
  rw [div_eq_div_iff (by positivity) (by positivity)]
  unfold gramD; ring
theorem sp_t {t v T : ℝ} (hv : 0 < 1 - v ^ 2) (hD : 0 < gramD t v T) :
    HasDerivAt (fun t => sp t v T) ((1 - T) * (t + v) / √(gramD t v T) ^ 3) t := by
  have h1 : HasDerivAt (fun t => 1 - T - (v - t) * v) v t := by
    refine ((((hasDerivAt_id t).const_sub v).mul_const v).const_sub (1 - T)).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun t => gramD t v T) (2 * (v * T - t)) t := by
    unfold gramD
    refine (((((((hasDerivAt_id t).const_mul 2).mul_const v).mul_const T).const_add 1).sub
      ((hasDerivAt_id t).pow 2)).sub_const (v ^ 2) |>.sub_const (T ^ 2)).congr_deriv ?_
    simp; ring
  refine (quot (N := fun t => 1 - T - (v - t) * v) (D := fun t => gramD t v T) (x := t) hv hD h1 h2).congr_deriv ?_
  have hs := sqrt_pos.2 hD
  rw [div_eq_div_iff (by positivity) (by positivity)]
  unfold gramD; ring

/-! ### The three checks at `T = .63`

Bernstein coefficients in `s` on `[0,.615]`, degrees 4, 8, 8, are at least 7251, 2, 728 millionths. -/
namespace C
def q (r : ℚ) : E := E.c r
def s : E := E.x
def t : E := q (11/27) - s
def x : E := q (5/54) + s
def p : E := q (71/100) - q (94/100) * x
def qq : E := q (664/1000) - q (276/1000) * x
/-- `D = F²` at `v = K`, `T = .63` -/
def D : E := q 1 + q (2 * (11/27) * (63/100)) * t - E.sq t - q ((11/27) ^ 2) - q ((63/100) ^ 2)
def e1 : E := E.sq (q (37/100) - q (11/27) * s) - E.sq (q (608/729) * p) * D - q (7251/1000000)
def e2 : E := E.sq ((q (37/100) - q (1/2) * x) * (D + q (5/54) * (q (11/27) - q (63/100) * t)))
  - E.sq (q (3/4) * p) * (E.sq D * D) - q (2/1000000)
def e3 : E := E.sq (q (37/100) + t * s) - E.sq ((q 1 - E.sq t) * qq) * D - q (728/1000000)
end C
macro "csimp" "at" h:ident : tactic => `(tactic| (simp only [C.q, C.s, C.t, C.x, C.p, C.qq, C.D, C.e1, C.e2, C.e3,
  E.val_add, E.val_sub, E.val_mul, E.val_sq, E.val_c, E.val_x] at $h:ident; push_cast at $h:ident))

theorem chk1 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 615/1000) : 0 ≤ E.val s 0 0 C.e1 :=
  bern_nonneg _ 0 (615/1000) 0 1 0 1 (by decide +kernel) s 0 0 (by simpa using h0) (by push_cast; exact h1)
    (by simp) (by simp) (by simp) (by simp)
theorem chk2 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 615/1000) : 0 ≤ E.val s 0 0 C.e2 :=
  bern_nonneg _ 0 (615/1000) 0 1 0 1 (by decide +kernel) s 0 0 (by simpa using h0) (by push_cast; exact h1)
    (by simp) (by simp) (by simp) (by simp)
theorem chk3 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 615/1000) : 0 ≤ E.val s 0 0 C.e3 :=
  bern_nonneg _ 0 (615/1000) 0 1 0 1 (by decide +kernel) s 0 0 (by simpa using h0) (by push_cast; exact h1)
    (by simp) (by simp) (by simp) (by simp)

/-- the range of the dots -/
structure Rg (t v T : ℝ) : Prop where
  t0 : -(2076/10000) ≤ t
  t1 : t ≤ 11/27
  v0 : 11/27 ≤ v
  v1 : v ≤ 1/2
  T0 : 1/2 ≤ T
  T1 : T ≤ 63/100

variable {t v T : ℝ}
/-- `F² > .179` by separate concavity and the corners -/
theorem det_lo (h : Rg t v T) : 0.179 ≤ gramD t v T :=
  gramBox 0.179 _ _ _ _ _ _ t v T h.t0 h.t1 h.v0 h.v1 h.T0 h.T1 (by unfold gramD; norm_num)
    (by unfold gramD; norm_num) (by unfold gramD; norm_num) (by unfold gramD; norm_num)
    (by unfold gramD; norm_num) (by unfold gramD; norm_num) (by unfold gramD; norm_num)
    (by unfold gramD; norm_num)
theorem det_pos (h : Rg t v T) : 0 < gramD t v T := lt_of_lt_of_le (by norm_num) (det_lo h)
/-- at `T = 1/2` it exceeds `.352` (the text has `.353` for `x ≤ .707`) -/
theorem det_half (h : Rg t v (1/2)) : 0.352 ≤ gramD t v (1/2) :=
  gramBox 0.352 _ _ _ _ (1/2) (1/2) t v (1/2) h.t0 h.t1 h.v0 h.v1 le_rfl le_rfl
    (by unfold gramD; norm_num)
    (by unfold gramD; norm_num) (by unfold gramD; norm_num) (by unfold gramD; norm_num)
    (by unfold gramD; norm_num) (by unfold gramD; norm_num) (by unfold gramD; norm_num)
    (by unfold gramD; norm_num)
theorem det_swap (t v T : ℝ) : gramD v t T = gramD t v T := by unfold gramD; ring
theorem vv (h : Rg t v T) : 0 < 1 - v ^ 2 := by nlinarith [h.v0, h.v1]
theorem tt (h : Rg t v T) : 0 < 1 - t ^ 2 := by nlinarith [h.t0, h.t1]
theorem Rg.atT (h : Rg t v T) {T' : ℝ} (a : 1/2 ≤ T') (b : T' ≤ 63/100) : Rg t v T' :=
  ⟨h.t0, h.t1, h.v0, h.v1, a, b⟩
theorem Rg.atv (h : Rg t v T) {v' : ℝ} (a : 11/27 ≤ v') (b : v' ≤ 1/2) : Rg t v' T :=
  ⟨h.t0, h.t1, a, b, h.T0, h.T1⟩
/-- the two numerators in the derivatives are nonnegative -/
theorem num1 (h : Rg t v T) : 0 ≤ 1 - T + (v - t) * t := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  rcases le_total 0 t with g | g
  · nlinarith [mul_nonneg g (by linarith : 0 ≤ v - t)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ -t) (by linarith : 0 ≤ v - t)]
theorem num2 (h : Rg t v T) : 0 ≤ 1 - T - (v - t) * v := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  nlinarith [mul_nonneg (by linarith : 0 ≤ v - 11/27) (by linarith : 0 ≤ v - t)]

/-! ### Upper bounds: decrease `T` to `1/2` -/
theorem quot_le {N c D q : ℝ} (hc : 0 < c) (hD : 0 < D) (hq : 0 ≤ q) (h : N ^ 2 ≤ (q * c) ^ 2 * D) :
    N / (c * √D) ≤ q := by
  have hs := sqrt_pos.2 hD
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [show (q * (c * √D)) ^ 2 = (q * c) ^ 2 * √D ^ 2 by ring, sq_sqrt hD.le]; exact h
theorem le_quot {N c D q : ℝ} (hc : 0 < c) (hD : 0 < D) (hN : 0 ≤ N) (h : (q * c) ^ 2 * D ≤ N ^ 2) :
    q ≤ N / (c * √D) := by
  have hs := sqrt_pos.2 hD
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ hN
  rw [show (q * (c * √D)) ^ 2 = (q * c) ^ 2 * √D ^ 2 by ring, sq_sqrt hD.le]; exact h

theorem P_dec (h : Rg t v T) {T₁ : ℝ} (h1 : 1/2 ≤ T₁) (h2 : T₁ ≤ T) : sp t v T ≤ sp t v T₁ := by
  have := mono_of (f := fun T => -sp t v T) h2 (fun σ a b => by
    have r := h.atT (T' := σ) (by linarith) (by linarith [h.T1])
    exact (sp_T (vv r) (det_pos r)).neg) (fun σ a b => by
    have r := h.atT (T' := σ) (by linarith) (by linarith [h.T1])
    have := num1 r
    rw [neg_div, neg_neg]; positivity)
  simpa using this
theorem Q_dec (h : Rg t v T) {T₁ : ℝ} (h1 : 1/2 ≤ T₁) (h2 : T₁ ≤ T) : sp v t T ≤ sp v t T₁ := by
  have := mono_of (f := fun T => -sp v t T) h2 (fun σ a b => by
    have r := h.atT (T' := σ) (by linarith) (by linarith [h.T1])
    exact (sp_T (tt r) (by rw [det_swap]; exact det_pos r)).neg) (fun σ a b => by
    have r := h.atT (T' := σ) (by linarith) (by linarith [h.T1])
    have := num2 r
    rw [neg_div, neg_neg, show 1 - σ + (t - v) * v = 1 - σ - (v - t) * v by ring]; positivity)
  simpa using this

theorem P_le (h : Rg t v T) : sp t v T ≤ 1.2 := by
  refine (P_dec h le_rfl h.T0).trans ?_
  have r := h.atT (T' := 1/2) le_rfl (by norm_num)
  have hD := det_half r
  obtain ⟨a, b, c, d, -, -⟩ := h
  refine quot_le (vv r) (det_pos r) (by norm_num) ?_
  have n1 : 1 - 1/2 - (v - t) * v ≤ 1/2 := by nlinarith
  have n0 := num2 r
  have c1 : (3/4 : ℝ) ≤ 1 - v ^ 2 := by nlinarith
  calc (1 - 1/2 - (v - t) * v) ^ 2 ≤ (1/2) ^ 2 := pow_le_pow_left₀ n0 n1 2
    _ ≤ (1.2 * (3/4)) ^ 2 * 0.352 := by norm_num
    _ ≤ (1.2 * (1 - v ^ 2)) ^ 2 * gramD t v (1/2) := by gcongr
theorem Q_le (h : Rg t v T) : sp v t T ≤ 1.2 := by
  refine (Q_dec h le_rfl h.T0).trans ?_
  have r := h.atT (T' := 1/2) le_rfl (by norm_num)
  have hD := det_half r
  obtain ⟨a, b, c, d, -, -⟩ := h
  refine quot_le (tt r) (by rw [det_swap]; exact det_pos r) (by norm_num) ?_
  rw [det_swap]
  have n1 : 1 - 1/2 - (t - v) * t ≤ 9/16 := by nlinarith [sq_nonneg (v - 2 * t)]
  have n0 : 0 ≤ 1 - 1/2 - (t - v) * t := by have := num1 r; linarith
  have c1 : (608/729 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
  calc (1 - 1/2 - (t - v) * t) ^ 2 ≤ (9/16) ^ 2 := pow_le_pow_left₀ n0 n1 2
    _ ≤ (1.2 * (608/729)) ^ 2 * 0.352 := by norm_num
    _ ≤ (1.2 * (1 - t ^ 2)) ^ 2 * gramD t v (1/2) := by gcongr

/-! ### Lower bounds: `F³ ≤ a`, and `-P_T ≥ 1`, `-Q_T ≥ 1 - K s/.37` -/
theorem cube_le {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (h : D ^ 3 ≤ a ^ 2) : √D ^ 3 ≤ a := by
  apply le_of_sq_le_sq _ ha
  calc (√D ^ 3) ^ 2 = (√D ^ 2) ^ 3 := by ring
    _ = D ^ 3 := by rw [sq_sqrt hD]
    _ ≤ a ^ 2 := h
/-- `F² ≤ a(2-a)(1-K²)`, hence `F³ ≤ a` -/
theorem F3_le (h : Rg t v T) : √(gramD t v T) ^ 3 ≤ 1 - T := by
  have hD := det_pos h
  have h1 : gramD t v T ≤ (1 - T) * (1 + T) * (608/729) := by
    obtain ⟨a, b, c, d, e, f⟩ := h
    have : 0 ≤ (v ^ 2 - (11/27) ^ 2) * (1 - T ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
    unfold gramD; nlinarith [sq_nonneg (t - v * T)]
  have hT : 0 ≤ 1 - T := by linarith [h.T1]
  apply cube_le hD.le hT
  have h2 : (1 - T) * (1 + T) ^ 3 ≤ 27/16 := by
    have e : 0 ≤ T - 1/2 := by linarith [h.T0]
    have : 27/16 - (1 - T) * (1 + T) ^ 3 = 9/2 * (T - 1/2) ^ 2 + 4 * (T - 1/2) ^ 3 + (T - 1/2) ^ 4 := by ring
    have : 0 ≤ 9/2 * (T - 1/2) ^ 2 + 4 * (T - 1/2) ^ 3 + (T - 1/2) ^ 4 := by positivity
    linarith
  calc gramD t v T ^ 3 ≤ ((1 - T) * (1 + T) * (608/729)) ^ 3 := pow_le_pow_left₀ hD.le h1 3
    _ = (1 - T) ^ 2 * (((1 - T) * (1 + T) ^ 3) * (608/729) ^ 3) := by ring
    _ ≤ (1 - T) ^ 2 * (27/16 * (608/729) ^ 3) := by gcongr
    _ ≤ (1 - T) ^ 2 * 1 := by gcongr; norm_num
    _ = (1 - T) ^ 2 := by ring

theorem F3_le' (h : Rg t v T) : √(gramD t v T) ^ 3 ≤ 1 - T + (v - t) * t := by
  rcases le_total 0 t with g | g
  · have : 0 ≤ (v - t) * t := mul_nonneg (by linarith [h.v0, h.t1]) g
    linarith [F3_le h]
  -- `t = -z ≤ 0`
  have hD := det_pos h
  obtain ⟨a, b, c, d, e, f⟩ := h
  set B := (1 - T) * (1 + T) - (11/27) ^ 2 + 1/100 + (11/27 + 1/5) * t with hB
  have h1 : gramD t v T ≤ B := by
    have k1 : 0 ≤ (-t) * (2 * v * T - 11/27) := mul_nonneg (by linarith) (by nlinarith)
    unfold gramD; rw [hB]; nlinarith [sq_nonneg (t + 1/10)]
  have b1 : 32/100 ≤ B := by rw [hB]; nlinarith
  have b2 : B ≤ 595/1000 := by rw [hB]; nlinarith
  have h2 : √(gramD t v T) ^ 3 ≤ B - 128/1000 := by
    apply cube_le hD.le (by linarith)
    refine (pow_le_pow_left₀ hD.le h1 3).trans ?_
    -- `B^{3/2} ≤ B - .128` between the endpoints
    have : 0 ≤ (B - 32/100) * (595/1000 - B) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h3 : (-t) * v ≤ (-t) * (1/2) := by gcongr; linarith
  have h4 : t * t ≤ (-t) * (2076/10000) := by nlinarith
  rw [hB] at h2
  nlinarith [sq_nonneg (1 - T - 1/2)]

/-- the tangent to `1/F` in `v` at `K`: here `e = (v-K)(K-Tt)`, `m = v - K` -/
theorem tan_aux {D0 D1 e m q F : ℝ} (hD0 : 0 ≤ D0) (he : 0 ≤ e) (hq : 0 ≤ q) (sq : q ^ 2 = D0)
    (sF : F ^ 2 = D1) (eD : D1 = D0 - 2 * e - m ^ 2) : F * (D0 + e) ≤ q ^ 3 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sF, show (q ^ 3) ^ 2 = (q ^ 2) ^ 3 by ring, sq, eD]
  have : 0 ≤ m ^ 2 * (D0 + e) ^ 2 := by positivity
  have : 0 ≤ D0 * e ^ 2 := by positivity
  have : 0 ≤ e ^ 3 := by positivity
  have : D0 ^ 3 - (D0 - 2 * e - m ^ 2) * (D0 + e) ^ 2 =
    3 * (D0 * e ^ 2) + 2 * e ^ 3 + m ^ 2 * (D0 + e) ^ 2 := by ring
  linarith
/-- concavity in `v` on `[K,1/2]` after clearing the denominator -/
theorem conc_aux {t v c0 D0 q p : ℝ} (hm : 11/27 ≤ v) (hn : v ≤ 1/2) (ht : t ≤ v) (hc : 0 ≤ c0) (hD0 : 0 ≤ D0)
    (sq : q ^ 2 = D0) (hpq : p * q ≤ 1)
    (g1 : 0 ≤ (1 - 63/100 - (11/27 - t) * (11/27)) * D0 - p * (608/729) * q ^ 3)
    (g2 : 0 ≤ (1 - 63/100 - (1/2 - t) * (1/2)) * (D0 + 5/54 * c0) - p * (3/4) * q ^ 3) :
    0 ≤ (1 - 63/100 - (v - t) * v) * (D0 + (v - 11/27) * c0) - p * (1 - v ^ 2) * q ^ 3 := by
  have S1 : 0 ≤ D0 * (1 - p * q) := mul_nonneg hD0 (by linarith)
  have S2 : 0 ≤ c0 * (v + 1/2 - t) := mul_nonneg hc (by linarith)
  have hm' : 0 ≤ v - 11/27 := by linarith
  have hn' : 0 ≤ 1/2 - v := by linarith
  have key : 5/54 * ((1 - 63/100 - (v - t) * v) * (D0 + (v - 11/27) * c0) - p * (1 - v ^ 2) * q ^ 3) =
      (1/2 - v) * ((1 - 63/100 - (11/27 - t) * (11/27)) * D0 - p * (608/729) * q ^ 3)
      + (v - 11/27) * ((1 - 63/100 - (1/2 - t) * (1/2)) * (D0 + 5/54 * c0) - p * (3/4) * q ^ 3)
      + 5/54 * ((v - 11/27) * (1/2 - v) * (D0 * (1 - p * q) + c0 * (v + 1/2 - t))) := by
    rw [show D0 * (1 - p * q) = D0 - p * q ^ 3 by rw [show q ^ 3 = q ^ 2 * q by ring, sq]; ring]
    ring
  have := mul_nonneg hn' g1
  have := mul_nonneg hm' g2
  have := mul_nonneg (mul_nonneg hm' hn') (add_nonneg S1 S2)
  linarith

set_option maxHeartbeats 1000000 in
/-- the lower bound for `P` at `T = .63`; here `s = K - t ∈ [0,.615]` -/
theorem P63 (h : Rg t v (63/100)) (ht : -(615/1000 - 11/27) ≤ t) : 0.71 - 0.94 * (1/2 - t) ≤ sp t v (63/100) := by
  have c1 := chk1 (s := 11/27 - t) (by linarith [h.t1]) (by linarith)
  have c2 := chk2 (s := 11/27 - t) (by linarith [h.t1]) (by linarith)
  csimp at c1
  csimp at c2
  have hD := det_pos h
  have r0 := h.atv (v' := 11/27) le_rfl (by norm_num)
  have hD0 := det_pos r0
  have hv := vv h
  have hN := num2 h
  obtain ⟨a, b, c, d, -, -⟩ := h
  have eD : gramD t v (63/100) = gramD t (11/27) (63/100) - 2 * ((v - 11/27) * (11/27 - 63/100 * t))
      - (v - 11/27) ^ 2 := by unfold gramD; ring
  have eD0 : gramD t (11/27) (63/100) = 1 + 2 * (11/27) * (63/100) * t - t ^ 2 - (11/27) ^ 2 - (63/100) ^ 2 := by
    unfold gramD; ring
  have hD1 : gramD t (11/27) (63/100) ≤ 1 := by rw [eD0]; nlinarith
  have hq := sqrt_pos.2 hD0
  have hF := sqrt_pos.2 hD
  have sq := sq_sqrt hD0.le
  have sF := sq_sqrt hD.le
  have hq1 : √(gramD t (11/27) (63/100)) ≤ 1 := sqrt_le_one.2 hD1
  set c0 := 11/27 - 63/100 * t with hc0
  have hc0p : 0 < c0 := by rw [hc0]; linarith
  set D0 := gramD t (11/27) (63/100) with hD0def
  set D1 := gramD t v (63/100) with hD1def
  set q := √D0 with hqdef
  set F := √D1 with hFdef
  set p := 0.71 - 0.94 * (1/2 - t) with hp
  have hp1 : p ≤ 0.65 := by rw [hp]; linarith
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  -- the tangent to `1/F` in `v` at `K`
  have he : 0 ≤ (v - 11/27) * c0 := mul_nonneg (by linarith) hc0p.le
  have tan : F * (D0 + (v - 11/27) * c0) ≤ q ^ 3 := tan_aux hD0.le he hq.le sq sF eD
  -- the two ends
  have g1 : 0 ≤ (1 - 63/100 - (11/27 - t) * (11/27)) * D0 - p * (608/729) * q ^ 3 := by
    have : 608/729 * p * q ≤ 37/100 - 11/27 * (11/27 - t) := by
      apply le_of_sq_le_sq _ (by nlinarith)
      rw [mul_pow, sq, eD0, hp]; linarith
    have := mul_le_mul_of_nonneg_right this hD0.le
    rw [show p * (608/729) * q ^ 3 = 608/729 * p * q * q ^ 2 by ring, sq]; linarith
  have g2 : 0 ≤ (1 - 63/100 - (1/2 - t) * (1/2)) * (D0 + 5/54 * c0) - p * (3/4) * q ^ 3 := by
    have k1 : 0 ≤ (37/100 - 1/2 * (1/2 - t)) * (D0 + 5/54 * c0) := by
      have : 0 ≤ 37/100 - 1/2 * (1/2 - t) := by linarith
      positivity
    have : 3/4 * p * q ^ 3 ≤ (37/100 - 1/2 * (1/2 - t)) * (D0 + 5/54 * c0) := by
      apply le_of_sq_le_sq _ k1
      rw [show (3/4 * p * q ^ 3) ^ 2 = (3/4 * p) ^ 2 * (q ^ 2) ^ 3 by ring, sq, eD0, hp, hc0]; nlinarith [c2]
    linarith
  have g := conc_aux c d (by linarith) hc0p.le hD0.le sq (by nlinarith) g1 g2
  unfold sp
  rw [← hD1def, ← hFdef, le_div_iff₀ (by positivity)]
  have hE : 0 < D0 + (v - 11/27) * c0 := by linarith
  have k := mul_le_mul_of_nonneg_left tan (mul_nonneg hp0 hv.le)
  refine le_of_mul_le_mul_right ?_ hE
  calc p * ((1 - v ^ 2) * F) * (D0 + (v - 11/27) * c0) = p * (1 - v ^ 2) * (F * (D0 + (v - 11/27) * c0)) := by ring
    _ ≤ p * (1 - v ^ 2) * q ^ 3 := k
    _ ≤ _ := by linarith

theorem Q63 (h : Rg t (11/27) (63/100)) (ht : -(615/1000 - 11/27) ≤ t) :
    0.664 - 0.276 * (1/2 - t) ≤ sp (11/27) t (63/100) := by
  have c3 := chk3 (s := 11/27 - t) (by linarith [h.t1]) (by linarith)
  csimp at c3
  have n := num1 h
  refine le_quot (tt h) (by rw [det_swap]; exact det_pos h) (by linarith) ?_
  unfold gramD
  nlinarith [c3]

/-- (1), lower bounds; `x = 1/2 - t`, `T = (1+u)/2` -/
theorem P_ge (h : Rg t v T) (ht : -(615/1000 - 11/27) ≤ t) :
    0.71 - 0.94 * (1/2 - t) + (0.63 - T) ≤ sp t v T := by
  have r := h.atT (T' := 63/100) (by norm_num) le_rfl
  have := mono_of (f := fun T => -(sp t v T + T)) h.T1 (fun σ a b =>
    have r := h.atT (T' := σ) (by linarith [h.T0]) b
    ((sp_T (vv r) (det_pos r)).add (hasDerivAt_id σ)).neg) (fun σ a b => by
    have r := h.atT (T' := σ) (by linarith [h.T0]) b
    have hF := pow_pos (sqrt_pos.2 (det_pos r)) 3
    have : 1 ≤ (1 - σ + (v - t) * t) / √(gramD t v σ) ^ 3 := by
      rw [le_div_iff₀ hF, one_mul]; exact F3_le' r
    rw [neg_div]; linarith)
  have := P63 r ht
  norm_num at *; linarith
theorem Q_ge (h : Rg t v T) (ht : -(615/1000 - 11/27) ≤ t) :
    0.664 - 0.276 * (1/2 - t) + (0.531 - 0.75 * (1/2 - t)) * (2 * (0.63 - T)) ≤ sp v t T := by
  -- first take `v = K`
  have s1 : sp (11/27) t T ≤ sp v t T := by
    refine mono_of (f := fun v => sp v t T) h.v0 (fun σ a b => by
      have r := h.atv (v' := σ) a (by linarith [h.v1])
      exact sp_t (tt r) (by rw [det_swap]; exact det_pos r)) (fun σ a b => by
      have r := h.atv (v' := σ) a (by linarith [h.v1])
      have : 0 ≤ 1 - T := by linarith [h.T1]
      have : 0 ≤ σ + t := by linarith [h.t0]
      positivity)
  have r0 := h.atv (v' := 11/27) le_rfl (by norm_num)
  have r := r0.atT (T' := 63/100) (by norm_num) le_rfl
  set m := 2 * (0.531 - 0.75 * (1/2 - t)) with hm
  have hm0 : 0 ≤ m := by rw [hm]; linarith [h.t0]
  have := mono_of (f := fun T => -(sp (11/27) t T + m * T)) h.T1 (fun σ a b =>
    have r := r0.atT (T' := σ) (by linarith [h.T0]) b
    ((sp_T (tt r) (by rw [det_swap]; exact det_pos r)).add ((hasDerivAt_id σ).const_mul m)).neg) (fun σ a b => by
    have r := r0.atT (T' := σ) (by linarith [h.T0]) b
    have hF := pow_pos (sqrt_pos.2 (det_pos r)) 3
    have : m ≤ (1 - σ + (t - 11/27) * (11/27)) / √(gramD (11/27) t σ) ^ 3 := by
      rw [det_swap, le_div_iff₀ hF]
      have k1 := mul_le_mul_of_nonneg_left (F3_le r) hm0
      have k2 : 0 ≤ (1 - σ - 37/100) * (1 - m) := mul_nonneg (by linarith) (by rw [hm]; linarith [h.t1])
      rw [hm] at *; linarith [h.t1, h.t0]
    rw [neg_div]; linarith)
  have k := Q63 r ht
  clear_value m
  subst hm
  linarith

end KeplerHand.Strip
