module

public import KeplerHand.Insertion.Range

/-! Chapter 7, Section 2, (I2).

* `skew_gain`: "the skew contribution to the quadratic gain is nonnegative".
* `cap_589`: `|b_i| ≤ .589` for `L ≥ 0`, by the planar complements.
* `sgn_le_L`: `|b_i| ≤ |L|` for `L < 0`.
* `weight_ge`: `1.79/(1+v)^{2/3} > 1.534`.
* `i2`: the statement `I2`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ins

/-- the planar complement of an edge with dot at most `.63` at height at least `.63` -/
theorem comp_le {h x : ℝ} (h0 : 0.63 ≤ h) (h1 : h < 1) (hx : |x| < π / 2)
    (hd : 1 - 2 * (1 - h ^ 2) * cos x ^ 2 ≤ 0.63) : x ≤ 0.984 := by
  by_contra hc; push Not at hc
  have h3 := cos_lt_cos_of_nonneg_of_le_pi_div_two (by norm_num) (abs_lt.1 hx).2.le hc
  have h5 : cos 0.984 < 0.55382 := by num_bound
  have h6 : 0 < cos x := cos_pos_of_mem_Ioo (abs_lt.1 hx)
  have h7 : cos x ^ 2 < 0.30672 := by nlinarith
  have h8 : 0.3969 ≤ h ^ 2 := by nlinarith
  nlinarith

/-- `|b_i| ≤ .589` when `b_i ≤ 0` -/
theorem cap_589 {t X Y : ℝ} (hT : TriDots t X Y) (hh : HeightGe 0.63 t X Y) (hX : X ≤ 0.63)
    (hY : Y ≤ 0.63) : -0.589 ≤ sgnAng t X Y := by
  obtain ⟨h, x, y, z, h0, h1, e, hx, hy, hz, hs, -, eX, eY, es, -, -⟩ := circleParam t X Y hT
  have q1 := hT.hi₁
  have q2 := hT.hi₂
  have q3 := hT.hi₃
  have hM : 0 < gramM2 t X Y := by
    unfold gramM2
    exact mul_pos two_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have h6 : 0.63 ≤ h := by
    apply Ch2B.le_of_sq h0.le
    rw [e, le_div_iff₀ (by linarith [hT.pos])]
    have := hh.2
    unfold gramM2; linarith
  have y1 := comp_le h6 h1 hy (by linarith)
  have z1 := comp_le h6 h1 hz (by linarith)
  have x1 : -0.3973 ≤ x := by linarith [pi_gt]
  have s1 : sin 0.3973 < 0.38698 := by num_bound
  have c1 : 0.92208 < cos 0.3973 := by num_bound
  have t1 : tan 0.3973 ≤ 0.4197 := by
    rw [tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]; linarith
  have t2 : tan (-0.3973) ≤ tan x := by
    apply strictMonoOn_tan.monotoneOn _ (abs_lt.1 hx) x1
    constructor <;> linarith [pi_gt]
  rw [tan_neg] at t2
  have t3 : -0.66620 ≤ tan x / h := by
    rw [le_div_iff₀ h0]; linarith
  have t4 : arctan 0.66620 < 0.589 := by num_bound
  have t5 := arctan_strictMono.monotone t3
  rw [arctan_neg] at t5
  rw [es]; linarith

namespace Two
variable {a b c t : ℝ} (h : Two a b c t)
include h

/-- the skew term: `δ {(α_j-α_k)(t) - (α_j-α_k)(v) + q_* L} ≥ 0` -/
theorem skew_gain : 0 ≤ 0.23 * (b - c) *
    ((ang (Ch2.ct c a) (Ch2.ct a b) t - ang (Ch2.ct a b) t (Ch2.ct c a))
      - (ang (Ch2.ct c a) (Ch2.ct a b) (Ch2.vv a b c) - ang (Ch2.ct a b) (Ch2.vv a b c) (Ch2.ct c a))
      + Ch2.qst a b c * Ldis a b c t) := by
  have hS := h.setup
  have hk := h.skew
  have hv := h.v_bd
  set δ := 0.23 * (b - c)
  set q := Ch2.qst a b c with hq
  have hd : ∀ s ∈ uIcc (Ch2.vv a b c) t, HasDerivAt
      (fun s => δ * ((ang (Ch2.ct c a) (Ch2.ct a b) s - ang (Ch2.ct a b) s (Ch2.ct c a))
        + q * ang s (Ch2.ct c a) (Ch2.ct a b)))
      (δ * q * ((s - Ch2.vv a b c) / ((1 - s) * √(gramD s (Ch2.ct c a) (Ch2.ct a b))))) s := by
    intro s hs
    refine (((hS.dA hs).add ((hS.dZ hs).const_mul q)).const_mul δ).congr_deriv ?_
    have p1 := (hS.sqrtD hs).1
    have p2 : 0 < 1 - s := by linarith [(hS.tri hs).hi₁]
    have p3 : 0 < 1 - Ch2.vv a b c := by linarith
    have e : Ch2.ct a b - Ch2.ct c a = q * (1 - Ch2.vv a b c) := by
      rw [hq]; unfold Ch2.qst; field_simp
    rw [e]; field_simp; ring
  have pos : ∀ s ∈ uIcc (Ch2.vv a b c) t, 0 < (1 - s) * √(gramD s (Ch2.ct c a) (Ch2.ct a b)) :=
    fun s hs => mul_pos (by linarith [(hS.tri hs).hi₁]) (hS.sqrtD hs).1
  unfold Ldis
  rcases le_total (Ch2.vv a b c) t with ht | ht
  · rw [uIcc_of_le ht] at hd pos
    have := Ch2B.mono_up' ht fun s hs => ⟨_, hd s hs,
      mul_nonneg hk (div_nonneg (by linarith [hs.1]) (pos s hs).le)⟩
    linarith
  · rw [uIcc_of_ge ht] at hd pos
    have := Ch2B.mono_dn' ht fun s hs => ⟨_, hd s hs,
      mul_nonpos_of_nonneg_of_nonpos hk (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (pos s hs).le)⟩
    linarith

theorem sgn_ref : sgnAng (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b) = 0 := by
  rw [sgnArctan (Ch2.vv a b c) _ _ (h.setup.tri left_mem_uIcc)]
  have : rdot (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b) = 0 := by unfold rdot Ch2.vv; ring
  rw [this]; simp

/-- `b_i` and `t - v` have the same sign, and `L` the other one -/
theorem sgn_pos (ht : Ch2.vv a b c ≤ t) : 0 ≤ sgnAng t (Ch2.ct c a) (Ch2.ct a b) ∧ Ldis a b c t ≤ 0 := by
  refine ⟨?_, by have := angAntitone _ _ (Ch2.ct c a) (Ch2.ct a b) ht; unfold Ldis; linarith⟩
  rw [sgnArctan _ _ _ h.tri]
  apply arctan_nonneg.2; apply div_nonneg _ (Real.sqrt_nonneg _)
  unfold rdot; unfold Ch2.vv at ht; linarith
theorem sgn_neg (ht : t ≤ Ch2.vv a b c) : sgnAng t (Ch2.ct c a) (Ch2.ct a b) ≤ 0 ∧ 0 ≤ Ldis a b c t := by
  refine ⟨?_, by have := angAntitone _ _ (Ch2.ct c a) (Ch2.ct a b) ht; unfold Ldis; linarith⟩
  rw [sgnArctan _ _ _ h.tri]
  rw [← arctan_zero]; apply arctan_strictMono.monotone; apply div_nonpos_of_nonpos_of_nonneg _ (Real.sqrt_nonneg _)
  unfold rdot; unfold Ch2.vv at ht; linarith

/-- `|b_i| ≤ |L|` for `t ≥ v` -/
theorem sgn_le_L (ht : Ch2.vv a b c ≤ t) :
    sgnAng t (Ch2.ct c a) (Ch2.ct a b) ≤ -Ldis a b c t := by
  have hS := h.setup
  have hv := h.v_bd
  have := Ch2B.mono_dn' (f := fun s => sgnAng s (Ch2.ct c a) (Ch2.ct a b) + ang s (Ch2.ct c a) (Ch2.ct a b))
    ht fun s hs => by
    have hs' : s ∈ uIcc (Ch2.vv a b c) t := by rwa [uIcc_of_le ht]
    refine ⟨_, (hS.dB hs').add (hS.dZ hs'), ?_⟩
    have p1 := (hS.sqrtD hs').1
    rw [← add_div]
    apply div_nonpos_of_nonpos_of_nonneg _ p1.le
    have : 0 < 2 * (1 + s) := by linarith [hs.1]
    have e : (2 + s + (Ch2.ct c a + Ch2.ct a b - 1)) / (2 * (1 + s)) ≤ 1 := by
      rw [div_le_one this]; have := hs.1; unfold Ch2.vv at this; linarith
    linarith
  simp only [h.sgn_ref] at this
  unfold Ldis; linarith

/-- `1.79/(1+v)^{2/3} > 1.534` -/
theorem weight_ge : 1.534 * cr (1 + Ch2.vv a b c) ^ 2 < 1.79 := by
  have hv := h.v_bd
  have c0 : 0 < cr (1 + Ch2.vv a b c) := cr_pos (by linarith)
  have c1 : cr (1 + Ch2.vv a b c) ≤ 1.0801 := cr_le (by linarith) (by norm_num) (by norm_num; linarith)
  nlinarith

/-- `R(t) - R(v) - σ L - .78 (v-t-F₀L)` is the quadratic gain -/
theorem gain_eq : insScoreIn a b c t (Ch2.ct c a) (Ch2.ct a b)
    - insScoreIn a b c (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b) - sig a b c * Ldis a b c t
    - 0.78 * (Ch2.vv a b c - t - F0 a b c * Ldis a b c t) =
    1.79 * (cr (1 + t) * sgnAng t (Ch2.ct c a) (Ch2.ct a b) + cr (1 + Ch2.vv a b c) * Ldis a b c t)
    + 0.23 * (b - c) *
    ((ang (Ch2.ct c a) (Ch2.ct a b) t - ang (Ch2.ct a b) t (Ch2.ct c a))
      - (ang (Ch2.ct c a) (Ch2.ct a b) (Ch2.vv a b c) - ang (Ch2.ct a b) (Ch2.vv a b c) (Ch2.ct c a))
      + Ch2.qst a b c * Ldis a b c t) := by
  rw [score_eq, score_eq, h.sgn_ref]
  unfold sig Mi Ldis cr; ring

end Two
/-- the radius `r = √(P/(2W))` of (12), and `F₀ = 2Wr` -/
theorem Two.F0_eq {a b c t : ℝ} (h : Two a b c t) : F0 a b c = 2 * (1 + Ch2.vv a b c) *
    √((1 - Ch2.ct c a) * (1 - Ch2.ct a b) / (2 * (1 + Ch2.vv a b c))) := by
  have hv := h.v_bd
  have hP := h.setup.P
  unfold F0
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * (1 + Ch2.vv a b c)), ← Real.sqrt_mul (sq_nonneg _),
    Ch2B.gram_at]
  congr 1
  rw [Real.sqrt_sq (by linarith)]
  have : 1 + Ch2.vv a b c ≠ 0 := by linarith
  field_simp
  unfold Ch2.vv; ring

/-- the two quadratic gains are at least `1.534 (.578) C/2` -/
theorem Two.gain_of {a b c t C J r : ℝ} (h : Two a b c t) (hC : 0 ≤ C)
    (hr : F0 a b c = 2 * (1 + Ch2.vv a b c) * r)
    (hJ : cr (1 + Ch2.vv a b c) * (r * C * Ldis a b c t ^ 2) ≤ J) :
    1.534 * 0.578 * C / 2 * Ldis a b c t ^ 2 ≤ 1.79 * J := by
  have hv := h.v_bd
  have hw := h.weight_ge
  have hF := h.F0_lo
  have c0 : 0 < cr (1 + Ch2.vv a b c) := cr_pos (by linarith)
  have c3 := cr_cube (x := 1 + Ch2.vv a b c) (by linarith)
  set w := cr (1 + Ch2.vv a b c)
  have e : F0 a b c / 2 = w ^ 2 * (w * r) := by rw [hr, ← c3]; ring
  have h1 : 0.578 / 2 ≤ w ^ 2 * (w * r) := by linarith
  have h2 : 0 < w * r := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sq_nonneg w) (neg_nonneg.2 hc)]
  have h3 : 1.534 * (0.578 / 2) ≤ 1.79 * (w * r) := by
    have := mul_le_mul_of_nonneg_right hw.le h2.le
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hC (sq_nonneg (Ldis a b c t)))
  linarith

/-- (I2) from the gain (11), (12) of Chapter 2 with `C = .120`, `.1446` -/
theorem i2_of (hpos : ∀ X Y t, Ch2B.Setup X Y t → sgnAng t X Y ≤ 0 → -0.589 ≤ sgnAng t X Y →
      cr (1 + (X + Y - 1)) * (√((1 - X) * (1 - Y) / (2 * (1 + (X + Y - 1)))) * 0.120
        * (ang t X Y - ang (X + Y - 1) X Y) ^ 2) ≤
      cr (1 + t) * sgnAng t X Y + cr (1 + (X + Y - 1)) * (ang t X Y - ang (X + Y - 1) X Y))
    (hneg : ∀ X Y t, Ch2B.Setup X Y t → 0 ≤ sgnAng t X Y → sgnAng t X Y ≤ 0.56 →
      cr (1 + (X + Y - 1)) * (√((1 - X) * (1 - Y) / (2 * (1 + (X + Y - 1)))) * 0.1446
        * (ang t X Y - ang (X + Y - 1) X Y) ^ 2) ≤
      cr (1 + t) * sgnAng t X Y + cr (1 + (X + Y - 1)) * (ang t X Y - ang (X + Y - 1) X Y)) :
    I2 := by
  intro a b c t h
  refine ⟨h.L_lo, h.L_hi, ?_⟩
  have g := h.gain_eq
  have hs := h.skew_gain
  have hL2 := sq_nonneg (Ldis a b c t)
  rcases le_total (Ch2.vv a b c) t with ht | ht
  · obtain ⟨s1, s2⟩ := h.sgn_pos ht
    have := h.gain_of (C := 0.1446)
      (J := cr (1 + t) * sgnAng t (Ch2.ct c a) (Ch2.ct a b) + cr (1 + Ch2.vv a b c) * Ldis a b c t)
      (by norm_num) h.F0_eq
      (hneg _ _ t h.setup s1 ((h.sgn_le_L ht).trans (by linarith [h.L_lo])))
    have : (if 0 ≤ Ldis a b c t then (0.044 : ℝ) else 0.064) * Ldis a b c t ^ 2 ≤
        0.064 * Ldis a b c t ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hL2
      split_ifs <;> norm_num
    linarith
  · obtain ⟨s1, s2⟩ := h.sgn_neg ht
    have := h.gain_of (C := 0.120)
      (J := cr (1 + t) * sgnAng t (Ch2.ct c a) (Ch2.ct a b) + cr (1 + Ch2.vv a b c) * Ldis a b c t)
      (by norm_num) h.F0_eq
      (hpos _ _ t h.setup s1 (cap_589 h.tri h.height h.X_bd.2 h.Y_bd.2))
    rw [ite_eq_left s2]
    linarith

end KeplerHand.Ins
